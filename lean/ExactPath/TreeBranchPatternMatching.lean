import ExactPath.TreeBranchPatternStarCanonical
import ExactPath.PacketContractionMatching

/-! # Perfect matching parity across an actual pendant boundary -/
namespace ExactPath.TreeBranchPattern
attribute [local instance] Classical.propDecidable

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Transport the actual mate involution along a graph isomorphism. -/
def pairingPullback (P : ValleyPerfectPairing H) (e : G ≃g H) : ValleyPerfectPairing G where
  mate x := e.symm (P.mate (e x))
  involutive := by
    intro x
    simp only [RelIso.apply_symm_apply]
    rw [P.involutive]
    exact e.symm_apply_apply x
  adjacent := by intro x; apply e.map_adj_iff.mp; simpa using P.adjacent (e x)

/-- Restrict a matching to a set closed under its mate map. -/
def pairingInduce (P : ValleyPerfectPairing G) (S : Set V)
    (hS : ∀ x ∈ S, P.mate x ∈ S) : ValleyPerfectPairing (G.induce S) where
  mate x := ⟨P.mate x.val,hS x.val x.property⟩
  involutive := by intro x; apply Subtype.ext; exact P.involutive x.val
  adjacent := fun x => P.adjacent x.val

/-- The vertex count is even, proved by the degree sum of the actual matching. -/
theorem pairing_card_even [Fintype V] (P : ValleyPerfectPairing G) :
    Fintype.card V % 2 = 0 := by
  classical
  let M : SimpleGraph V := {
    Adj := fun x y => P.mate x = y
    symm := by intro x y h; rw [← h,P.involutive]
    loopless := ⟨by intro x h; exact (P.adjacent x).ne h.symm⟩ }
  have hd : ∀ x, M.degree x = 1 := by
    intro x
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨P.mate x,rfl,?_⟩
    intro y h
    exact (show P.mate x = y from h).symm
  have hh := M.sum_degrees_eq_twice_card_edges
  simp only [hd,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at hh
  omega

/-- Across a unique boundary edge, the component is odd exactly when its
boundary edge belongs to the matching. No path or shape assumption is needed. -/
theorem pairing_unique_boundary_parity [Fintype V] (P : ValleyPerfectPairing G)
    (S : Set V) (a b : V) (ha : a ∈ S) (hb : b ∉ S)
    (hboundary : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → x = a ∧ y = b) :
    Nat.card S % 2 = if P.mate a = b then 1 else 0 := by
  classical
  by_cases hab : P.mate a = b
  · rw [if_pos hab]
    let T : Set V := {x | x ∈ S ∧ x ≠ a}
    have hT : ∀ x ∈ T, P.mate x ∈ T := by
      intro x hx
      have hxin := hx.1
      have hxne := hx.2
      constructor
      · by_contra hm
        exact hxne (hboundary x hxin (P.mate x) hm (P.adjacent x)).1
      · intro hm
        have he : x = b := by
          have hh := congrArg P.mate hm
          rwa [P.involutive,hab] at hh
        exact hb (he ▸ hxin)
    have he := pairing_card_even (pairingInduce P T hT)
    have hc : Fintype.card S = Fintype.card T + 1 := by
      have hs : (Finset.univ.filter (fun x : V => x ∈ S)).card =
          (Finset.univ.filter (fun x : V => x ∈ T)).card + 1 := by
        have hh : Finset.univ.filter (fun x : V => x ∈ S) =
            insert a (Finset.univ.filter (fun x : V => x ∈ T)) := by
          ext x
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,T,Set.mem_setOf_eq]
          constructor
          · intro hx; by_cases he : x = a; exact Or.inl he; exact Or.inr ⟨hx,he⟩
          · rintro (rfl | hx); exact ha; exact hx.1
        rw [hh,Finset.card_insert_of_notMem]
        simp [T]
      simpa only [Fintype.card_subtype] using hs
    rw [Nat.card_eq_fintype_card]
    omega
  · rw [if_neg hab]
    have hS : ∀ x ∈ S, P.mate x ∈ S := by
      intro x hx
      by_contra hm
      obtain ⟨rfl,he⟩ := hboundary x hx (P.mate x) hm (P.adjacent x)
      exact hab he
    simpa only [Nat.card_eq_fintype_card] using pairing_card_even (pairingInduce P S hS)

/-- One literal arm, with the hub excluded. -/
def starArmSet {I : Type} (n : I → ℕ) (i : I) : Set (Option (Σ j,Fin (n j))) :=
  Set.range (fun x : Fin (n i) => some ⟨i,x⟩)

 theorem starArmSet_card {I : Type} (n : I → ℕ) (i : I) :
    Nat.card (starArmSet n i) = n i := by
  let f : Fin (n i) → Option (Σ j,Fin (n j)) := fun x => some ⟨i,x⟩
  have hf : Function.Injective f := by
    intro x y h
    exact (Sigma.mk.inj_iff.mp (Option.some.inj h)).2 |> eq_of_heq
  have he := Nat.card_congr (Equiv.ofInjective f hf)
  simpa only [Nat.card_fin] using he.symm

 theorem starArmSet_boundary {I : Type} (n : I → ℕ) (hn : ∀ i,0<n i) (i : I) :
    ∀ x ∈ starArmSet n i, ∀ y ∉ starArmSet n i,
      (starPathGraph n).Adj x y →
        x = some ⟨i,⟨0,hn i⟩⟩ ∧ y = none := by
  rintro x ⟨j,rfl⟩ y hy hxy
  cases y with
  | none =>
    refine ⟨?_,rfl⟩
    exact congrArg (fun z : Fin (n i) => some (⟨i,z⟩ : Σ j,Fin (n j))) (Fin.ext hxy)
  | some y =>
    rcases y with ⟨j,k⟩
    obtain ⟨hij,_⟩ := hxy
    change i = j at hij
    subst j
    exact (hy ⟨k,rfl⟩).elim

/-- An arm is odd precisely when the hub is matched to its first vertex. -/
theorem star_matching_arm_parity {I : Type} [Fintype I] (n : I → ℕ)
    (hn : ∀ i,0<n i) (P : ValleyPerfectPairing (starPathGraph n)) (i : I) :
    n i % 2 = if P.mate none = some ⟨i,⟨0,hn i⟩⟩ then 1 else 0 := by
  classical
  have ha : some (⟨i,⟨0,hn i⟩⟩ : Σ j,Fin (n j)) ∈ starArmSet n i := ⟨_,rfl⟩
  have hb : none ∉ starArmSet n i := by rintro ⟨x,hx⟩; cases hx
  have hh := pairing_unique_boundary_parity P (starArmSet n i)
    (some ⟨i,⟨0,hn i⟩⟩) none ha hb (starArmSet_boundary n hn i)
  rw [starArmSet_card] at hh
  have he : P.mate (some ⟨i,⟨0,hn i⟩⟩) = none ↔
      P.mate none = some ⟨i,⟨0,hn i⟩⟩ := by
    constructor <;> intro h
    · have hh := congrArg P.mate h
      rw [P.involutive] at hh
      exact hh.symm
    · have hh := congrArg P.mate h
      rw [P.involutive] at hh
      exact hh.symm
  simpa only [he] using hh

/-- The unique odd arm is recovered from the actual mate of the hub. -/
theorem star_matching_unique_odd {I : Type} [Fintype I] (n : I → ℕ)
    (hn : ∀ i,0<n i) (P : ValleyPerfectPairing (starPathGraph n)) :
    ∃ i, n i % 2 = 1 ∧ ∀ j, j ≠ i → n j % 2 = 0 := by
  classical
  have hp := P.adjacent none
  cases hmate : P.mate none with
  | none => simp [hmate,starPathGraph] at hp
  | some y =>
    rcases y with ⟨i,j⟩
    have hj : j.val = 0 := by simpa [hmate,starPathGraph] using hp
    have hj' : j = ⟨0,hn i⟩ := Fin.ext hj
    subst j
    refine ⟨i,?_,?_⟩
    · rw [star_matching_arm_parity n hn P i,hmate,if_pos rfl]
    · intro k hk
      rw [star_matching_arm_parity n hn P k,hmate,if_neg]
      intro hh
      exact hk (congrArg Sigma.fst (Option.some.inj hh)).symm

end ExactPath.TreeBranchPattern
