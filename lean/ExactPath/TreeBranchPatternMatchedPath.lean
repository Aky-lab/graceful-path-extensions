import ExactPath.TreeBranchPatternMatching
import ExactPath.SmallLeafDoubleJunction

/-! # Actual matching constraints at a marked path component -/
namespace ExactPath.TreeBranchPattern
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- A path component may have external neighbors only at its marked vertex. -/
def IsMarkedPath {m : ℕ} (f : Fin m ↪ V) (r : Fin m) : Prop :=
  (∀ x y, G.Adj (f x) (f y) ↔ (SimpleGraph.pathGraph m).Adj x y) ∧
  (∀ x, x ≠ r → ∀ y, G.Adj (f x) y → ∃ z, y = f z)

/-- If the initial arm of a marked path is odd, its last edge must match the mark. -/
theorem odd_prefix_matches_mark (P : ValleyPerfectPairing G) {m : ℕ}
    (f : Fin m ↪ V) (r : Fin m) (hf : IsMarkedPath (G:=G) f r)
    (ho : r.val%2=1) :
    ∃ a : Fin m, a.val+1=r.val ∧ P.mate (f r)=f a := by
  classical
  have hr : 0<r.val := by omega
  let a : Fin m := ⟨r.val-1,by have := r.isLt; omega⟩
  let g : Fin r.val → V := fun i => f ⟨i.val,by have := i.isLt; have := r.isLt; omega⟩
  have hg : Function.Injective g := by
    intro i j h
    have hh := f.injective h
    exact Fin.ext (congrArg (fun z : Fin m => z.val) hh)
  let S : Set V := Set.range g
  have ha : f a ∈ S := ⟨⟨r.val-1,by omega⟩,rfl⟩
  have hb : f r ∉ S := by
    rintro ⟨i,hi⟩
    have hh := congrArg Fin.val (f.injective hi)
    change i.val = r.val at hh
    have := i.isLt
    omega
  have hboundary : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → x=f a ∧ y=f r := by
    rintro x ⟨i,rfl⟩ y hy hxy
    let ii : Fin m := ⟨i.val,by have := i.isLt; have := r.isLt; omega⟩
    have hir : ii ≠ r := by intro h; have hh := congrArg Fin.val h; have := i.isLt; dsimp [ii] at hh; omega
    obtain ⟨j,rfl⟩ := hf.2 ii hir y hxy
    have hjr : r.val ≤ j.val := by
      by_contra hh
      exact hy ⟨⟨j.val,by omega⟩,congrArg f (Fin.ext rfl)⟩
    have hadj := SimpleGraph.pathGraph_adj.mp ((hf.1 ii j).mp hxy)
    have hi : i.val<r.val := i.isLt
    have hia : ii=a := by apply Fin.ext; dsimp [ii,a] at *; omega
    have hj : j=r := by apply Fin.ext; dsimp [ii] at hadj; omega
    exact ⟨congrArg f hia,congrArg f hj⟩
  have hcard : Nat.card S = r.val := by
    have hh := Nat.card_congr (Equiv.ofInjective g hg)
    simpa only [Nat.card_fin] using hh.symm
  have hh := pairing_unique_boundary_parity P S (f a) (f r) ha hb hboundary
  rw [hcard,ho] at hh
  have hmate : P.mate (f a)=f r := by
    by_contra h
    simp [h] at hh
  refine ⟨a,by dsimp [a]; omega,?_⟩
  have he := congrArg P.mate hmate
  rw [P.involutive] at he
  exact he.symm

/-- Reflect a marked path without changing its image or its actual root. -/
theorem IsMarkedPath.reverse {m : ℕ} (f : Fin m ↪ V) (r : Fin m)
    (hf : IsMarkedPath (G:=G) f r) :
    IsMarkedPath (G:=G) ((PathZero.reversal m).toEquiv.toEmbedding.trans f)
      (Fin.revPerm r) := by
  constructor
  · intro x y
    change G.Adj (f (Fin.revPerm x)) (f (Fin.revPerm y)) ↔ _
    rw [hf.1]
    exact (PathZero.reversal m).map_adj_iff
  · intro x hx y hxy
    have hxr : Fin.revPerm x ≠ r := by
      intro h
      apply hx
      simpa using congrArg Fin.revPerm h
    obtain ⟨z,rfl⟩ := hf.2 _ hxr y hxy
    refine ⟨Fin.revPerm z,?_⟩
    simp [PathZero.reversal]

/-- An odd-order marked component must have an even mark coordinate. Otherwise
its two odd outer arms would both require the same junction in the matching. -/
theorem matching_mark_parity (P : ValleyPerfectPairing G) {m : ℕ}
    (f : Fin m ↪ V) (r : Fin m) (hf : IsMarkedPath (G:=G) f r) :
    m%2=0 ∨ r.val%2=0 := by
  by_contra hh
  push Not at hh
  have hm : m%2=1 := by omega
  have hr : r.val%2=1 := by omega
  obtain ⟨a,ha,hma⟩ := odd_prefix_matches_mark P f r hf hr
  have hrev : (Fin.revPerm r).val%2=1 := by
    simp only [Fin.revPerm_apply,Fin.val_rev]
    have := r.isLt
    omega
  obtain ⟨b,hb,hmb⟩ := odd_prefix_matches_mark P
    ((PathZero.reversal m).toEquiv.toEmbedding.trans f) (Fin.revPerm r)
    (hf.reverse f r) hrev
  have hmb' : P.mate (f r) = f (Fin.revPerm b) := by
    simpa [PathZero.reversal] using hmb
  have he : f a = f (Fin.revPerm b) := hma.symm.trans hmb'
  have hv := congrArg Fin.val (f.injective he)
  simp only [Fin.revPerm_apply,Fin.val_rev] at hv hb
  have := b.isLt
  have := r.isLt
  omega

/-- Normalize a matching-compatible mark to one of the constructed path-zero
families. Three edges on either side suffice because an even arm is then at
least four edges. -/
theorem path_zero_of_matching_parity {m : ℕ} (r : Fin m)
    (hl : 3 ≤ r.val) (hr : 3 ≤ m-1-r.val) (hpar : m%2=0 ∨ r.val%2=0) :
    ∃ t, ∃ F : AlphaLabeling (SimpleGraph.pathGraph m) t,
      0<F.cut ∧ (F.label r).val=0 := by
  by_cases hm : m%2=0
  · have he : m=2*(m/2) := by omega
    let E := SpiderCanonical.pathCastIso he
    obtain ⟨F,hc,hz⟩ := PathZero.even (m/2) (E r)
    exact ⟨_,F.pullback E,by change 0<F.cut; rw [hc]; omega,hz⟩
  · have hp : r.val%2=0 := hpar.resolve_left hm
    let a := r.val/2
    let b := (m-1-r.val)/2
    have ha : 2≤a := by dsimp [a]; omega
    have hb : 2≤b := by dsimp [b]; have := r.isLt; omega
    have he : m=2*(a+b)+1 := by dsimp [a,b]; have := r.isLt; omega
    let E := SpiderCanonical.pathCastIso he
    obtain ⟨F,hc,hz⟩ := PathZero.even_arms a b ha hb
    have hmark : E r = ⟨2*a,by omega⟩ := by
      apply Fin.ext
      rw [SpiderCanonical.pathCastIso_val]
      dsimp [a]
      omega
    refine ⟨_,F.pullback E,by change 0<F.cut; rw [hc]; omega,?_⟩
    change (F.label (E r)).val=0
    rw [hmark]
    exact hz

 theorem matched_path_zero (P : ValleyPerfectPairing G) {m : ℕ}
    (f : Fin m ↪ V) (r : Fin m) (hf : IsMarkedPath (G:=G) f r)
    (hl : 3 ≤ r.val) (hr : 3 ≤ m-1-r.val) :
    ∃ t, ∃ F : AlphaLabeling (SimpleGraph.pathGraph m) t,
      0<F.cut ∧ (F.label r).val=0 :=
  path_zero_of_matching_parity r hl hr (matching_mark_parity P f r hf)

end ExactPath.TreeBranchPattern
