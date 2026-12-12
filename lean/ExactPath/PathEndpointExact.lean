import ExactPath.QuotientPacketPathState

namespace ExactPath.QuotientPacket

 theorem physicalIndex_injective_of_color {a b : ℕ} {x y : Fin a ⊕ Fin b}
    (hc : x.isLeft=y.isLeft) (hi : physicalIndex x=physicalIndex y) : x=y := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (Fin.ext hi)
    | inr y => simp at hc
  | inr x =>
    cases y with
    | inl y => simp at hc
    | inr y =>
      apply congrArg Sum.inr
      apply Fin.ext
      have := x.isLt
      have := y.isLt
      dsimp [physicalIndex] at hi
      omega

/-- The coordinate reflection preserves precisely the path endpoint condition. -/
 theorem allowed_endpoint_reflect {n t : ℕ} (h : AllowedPathEndpoint n t) :
    AllowedPathEndpoint n ((n+1)/2-1-t) := by
  rcases h with ⟨ht,h⟩
  refine ⟨by omega,?_⟩
  rcases h with h | h
  · exact Or.inl h
  · right
    intro he
    apply h
    omega

/-- Exact endpoint existence, including valid middle coordinates on even paths
and the one-vertex path. -/
 theorem exists_path_first_physical_exact (n t : ℕ)
    (ha : AllowedPathEndpoint n t) (low : Bool) :
    ∃ F : AlphaIndexing (SimpleGraph.pathGraph n)
      (if low then (n+1)/2 else n/2) (if low then n/2 else (n+1)/2),
      (F.vertex (pathFirst ha.pos)).isLeft=low ∧
      physicalIndex (F.vertex (pathFirst ha.pos))=t := by
  cases low with
  | true =>
    obtain ⟨F,hfirst,_,hclass,_⟩ := exists_alpha_indexing_path n t ha
    refine ⟨F,hclass,?_⟩
    cases hx : F.vertex (pathFirst ha.pos) with
    | inl x => simpa [hx,classIndex,physicalIndex] using hfirst
    | inr x => simp [hx] at hclass
  | false =>
    let e := (n+1)/2-1-t
    have he := allowed_endpoint_reflect ha
    obtain ⟨F,hfirst,_,hclass,_⟩ := exists_alpha_indexing_path n e he
    refine ⟨F.swapClasses,?_,?_⟩
    · change (Sum.swap (F.vertex (pathFirst ha.pos))).isLeft=false
      cases hx : F.vertex (pathFirst ha.pos) <;> simp_all
    · cases hx : F.vertex (pathFirst ha.pos) with
      | inl x =>
        have hidx : x.val=e := by simpa [hx,classIndex] using hfirst
        change physicalIndex (Sum.swap (F.vertex (pathFirst ha.pos)))=t
        rw [hx]
        change (n+1)/2-1-x.val=t
        rw [hidx]
        have ht := ha.1
        dsimp [e]
        omega
      | inr x => simp [hx] at hclass

/-- Exact signed transmission on odd paths, in physical rather than outward
class coordinates. Both endpoints lie in the same actual band. -/
 theorem odd_path_physical_endpoint_sum {n a b : ℕ}
    (F : AlphaIndexing (SimpleGraph.pathGraph (n+1)) a b) (hn : n%2=0) :
    physicalIndex (F.vertex 0)+physicalIndex (F.vertex (Fin.last n))=(n+2)/2-1 ∧
    (F.vertex 0).isLeft=(F.vertex (Fin.last n)).isLeft := by
  have hs := alpha_path_endpoint_sum_universal F
  have hw := path_endpoint_widths F
  have hc := path_tip_color (by omega : 0<n+1) F false
  have hmod : (n+1)%2=1 := by omega
  simp only [pathTip,Bool.false_eq_true,if_false,tipBand,hmod,if_true] at hc
  change (F.vertex (Fin.last n)).isLeft=(F.vertex 0).isLeft at hc
  refine ⟨?_,hc.symm⟩
  cases h₁ : F.vertex 0 with
  | inl x =>
    cases h₂ : F.vertex (Fin.last n) with
    | inl y => simpa [h₁,h₂,classIndex,physicalIndex] using hs
    | inr y => simp [h₁,h₂] at hc
  | inr x =>
    cases h₂ : F.vertex (Fin.last n) with
    | inl y => simp [h₁,h₂] at hc
    | inr y =>
      have hx := x.isLt
      have hy := y.isLt
      simp only [h₁,h₂,classIndex,Sum.elim_inr] at hs
      simp only [h₁,h₂,physicalIndex]
      simp only [h₁,h₂,bandWidth] at hw
      omega

/-- Necessity for every actual alpha path labeling, independent of the
existence construction or its chosen ordering. -/
 theorem path_first_endpoint_allowed {n a b : ℕ} (hn : 0<n)
    (F : AlphaIndexing (SimpleGraph.pathGraph n) a b) :
    AllowedPathEndpoint n (physicalIndex (F.vertex (pathFirst hn))) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  change AllowedPathEndpoint (m+1) (physicalIndex (F.vertex 0))
  have hw := (path_endpoint_widths F).1
  refine ⟨by simpa only [hw] using physicalIndex_lt (F.vertex 0),?_⟩
  by_cases hm : m=0
  · exact Or.inl (by omega)
  · right
    intro he
    have hmod : m%2=0 := by omega
    obtain ⟨hs,hc⟩ := odd_path_physical_endpoint_sum F hmod
    have hi : physicalIndex (F.vertex 0)=physicalIndex (F.vertex (Fin.last m)) := by omega
    have hv := F.vertex.injective (physicalIndex_injective_of_color hc hi)
    have hz := congrArg Fin.val hv
    simp only [Fin.val_zero,Fin.val_last] at hz
    omega

/-- Both directions of the prescribed physical endpoint theorem. -/
 theorem path_first_physical_iff (n t : ℕ) (low : Bool) :
    (∃ (hn : 0<n) (F : AlphaIndexing (SimpleGraph.pathGraph n)
      (if low then (n+1)/2 else n/2) (if low then n/2 else (n+1)/2)),
      (F.vertex (pathFirst hn)).isLeft=low ∧
      physicalIndex (F.vertex (pathFirst hn))=t) ↔ AllowedPathEndpoint n t := by
  constructor
  · rintro ⟨hn,F,_,ht⟩
    simpa only [ht] using path_first_endpoint_allowed hn F
  · intro ha
    obtain ⟨F,hc,ht⟩ := exists_path_first_physical_exact n t ha low
    exact ⟨ha.pos,F,hc,ht⟩

 theorem path_tip_endpoint_allowed {n a b : ℕ} (hn : 0<n)
    (F : AlphaIndexing (SimpleGraph.pathGraph n) a b) (p : Bool) :
    AllowedPathEndpoint n (physicalIndex (F.vertex (pathTip n hn p))) := by
  cases p with
  | true => exact path_first_endpoint_allowed hn F
  | false =>
    have hh := path_first_endpoint_allowed hn (pullbackIndexing F (pathReversal n))
    change AllowedPathEndpoint n (physicalIndex (F.vertex (pathReversal n (pathFirst hn)))) at hh
    rw [pathReversal_first] at hh
    exact hh

/-- Exact realization at either endpoint; the midpoint exclusion is necessary
only on nonsingleton odd paths. -/
 theorem exists_path_tip_physical_exact (n t : ℕ) (ha : AllowedPathEndpoint n t)
    (low first : Bool) :
    ∃ F : AlphaIndexing (SimpleGraph.pathGraph n)
      (if low then (n+1)/2 else n/2) (if low then n/2 else (n+1)/2),
      (F.vertex (pathTip n ha.pos first)).isLeft=low ∧
      physicalIndex (F.vertex (pathTip n ha.pos first))=t := by
  obtain ⟨F,hc,ht⟩ := exists_path_first_physical_exact n t ha low
  cases first with
  | true => exact ⟨F,hc,ht⟩
  | false =>
    refine ⟨pullbackIndexing F (pathReversal n),?_,?_⟩
    · change (F.vertex (pathReversal n (pathLast ha.pos))).isLeft=low
      rw [pathReversal_last]
      exact hc
    · change physicalIndex (F.vertex (pathReversal n (pathLast ha.pos)))=t
      rw [pathReversal_last]
      exact ht

 theorem PathState.realize_exact (n t : ℕ) (hn : 0<n) (firstLow p : Bool)
    (ha : AllowedPathEndpoint n t) :
    ∃ F : PathState n hn firstLow,F.coord p=t := by
  have hsize : (if tipBand n firstLow p then (n+1)/2 else n/2)=
      (if firstLow then (n+1)/2 else n/2) ∧
      (if tipBand n firstLow p then n/2 else (n+1)/2)=
      (if firstLow then n/2 else (n+1)/2) := by
    cases p <;> cases firstLow <;> simp only [tipBand,Bool.false_eq_true,if_false,if_true]
    all_goals first | trivial | (split_ifs <;> simp_all <;> omega)
  have hex := exists_path_tip_physical_exact n t ha (tipBand n firstLow p) p
  rw [hsize.1,hsize.2] at hex
  obtain ⟨F,hcolor,hcoord⟩ := hex
  have hf : (F.vertex (pathFirst hn)).isLeft=firstLow := by
    apply tipBand_injective n p
    dsimp only
    rw [← path_tip_color hn F p]
    exact hcolor
  exact ⟨⟨F,hf⟩,hcoord⟩

 theorem PathState.realize_iff (n t : ℕ) (hn : 0<n) (firstLow p : Bool) :
    (∃ F : PathState n hn firstLow,F.coord p=t) ↔ AllowedPathEndpoint n t := by
  constructor
  · rintro ⟨F,hF⟩
    simpa only [← hF] using path_tip_endpoint_allowed hn F.indexing p
  · exact PathState.realize_exact n t hn firstLow p

/-- Physical endpoint indices are equal on even-order paths. -/
 theorem even_path_physical_endpoint_eq {n a b : ℕ}
    (F : AlphaIndexing (SimpleGraph.pathGraph (n+1)) a b) (hn : n%2=1) :
    physicalIndex (F.vertex 0)=physicalIndex (F.vertex (Fin.last n)) := by
  have hs := alpha_path_endpoint_sum_universal F
  have hw := path_endpoint_widths F
  have hc := path_tip_color (by omega : 0<n+1) F false
  have hmod : (n+1)%2≠1 := by omega
  simp only [pathTip,Bool.false_eq_true,if_false,tipBand,hmod] at hc
  change (F.vertex (Fin.last n)).isLeft=!(F.vertex 0).isLeft at hc
  cases h₁ : F.vertex 0 with
  | inl x =>
    cases h₂ : F.vertex (Fin.last n) with
    | inl y => simp [h₁,h₂] at hc
    | inr y =>
      have hx := x.isLt
      have hy := y.isLt
      simp only [h₁,h₂,classIndex,Sum.elim_inl,Sum.elim_inr] at hs
      simp only [h₁,h₂,bandWidth] at hw
      simp only [physicalIndex]
      omega
  | inr x =>
    cases h₂ : F.vertex (Fin.last n) with
    | inl y =>
      have hx := x.isLt
      have hy := y.isLt
      simp only [h₁,h₂,classIndex,Sum.elim_inl,Sum.elim_inr] at hs
      simp only [h₁,h₂,bandWidth] at hw
      simp only [physicalIndex]
      omega
    | inr y => simp [h₁,h₂] at hc

end ExactPath.QuotientPacket
