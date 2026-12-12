import ExactPath.TipGapThreeTipEquivalence

/-! Exact mathematical domain of the three-tip loop in
`verify_path_chain_indices.py`. These are actual alpha-indexed spider statements,
not claims about Python's execution or permutation-search implementation. -/
namespace ExactPath.RegressionExtremeTips
open TreeBranchPattern TipGap
open scoped BigOperators

abbrev Input := Fin 3 → Fin 4

def lengths (t : Input) (i : Fin 3) : ℕ := (t i).val+1

def domain : Finset Input :=
  Finset.univ.filter (fun t => ∑ i, lengths t i ≤ 9)

@[simp] theorem mem_domain (t : Input) :
    t∈domain ↔ ∑ i,lengths t i≤9 := by simp [domain]

theorem lengths_positive (t : Input) (i : Fin 3) : 0<lengths t i := by
  simp [lengths]

theorem lengths_le_four (t : Input) (i : Fin 3) : lengths t i≤4 := by
  have := (t i).isLt
  simp only [lengths]
  omega

/-- Exact inverse from the script's positive length triple, no missing values. -/
theorem covers_source_triple (n : Fin 3 → ℕ) (hp : ∀ i,0<n i)
    (hu : ∀ i,n i≤4) (hs : ∑ i,n i≤9) :
    ∃ t∈domain,lengths t=n := by
  let t : Input := fun i => ⟨n i-1,by have := hp i; have := hu i; omega⟩
  have ht : lengths t=n := by
    funext i
    have := hp i
    simp only [lengths,t]
    omega
  exact ⟨t,(mem_domain t).mpr (by simpa [ht] using hs),ht⟩

def Extreme (t : Input) : Prop :=
  ∃ A B, ∃ f : AlphaIndexing (starPathGraph (lengths t)) A B,
    classIndex (f.vertex (tipRay (lengths t) 0 0))=0 ∧
    classDeficit (f.vertex (tipRay (lengths t) 1 0))=0

def outcome (t : Input) : Bool := decide (lengths t 2=1)

/-- The source's entire finite-domain assertion follows from the unrestricted
three-arm theorem; negative outcomes quantify over all alpha indexings. -/
theorem outcome_iff (t : Input) : outcome t=true ↔ Extreme t := by
  simpa only [outcome,decide_eq_true_eq,Extreme] using
    (three_tip_extreme_iff_unit (lengths t) (lengths_positive t)).symm

theorem source_domain_assertion :
    ∀ t∈domain, Extreme t ↔ lengths t 2=1 := by
  intro t _
  exact three_tip_extreme_iff_unit (lengths t) (lengths_positive t)


/-- The hub can be put in the script's first color class without changing
within-class indices or deficits at either designated tip. -/
def FixedClassExtreme (t : Input) : Prop :=
  ∃ A B, ∃ f : AlphaIndexing (starPathGraph (lengths t)) A B,
    (f.vertex none).isLeft=true ∧
    classIndex (f.vertex (tipRay (lengths t) 0 0))=0 ∧
    classDeficit (f.vertex (tipRay (lengths t) 1 0))=0

theorem fixedClassExtreme_iff (t : Input) : FixedClassExtreme t ↔ Extreme t := by
  constructor
  · rintro ⟨A,B,f,_,ha,hb⟩
    exact ⟨A,B,f,ha,hb⟩
  · rintro ⟨A,B,f,ha,hb⟩
    by_cases hc : (f.vertex none).isLeft=true
    · exact ⟨A,B,f,hc,ha,hb⟩
    · have hf : (f.vertex none).isLeft=false := Bool.eq_false_iff.mpr hc
      refine ⟨B,A,f.swapClasses,?_,?_,?_⟩
      · simp [swapClasses_color,hf]
      · simpa only [swapClasses_index] using ha
      · simpa only [swapClasses_deficit] using hb

theorem outcome_fixed_class_iff (t : Input) : outcome t=true ↔ FixedClassExtreme t :=
  (outcome_iff t).trans (fixedClassExtreme_iff t).symm

/-- There are 54 length triples, not 54 different unmarked isomorphism classes. -/
theorem domain_count : domain.card=54 := by decide +kernel

theorem positive_count : (domain.filter (fun t => outcome t=true)).card=16 := by
  decide +kernel

theorem negative_count : (domain.filter (fun t => outcome t=false)).card=38 := by
  decide +kernel

end ExactPath.RegressionExtremeTips
