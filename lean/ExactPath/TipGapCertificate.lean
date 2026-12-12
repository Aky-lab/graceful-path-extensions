import ExactPath.TipGapCertificate0
import ExactPath.TipGapCertificate1
import ExactPath.TipGapMiddleRanks

namespace ExactPath.TipGap

/-- Complementing ranks, with the four interchangeable leaf names unchanged. -/
def reflectCore (c : Core) : Core := fun i => Fin.revPerm (c i)

def lowerRepresentatives : List Core :=
  representatives0 ++ representatives1

def representatives : List Core :=
  lowerRepresentatives ++ lowerRepresentatives.map reflectCore

theorem searchAt_first {a : Fin 10} {c : Core} (hm : c ∈ coreSearchAt a) : c 0 = a := by
  unfold coreSearchAt at hm
  obtain ⟨b, _, hm⟩ := List.mem_flatMap.mp hm
  unfold coreSearchAtAB at hm
  split at hm
  · simp at hm
  · obtain ⟨x, _, hm⟩ := List.mem_flatMap.mp hm
    split at hm
    · simp at hm
    · obtain ⟨d, _, hm⟩ := List.mem_flatMap.mp hm
      split at hm
      · simp at hm
      · obtain ⟨u, _, hm⟩ := List.mem_flatMap.mp hm
        split at hm
        · simp at hm
        · obtain ⟨r, _, hm⟩ := List.mem_flatMap.mp hm
          split at hm
          · simp only [List.mem_singleton] at hm
            rw [hm]
            rfl
          · simp at hm

theorem coreSearchAt_complete (c : Core) (hc : CoreGraceful c) :
    c ∈ coreSearchAt (c 0) := by
  have hm := coreSearch_complete c hc
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hm
  rw [searchAt_first ha]
  exact ha

theorem core_mem_lower (c : Core) (hc : CoreGraceful c) (hl : (c 0).val < 2) :
    c ∈ lowerRepresentatives := by
  have hm := coreSearchAt_complete c hc
  generalize h : c 0 = a at hm hl
  fin_cases a
  · change c ∈ coreSearchAt 0 at hm
    rw [searchAt0] at hm
    simp only [lowerRepresentatives, List.mem_append]
    tauto
  · change c ∈ coreSearchAt 1 at hm
    rw [searchAt1] at hm
    simp only [lowerRepresentatives, List.mem_append]
    tauto
  all_goals norm_num at hl

theorem actual_core_mem_lower (f : GracefulLabeling tenGraph 9)
    (hl : (f.label 0).val < 5) : coreOf f.label ∈ lowerRepresentatives := by
  apply core_mem_lower _ (graceful_core f)
  change (f.label 0).val < 2
  by_contra h
  exact graceful_no_middle f (by omega) hl

/-- Complete coverage of all initial named-vertex graceful orders. The upper
half is obtained from the already-proved graph-level rank-complement operation,
not an assumed search symmetry. -/
theorem actual_core_mem (f : GracefulLabeling tenGraph 9) :
    coreOf f.label ∈ representatives := by
  by_cases hl : (f.label 0).val < 5
  · apply List.mem_append.mpr
    exact Or.inl (actual_core_mem_lower f hl)
  · apply List.mem_append.mpr
    apply Or.inr
    apply List.mem_map.mpr
    refine ⟨coreOf f.complement.label, ?_, ?_⟩
    · apply actual_core_mem_lower f.complement
      change (Fin.revPerm (f.label 0)).val < 5
      rw [rev_value]
      omega
    · funext i
      apply Fin.ext
      change (Fin.revPerm (Fin.revPerm (f.label (Fin.castAdd 4 i)))).val =
        (f.label (Fin.castAdd 4 i)).val
      simp only [rev_value]
      have := (f.label (Fin.castAdd 4 i)).isLt
      omega

end ExactPath.TipGap
