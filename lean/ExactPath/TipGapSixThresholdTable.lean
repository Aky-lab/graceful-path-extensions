import ExactPath.TipGapSixTheorem
import ExactPath.TipGapFiniteThreshold

namespace ExactPath.TipGap.Finite
open RegularGap
set_option maxHeartbeats 0
set_option Elab.async false

def sixTableRanks : Fin 4 → Fin 6 → Fin 6 := ![
  ![0,3,4,5,1,2], ![0,4,3,5,2,1], ![1,4,2,3,0,5], ![1,4,2,3,0,5]]
def sixTableGap : Fin 4 → Fin 7 := ![1,3,1,3]
def sixTableThresholds : Fin 4 → Fin 8 → Option ℕ := ![
  ![some 7,some 4,some 3,some 1,some 2,some 5,some 6,some 7],
  ![some 7,some 4,none,some 3,some 2,none,some 6,some 7],
  ![some 7,some 5,some 4,some 1,some 2,some 3,some 6,some 7],
  ![some 7,some 5,none,some 3,some 2,none,some 6,some 7]]

theorem sixTableRanks_bijective (i : Fin 4) : Function.Bijective (sixTableRanks i) := by
  fin_cases i <;> decide +kernel

theorem sixTable_initial (i : Fin 4) :
    (codeLengths sixCode (fun v => (sixTableRanks i v).val)).Nodup := by
  fin_cases i <;> decide +kernel

theorem sixTable_first (i : Fin 4) :
    (firstInventory sixCode 1 (sixTableRanks i) (sixTableGap i)).Nodup := by
  fin_cases i <;> decide +kernel

def SixTableEntry (i : Fin 4) (q : Fin 8) : Prop :=
  match sixTableThresholds i q with
  | some D => 1≤D ∧ D≤7 ∧ CodeThreshold (appendParent sixCode 1)
      (firstNat (sixTableRanks i) (sixTableGap i)) q D
  | none => ¬(codeLengths (appendParent sixCode 1)
      (fun v => openRank q (firstNat (sixTableRanks i) (sixTableGap i) v))).Nodup

instance (i : Fin 4) (q : Fin 8) : Decidable (SixTableEntry i q) := by
  unfold SixTableEntry
  split <;> infer_instance

theorem sixTable_entries : ∀ i q, SixTableEntry i q := by decide +kernel

theorem sixTable_no_matching_distance : ∀ i q,
    sixTableThresholds i q≠some (Nat.dist (openRank q (sixTableGap i)) q) := by
  decide +kernel

/-- All four rows of the source threshold table, including its dashes, concern
actual graceful first extensions on the six-vertex graph. -/
theorem six_threshold_table (i : Fin 4) :
    ∃ f : GracefulLabeling (codeGraph sixCode) 5,
      (f.label : Fin 6 → Fin 6)=sixTableRanks i ∧
      ∃ F : GracefulLabeling (codeGraph (appendParent sixCode 1)) 6,
        (∀ v, (F.label v).val=firstNat (sixTableRanks i) (sixTableGap i) v) ∧
        ∀ q : Fin 8, match sixTableThresholds i q with
        | some D => 1≤D ∧ D≤7 ∧ HasThreshold (codeGraph (appendParent sixCode 1))
            (fun v => (F.label v).val) q D
        | none => ¬Regular (codeGraph (appendParent sixCode 1))
            (fun v => (F.label v).val) q := by
  let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective (sixTableRanks i) (sixTableRanks_bijective i)
  obtain ⟨f,hf⟩ := (codeLengths_iff_graceful sixCode_good e).mp (sixTable_initial i)
  obtain ⟨F,hF⟩ := (first_iff_graceful sixCode_good 1 e (sixTableGap i)).mp (sixTable_first i)
  refine ⟨f,by rw [hf]; rfl,F,hF,?_⟩
  intro q
  have hh := sixTable_entries i q
  unfold SixTableEntry at hh
  cases heq : sixTableThresholds i q with
  | some D =>
    simp only [heq] at hh ⊢
    refine ⟨hh.1,hh.2.1,?_⟩
    have hfun : (fun v => (F.label v).val)=firstNat (sixTableRanks i) (sixTableGap i) := funext hF
    rw [hfun,code_threshold_iff (good_appendParent sixCode_good 1)]
    exact hh.2.2
  | none =>
    simp only [heq] at hh ⊢
    have hfun : (fun v => (F.label v).val)=firstNat (sixTableRanks i) (sixTableGap i) := funext hF
    rw [hfun,code_regular_iff (good_appendParent sixCode_good 1)]
    exact hh

end ExactPath.TipGap.Finite
