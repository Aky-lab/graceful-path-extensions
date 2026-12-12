import ExactPath.TipGapSmallTheorem
import ExactPath.TipGapJointTransport

namespace ExactPath.TipGap.Finite
open RegularGap

/-- The literal two-leaf graph and the encoded parent graph have exactly the
same prescribed joint ranks, with the initial labeling kept fixed. -/
theorem literal_joint_encoded {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) (f : GracefulLabeling (codeGraph p) n) (x y : Fin (n+3))
    (hh : JointAt f r x y) :
    ∃ H : GracefulLabeling (codeGraph (finalCode p r)) (n+2),
      ∀ v, (H.label v).val=jointNat f.label x y v := by
  obtain ⟨H,hH⟩ := hh
  let e := secondAppendIso hp r
  refine ⟨H.pullback e.symm,?_⟩
  intro v
  obtain ⟨w,rfl⟩ := e.surjective v
  change (H.label (e.symm (e w))).val = _
  rw [e.symm_apply_apply,hH]
  rcases w with (w|w)|w
  · simp [e,jointNat,sumRanks]
  · fin_cases w; simp [e,jointNat,sumRanks]
  · fin_cases w; simp [e,jointNat,sumRanks]

/-- An exact named-order characterization using actual two-leaf graph
extensions, rather than merely the numerical checker predicate. -/
theorem nine_joint_table_iff_literal_separated (t : List (Fin 9)) :
    t∈jointTables nineCode 8 ↔
      ∃ f : GracefulLabeling (codeGraph nineCode) 8, List.ofFn f.label=t ∧
        ∃ x y : Fin 11, 1<Nat.dist x.val y.val ∧ JointAt f 8 x y := by
  rw [nine_joint_table_iff_separated]
  constructor
  · rintro ⟨f,hf,x,y,hxy,H,hH⟩
    exact ⟨f,hf,x,y,hxy,encoded_joint_literal nineCode_good 8 f x y H hH⟩
  · rintro ⟨f,hf,x,y,hxy,hh⟩
    obtain ⟨H,hH⟩ := literal_joint_encoded nineCode_good 8 f x y hh
    exact ⟨f,hf,x,y,hxy,H,hH⟩

/-- The separated example is also a literal graph extension with the exact
initial source ranks and final new ranks 8 and 4. -/
theorem nine_literal_separated_witness :
    ∃ f : GracefulLabeling (codeGraph nineCode) 8,
      (f.label : Fin 9 → Fin 9)=nineWitnessRanks ∧ JointAt f 8 8 4 := by
  obtain ⟨f,hf,H,hH⟩ := nine_separated_witness
  exact ⟨f,hf,encoded_joint_literal nineCode_good 8 f 8 4 H hH⟩

end ExactPath.TipGap.Finite
