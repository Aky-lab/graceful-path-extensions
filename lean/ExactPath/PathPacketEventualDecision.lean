import ExactPath.PathPacketDecision

namespace ExactPath.QuotientPacket
open ExactPath.PathPacketBoundary
universe u
variable {I : Type u} {Q : SimpleGraph I} {r : I} [DecidableEq I]

namespace AffinePathFamily
variable {E : RootedEdgeEncoding Q r} (F : AffinePathFamily E)

/-- Executable propagation of the signed affine forms. -/
def formFuel : ℕ → I → SignedPacketForm
  | 0, _ => SignedPacketForm.root
  | k+1, i => if hi : i=r then SignedPacketForm.root else
      (formFuel k (E.parent i)).next (F.preserve i hi)
        (F.widthOffset (E.parent i)) (F.shiftSlope i hi) (F.shiftOffset i hi)

theorem formFuel_eq (k : ℕ) (i : I) (hk : E.rank i<k) :
    F.formFuel k i=F.form i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases hi : i=r
    · subst i; simp [formFuel]
    · rw [formFuel,dif_neg hi,form,propagate_child _ _ _ _ i hi]
      have hp := E.parent_lt i hi
      rw [ih (E.parent i) (by omega)]
      rfl

def constraintExec (i : I) : Constraint :=
  let f := F.formFuel (E.rank i+1) i
  Constraint.ofSign f.sign f.drift f.offset (F.widthOffset i) (F.odd i)

@[simp] theorem constraintExec_eq (i : I) : F.constraintExec i=F.constraint i := by
  simp only [constraintExec,F.formFuel_eq (E.rank i+1) i (by omega),constraint]

/-- Finite eventual feasibility test. The enumeration is ordinary input data,
not a labeling or proof oracle; repetitions are harmless. -/
def decideEventual (enumeration : List I) : Bool :=
  let qs := enumeration.map F.constraintExec
  decide (((upperEnvelope (F.widthOffset r) qs).sub (lowerEnvelope qs)).Nonnegative)

variable [Fintype I]

theorem decideEventual_eq_true_iff (enumeration : List I)
    (covers : ∀ i,i∈enumeration) :
    F.decideEventual enumeration=true ↔
      Eventually (fun a => ∃ R,(F.scheme a).Feasible R) := by
  let qs := enumeration.map F.constraintExec
  have hforall (P : Constraint → Prop) : (∀ q ∈ qs,P q) ↔ ∀ i,P (F.constraint i) := by
    simp only [qs,List.forall_mem_map,constraintExec_eq]
    exact ⟨fun h i => h i (covers i),fun h i _ => h i⟩
  have hv (a : ℕ) (R : ℤ) : Valid (F.widthOffset r) qs a R ↔
      Valid (F.widthOffset r) F.constraints a R := by
    simp only [Valid,InRange,hforall,F.forall_constraints]
  have he : Eventually (fun a => ∃ R,Valid (F.widthOffset r) qs a R) ↔
      Eventually (fun a => ∃ R,Valid (F.widthOffset r) F.constraints a R) := by
    simp_rw [hv]
  rw [F.eventually_feasible_iff,←he,eventual_feasible_iff_gap]
  exact decide_eq_true_iff

end AffinePathFamily
end ExactPath.QuotientPacket
