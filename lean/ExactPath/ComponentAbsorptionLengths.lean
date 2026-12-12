import ExactPath.ComponentAbsorptionCounts
import ExactPath.ComponentSubdivisionIso

/-! # Positive edge-length interface to exact bounded-coordinate absorption -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (B : Set G.edgeSet)
  (A L : G.edgeSet → ℕ) (hG : G.IsTree)

/-- The actual fixed host contains exactly `A e - 1` interiors at fixed sites
and no new interiors elsewhere. Every original vertex is retained. -/
noncomputable abbrev lengthHost :=
  absorbedHost G (canonicalOrientation G) B (fun e => A e-1)

noncomputable def residualLength (f : (lengthHost G B A).edgeSet) : ℕ :=
  freshCount G (canonicalOrientation G) (fixedCount G B (fun e => A e-1))
    (residualCount G B (fun e => L e-1)) hG f+1

 theorem residualLength_positive (f : (lengthHost G B A).edgeSet) :
    0<residualLength G B A L hG f := Nat.succ_pos _

/-- Exact bounded-coordinate absorption for the literal full-subdivision API.
No isomorphism or selected-edge presentation is supplied by the caller. -/
noncomputable def absorbFullIso (hfixed : ∀ e ∈ B,L e=A e) :
    full (lengthHost G B A) (residualLength G B A L hG) ≃g full G L :=
  (countIso (lengthHost G B A) (canonicalOrientation _) _ _
    (by funext f; exact Nat.add_sub_cancel _ 1)).trans
      (absorbIso G (canonicalOrientation G) B (fun e => A e-1) (fun e => L e-1) hG
        (fun e he => congrArg (fun n => n-1) (hfixed e he)))

@[simp] theorem absorbFullIso_original (hfixed : ∀ e ∈ B,L e=A e) (v : V) :
    absorbFullIso G B A L hG hfixed (.inl (.inl v))=.inl v := by
  let k := freshCount G (canonicalOrientation G) (fixedCount G B (fun e => A e-1))
    (residualCount G B (fun e => L e-1)) hG
  have hk : (fun e => residualLength G B A L hG e-1)=k := by
    funext e
    exact Nat.add_sub_cancel _ 1
  have hf : ∀ e ∈ B,(L e-1)=(A e-1) :=
    fun e he => congrArg (fun n => n-1) (hfixed e he)
  exact (congrArg (absorbIso G (canonicalOrientation G) B (fun e => A e-1)
    (fun e => L e-1) hG hf)
    (countIso_original (lengthHost G B A) (canonicalOrientation _) _ k hk (.inl v))).trans
      (absorbIso_original G (canonicalOrientation G) B _ _ hG hf v)

end ExactPath.ComponentAbsorption
