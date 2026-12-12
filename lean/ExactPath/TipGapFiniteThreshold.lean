import ExactPath.TipGapFiniteGraph
import ExactPath.RegularGap

namespace ExactPath.TipGap.Finite
open RegularGap

theorem code_regular_iff {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (f : Fin (n+1) → ℕ) (h : ℕ) :
    Regular (codeGraph p) f h ↔ (codeLengths p (fun v => openRank h (f v))).Nodup := by
  rw [codeLengths,List.nodup_ofFn]
  constructor
  · intro hi i j hij
    apply (codeEdgeEquiv hp).injective
    exact hi hij
  · intro hi e e' he
    obtain ⟨i,rfl⟩ := (codeEdgeEquiv hp).surjective e
    obtain ⟨j,rfl⟩ := (codeEdgeEquiv hp).surjective e'
    exact congrArg (codeEdgeEquiv hp) (hi he)

def CodeThreshold {n : ℕ} (p : ParentCode n) (f : Fin (n+1) → ℕ) (h D : ℕ) : Prop :=
  ∀ i : Fin n, ((f (p i)<h ∧ h≤f i.succ) ∨ (f i.succ<h ∧ h≤f (p i))) ↔
    D≤Nat.dist (f (p i)) (f i.succ)

instance {n : ℕ} (p : ParentCode n) (f : Fin (n+1) → ℕ) (h D : ℕ) :
    Decidable (CodeThreshold p f h D) := by unfold CodeThreshold; infer_instance

theorem code_threshold_iff {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (f : Fin (n+1) → ℕ) (h D : ℕ) :
    HasThreshold (codeGraph p) f h D ↔ CodeThreshold p f h D := by
  constructor
  · intro hh i
    simpa [codeEdgeEquiv,codeEdge,edgeCrossesGap_mk] using hh (codeEdgeEquiv hp i)
  · intro hh e
    obtain ⟨i,rfl⟩ := (codeEdgeEquiv hp).surjective e
    simpa [codeEdgeEquiv,codeEdge,edgeCrossesGap_mk] using hh i

end ExactPath.TipGap.Finite
