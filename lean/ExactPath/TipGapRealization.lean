import ExactPath.TipGapBase
import Mathlib.Logic.Equiv.Fintype

namespace ExactPath.TipGap

theorem tenGraph_card_edges : Nat.card tenGraph.edgeSet = 9 := by
  rw [← Nat.card_congr tenEdgeEquiv]
  simp

/-- Collision-freeness of the computed core inventory is sufficient, not merely
necessary, for gracefulness of every bijective named-vertex order with that core. -/
theorem graceful_of_core (f : Fin 10 ≃ Fin 10) (hc : CoreGraceful (coreOf f)) :
    IsGracefulOrder tenGraph f := by
  apply (isGracefulOrder_iff_length_injective f tenGraph_card_edges).mpr
  have hn := (oldLengths_perm f id).nodup_iff.mp hc.2
  rw [List.nodup_ofFn] at hn
  intro e e' heq
  obtain ⟨i,rfl⟩ := tenEdgeEquiv.surjective e
  obtain ⟨j,rfl⟩ := tenEdgeEquiv.surjective e'
  apply congrArg tenEdgeEquiv
  exact hn heq

/-- Every admissible six-core assignment extends to a genuine graceful
labeling of the original named graph. -/
theorem core_realizable (c : Core) (hc : CoreGraceful c) :
    ∃ f : GracefulLabeling tenGraph 9, coreOf f.label = c := by
  classical
  have hi : Function.Injective c := List.nodup_ofFn.mp hc.1
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castAdd 4 : Fin 6 → Fin 10) c
    (Fin.castAdd_injective 6 4) hi
  have hcore : coreOf σ = c := funext hσ
  have hg := graceful_of_core σ (hcore.symm ▸ hc)
  obtain ⟨f,hf⟩ := hg
  exact ⟨f, by rw [hf]; exact hcore⟩

end ExactPath.TipGap
