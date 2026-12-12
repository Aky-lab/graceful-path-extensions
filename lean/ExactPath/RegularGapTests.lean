import ExactPath.RegularGapPath
import ExactPath.BlockJoinTests

namespace ExactPath.RegularGapTests

open RegularGap BlockJoinTests

private theorem singleton_connected : (⊥ : SimpleGraph (Fin 1)).Connected := by
  letI : Subsingleton (Fin 1) := ⟨fun x y => Fin.ext (by have := x.isLt; have := y.isLt; omega)⟩
  exact SimpleGraph.Connected.of_subsingleton

/-- A non-vacuous arbitrary-length positive regression: the singleton has a ready tip. -/
example (k : ℕ) : RuleChain singletonGraceful 0 singletonGraceful 0 k := by
  apply ready_arbitrarily_many singletonGraceful 0 k singletonGraceful 0 singleton_connected
  constructor
  · intro e; simpa using e.property
  · norm_num [leafDistance, openRank, ruleGap, singletonGraceful, Nat.dist]

/-- An actual successful first insertion of length two, for which the new tip
cannot be extended by the same rule. No assumed suffix sequence is involved. -/
example : ∃ f' : GracefulLabeling
    (LeafGraph (⊥ : SimpleGraph (Fin 1))
      (bridgeGraph (⊥ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin 1)) 0 0) 0 (.inl 0)) (0+1+1),
    f'.label = intervalLabel singletonGraceful twoSingletons.toGracefulLabeling 2 (by omega) ∧
    ¬IsGracefulOrder
      (LeafGraph (⊥ : SimpleGraph (Fin 1))
        (LeafGraph (⊥ : SimpleGraph (Fin 1))
          (bridgeGraph (⊥ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin 1)) 0 0) 0 (.inl 0)) 0 (.inl 0))
      (intervalLabel singletonGraceful f' (ruleGap f' (.inl 0)) (ruleGap_le f' (.inl 0))) := by
  obtain ⟨f', hf'⟩ := intervalJoin_right_exterior singletonGraceful
    twoSingletons.toGracefulLabeling 0 (.inl 0) (by rfl)
  refine ⟨f', hf', ?_⟩
  have hG := bridgeGraph_connected (⊥ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin 1))
    0 0 singleton_connected singleton_connected
  rw [tip_rule_continues_iff_one singletonGraceful twoSingletons.toGracefulLabeling
    hG 2 (by omega) 0 (.inl 0) f' hf' (by rfl)]
  change leafDistance 2 0 ≠ 1
  norm_num [leafDistance, openRank, Nat.dist]

end ExactPath.RegularGapTests
