import ExactPath.BlockJoinInterval
import ExactPath.BlockJoinTests

namespace ExactPath.BlockJoinTests

/-- Right-exterior insertion of two singletons is legal, even though it is not
the high-mark all-crossing orientation used by the simpler block constructor. -/
example : IsGracefulOrder
    (bridgeGraph (⊥ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin 1)) 0 0)
    (intervalLabel singletonGraceful singletonGraceful 1 (by omega)) :=
  intervalJoin_right_exterior singletonGraceful singletonGraceful 0 0 rfl

/-- A genuine nonempty noncrossing palette is accepted: the singleton is inserted
before a one-edge tree, and the bridge occupies the missing difference two. -/
example : IsGracefulOrder
    (bridgeGraph (⊥ : SimpleGraph (Fin 1))
      (bridgeGraph (⊥ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin 1)) 0 0) 0 (.inr 0))
    (intervalLabel singletonGraceful twoSingletons.toGracefulLabeling 0 (by omega)) :=
  intervalJoin_left_exterior singletonGraceful twoSingletons.toGracefulLabeling 0 (.inr 0) rfl

/-- Necessity rejects an actual collision: inserting a two-vertex block at an
exterior gap of a one-edge outer graph leaves both edges with difference one. -/
example {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : GracefulLabeling G 1) (g : GracefulLabeling H 1) (r : V) (w : W) :
    ¬IsGracefulOrder (bridgeGraph G H r w) (intervalLabel f g 0 (by omega)) := by
  intro h
  obtain ⟨t, ht, hc, hb⟩ := (intervalJoin_graceful_iff f g 0 (by omega) r w).mp h
  let e : H.edgeSet := g.colors.symm 0
  have hnc : ¬edgeCrossesGap (fun x => (g.label x).val) 0 e.val := by
    induction e.val using Sym2.inductionOn with
    | _ x y => simp
  have hprefix := (hc e).mp hnc
  have he : (g.colors e).val+1 = 1 := by simp [e]
  rw [he] at hprefix
  have := IntervalPalette.prefix_lower hprefix
  omega

end ExactPath.BlockJoinTests
