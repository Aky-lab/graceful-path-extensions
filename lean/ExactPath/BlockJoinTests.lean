import ExactPath.BlockJoin

/-! Boundary regression examples for the concrete graph and palette construction. -/
namespace ExactPath.BlockJoinTests

noncomputable def singletonGraceful : GracefulLabeling (⊥ : SimpleGraph (Fin 1)) 0 where
  label := Equiv.refl _
  colors := by
    letI : IsEmpty ((⊥ : SimpleGraph (Fin 1)).edgeSet) :=
      ⟨fun e => by simpa using e.property⟩
    exact Equiv.equivOfIsEmpty _ _
  edge_length e := by simpa using e.property

noncomputable def singletonLow : AlphaLabeling (⊥ : SimpleGraph (Fin 1)) 0 where
  toGracefulLabeling := singletonGraceful
  cut := 1
  cut_le := by omega
  cross _ _ h := False.elim h

noncomputable def singletonHigh : AlphaLabeling (⊥ : SimpleGraph (Fin 1)) 0 where
  toGracefulLabeling := singletonGraceful
  cut := 0
  cut_le := by omega
  cross _ _ h := False.elim h

/-- Joining two singleton graphs produces an alpha-labeled actual one-edge tree. -/
noncomputable def twoSingletons :
    AlphaLabeling (bridgeGraph (⊥ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin 1)) 0 0) 1 :=
  singletonLow.blockJoin singletonHigh 0 0 (by rfl) (by decide)

example : twoSingletons.cut = 1 := rfl
example : (twoSingletons.label (.inl 0)).val = 0 := rfl
example : (twoSingletons.label (.inr 0)).val = 1 := rfl

/-- The left exterior gap raises every outer label. -/
example {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n m : ℕ}
    (f : GracefulLabeling G n) (g : GracefulLabeling H m) (y : W) :
    (intervalLabel f g 0 (by omega) (.inr y)).val = (g.label y).val+(n+1) := by
  simp

/-- The right exterior gap leaves every outer label fixed. -/
example {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n m : ℕ}
    (f : GracefulLabeling G n) (g : GracefulLabeling H m) (y : W) :
    (intervalLabel f g (m+1) (by omega) (.inr y)).val = (g.label y).val := by
  simp [(g.label y).isLt]

/-- Inner singleton intervals are legal at every cut. -/
example {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {m : ℕ}
    (f : GracefulLabeling G 0) (g : GracefulLabeling H m) (p : ℕ) (hp : p ≤ m+1) (x : V) :
    (intervalLabel f g p hp (.inl x)).val = p := by
  have := (f.label x).isLt
  simp only [intervalLabel_inl]
  omega

end ExactPath.BlockJoinTests
