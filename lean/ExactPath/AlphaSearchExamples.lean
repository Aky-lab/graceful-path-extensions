import ExactPath.UniformTailSeedBound

/-! Runtime smoke tests. These commands execute the definitions; they do not
use compiler-trusted decision tactics or introduce evaluation-dependent theorems. -/
namespace ExactPath

/-- info: true -/
#guard_msgs in
#eval AlphaSearch.hasAlpha 0 (⊥ : SimpleGraph (Fin 1))

/-- info: false -/
#guard_msgs in
#eval AlphaSearch.hasAlpha 1 (⊥ : SimpleGraph (Fin 2))

/-- info: 0 -/
#guard_msgs in
#eval UniformTailSeed.c 0

/-- info: 3 -/
#guard_msgs in
#eval UniformTailSeed.c 1

end ExactPath
