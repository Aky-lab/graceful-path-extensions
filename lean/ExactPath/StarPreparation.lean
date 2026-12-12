import ExactPath.StarSeedPreparation
import ExactPath.StarConnectorBounds

namespace ExactPath.StarConnector
universe u

/-- All seed choices and exact residual even vertex counts, made at once.
The equations ensure that preparation never changes any prescribed length. -/
structure Preparation {h : ℕ} {C D : Type u} {P : Fin h → Type u}
    [Fintype C] [Fintype D] [∀ i, Fintype (P i)]
    (G : SimpleGraph C) (H : SimpleGraph D) (Q : ∀ i, SimpleGraph (P i))
    (r₀ : C) (s₀ : D) (s : ∀ i, P i) (c L₀ : ℕ) (L : Fin h → ℕ) where
  center : Seed G r₀ c
  distinguished : Seed H s₀ c
  peripheral : ∀ i, Seed (Q i) (s i) c
  half : ℕ
  halves : Fin h → ℕ
  exact_distinguished : L₀=center.length+distinguished.length+2*half+1
  exact_peripheral : ∀ i, L i=(peripheral i).length+2*halves i+1

/-- The uniform seed theorem supplies every preparation, with arbitrarily many
peripherals and no restrictions on the prescribed connector parities. -/
theorem exists_preparation {h : ℕ} {C D : Type u} {P : Fin h → Type u}
    [Fintype C] [Fintype D] [∀ i, Fintype (P i)]
    (G : SimpleGraph C) (H : SimpleGraph D) (Q : ∀ i, SimpleGraph (P i))
    (r₀ : C) (s₀ : D) (s : ∀ i, P i) (b L₀ : ℕ) (L : Fin h → ℕ)
    (hG : G.IsTree) (hH : H.IsTree) (hQ : ∀ i, (Q i).IsTree)
    (hC : Fintype.card C≤b) (hD : Fintype.card D≤b)
    (hP : ∀ i, Fintype.card (P i)≤b)
    (hL₀ : 2*UniformTailSeed.c b≤L₀) (hL : ∀ i, 2*UniformTailSeed.c b≤L i) :
    Nonempty (Preparation G H Q r₀ s₀ s (UniformTailSeed.c b) L₀ L) := by
  classical
  obtain ⟨S,_⟩ := exists_seed G r₀ b 0 (by omega) hC hG
  obtain ⟨T,hT,hTpar⟩ := exists_seed_odd_remainder H s₀ b L₀ S.length
    hD hH (by have := S.length_lt; omega) hL₀
  have hp : ∀ i, ∃ U : Seed (Q i) (s i) (UniformTailSeed.c b),
      U.length<L i ∧ (L i-U.length)%2=1 := by
    intro i
    simpa using exists_seed_odd_remainder (Q i) (s i) b (L i) 0 (hP i) (hQ i)
      (Nat.zero_le _) (hL i)
  choose U hU hUpar using hp
  refine ⟨⟨S,T,U,(L₀-S.length-T.length-1)/2,
    (fun i => (L i-(U i).length-1)/2),?_,?_⟩⟩
  · omega
  · intro i
    change L i=(U i).length+2*((L i-(U i).length-1)/2)+1
    have := hU i
    have := hUpar i
    omega

namespace Preparation
variable {h : ℕ} {C D : Type u} {P : Fin h → Type u}
  [Fintype C] [Fintype D] [∀ i, Fintype (P i)]
  {G : SimpleGraph C} {H : SimpleGraph D} {Q : ∀ i, SimpleGraph (P i)}
  {r₀ : C} {s₀ : D} {s : ∀ i, P i} {c L₀ : ℕ} {L : Fin h → ℕ}

theorem half_room (A : Preparation G H Q r₀ s₀ s c L₀ L) (E : ℕ)
    (hL : 12*E+50*c+60≤L₀) : 3*(E+3*c+3)<A.half := by
  have := A.center.length_lt
  have := A.distinguished.length_lt
  have := A.exact_distinguished
  omega

/-- Exact counts of the prepared pieces equal their unprepared counts. -/
theorem distinguished_order (A : Preparation G H Q r₀ s₀ s c L₀ L) :
    (Fintype.card C+A.center.length)+(Fintype.card D+A.distinguished.length)+2*A.half =
      Fintype.card C+Fintype.card D+L₀-1 := by
  have := A.exact_distinguished
  omega

theorem peripheral_order (A : Preparation G H Q r₀ s₀ s c L₀ L) (i : Fin h) :
    (Fintype.card (P i)+(A.peripheral i).length)+2*A.halves i =
      Fintype.card (P i)+L i-1 := by
  have := A.exact_peripheral i
  omega

end Preparation
end ExactPath.StarConnector
