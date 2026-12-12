import ExactPath.MultiscaleAllocation
import ExactPath.ComparableSizeAllocation
import ExactPath.SimultaneousApproximation
import Mathlib.Analysis.Asymptotics.Lemmas

/-! The fixed-quotient asymptotic margin inequality. The epsilon is the literal
constant in the five-site proof, and seed orders may tend to infinity provided
they are little-o of the major scale. -/
namespace ExactPath.MultiscaleAllocation
open scoped BigOperators
open Filter Asymptotics

/-- The source's fixed approximation tolerance. -/
noncomputable def epsilon (m : ℕ) : ℝ := 1/(10000*((m:ℝ)+1)^3)

theorem epsilon_pos (m : ℕ) : 0<epsilon m := by unfold epsilon; positivity

theorem twice_epsilon_le_sixth (m : ℕ) : 2*epsilon m≤1/6 := by
  have hm : (1:ℝ)≤(m:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hc : (1:ℝ)≤((m:ℝ)+1)^3 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hm 3
  have he : epsilon m≤1/10000 := by
    unfold epsilon
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  nlinarith

/-- Even after doubling the source epsilon to absorb a little-o remainder,
the group correction consumes at most one twelfth of the major scale. -/
theorem epsilon_correction_reserve (m : ℕ) :
    200*((m:ℝ)+1)^2*(m:ℝ)*(2*epsilon m)≤1/12 := by
  have hm : 0≤(m:ℝ) := Nat.cast_nonneg m
  have hpos : 0<(m:ℝ)+1 := by positivity
  have he : 200*((m:ℝ)+1)^2*(m:ℝ)*(2*epsilon m)=(m:ℝ)/(25*((m:ℝ)+1)) := by
    unfold epsilon
    field_simp
    <;> ring
  rw [he]
  apply (div_le_iff₀ (show 0<25*((m:ℝ)+1) by positivity)).mpr
  nlinarith

/-- An analytic margin lemma, independent of the parity choices at each time.
Only the scale grows; the quotient and group counts stay fixed. -/
theorem eventually_sufficient_of_bounds (m q : ℕ)
    (X C E W D : ℕ → ℝ) (hX : Tendsto X atTop atTop)
    (hC : C =o[atTop] X) (hE : E =o[atTop] X)
    (hW : ∀ᶠ t in atTop,X t/3≤W t)
    (hD : ∀ᶠ t in atTop,D t≤(m:ℝ)*(epsilon m*X t+E t)+3*(q:ℝ)) :
    ∀ᶠ t in atTop,
      100*((q:ℝ)+1)^2*(C t+1)+200*((m:ℝ)+1)^2*D t≤W t := by
  let A : ℝ := 100*((q:ℝ)+1)^2
  let B : ℝ := 600*((m:ℝ)+1)^2*(q:ℝ)
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hcb := hC.bound (show 0<1/(8*A) by positivity)
  have heb := hE.bound (epsilon_pos m)
  filter_upwards [hX.eventually (eventually_ge_atTop (max 1 (8*(A+B)))),hcb,heb,hW,hD]
    with t hxt hct het hwt hdt
  have hx1 : 1≤X t := le_trans (le_max_left _ _) hxt
  have hx0 : 0≤X t := by linarith
  have hxlarge : 8*(A+B)≤X t := le_trans (le_max_right _ _) hxt
  simp only [Real.norm_eq_abs,abs_of_nonneg hx0] at hct het
  have hc : A*C t≤X t/8 := by
    have hh := mul_le_mul_of_nonneg_left ((le_abs_self (C t)).trans hct) hA.le
    field_simp at hh ⊢
    nlinarith
  have he : E t≤epsilon m*X t := (le_abs_self (E t)).trans het
  have hdc : 200*((m:ℝ)+1)^2*D t≤X t/12+B := by
    have hd : D t≤(m:ℝ)*(2*epsilon m*X t)+3*(q:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) m)]
    have hh := mul_le_mul_of_nonneg_left hd (show 0≤200*((m:ℝ)+1)^2 by positivity)
    have hr := mul_le_mul_of_nonneg_right (epsilon_correction_reserve m) hx0
    dsimp [B]
    nlinarith
  change A*(C t+1)+200*((m:ℝ)+1)^2*D t≤W t
  nlinarith

/-- The simultaneous approximation theorem chooses the entire even vector
once, before passage along the major-scale sequence. Its entries are at least
three, and equal limiting ratios receive equal piece counts. -/
theorem exists_fixed_even_piece_counts {m : ℕ} (v : Fin m → ℝ)
    (hv : ∀ g,0<v g) (B : ℕ) :
    ∃ K₀ : ℕ, B<K₀ ∧ ∃ k : Fin m → ℕ,
      (∀ g,3≤k g) ∧ (∀ g,Even (k g)) ∧
      (∀ g,|(k g:ℝ)-(K₀:ℝ)*v g|<epsilon m) ∧
      (∀ g h,v g=v h → k g=k h) ∧
      ∃ name : Fin (∑ g,k g) → Fin m, Function.Surjective name ∧
        ∀ g,(∑ i,if name i=g then (1:ℝ) else 0)=(k g:ℝ) := by
  obtain ⟨K₀,hK,k,hk,heven,happrox,heq⟩ :=
    exists_large_simultaneous_even_approximation v hv (epsilon m) (epsilon_pos m) B 3
  obtain ⟨name,hn,hcount⟩ := exists_piece_group_map k (fun g => by have := hk g; omega)
  exact ⟨K₀,hK,k,hk,heven,happrox,heq,name,hn,hcount⟩

/-- Finitely many little-o group remainders can be dominated by one nonnegative
little-o error function without changing the coefficient of epsilon X. -/
theorem common_group_remainder {m : ℕ} (S : ℕ → Fin m → ℕ)
    (X : ℕ → ℝ) (v : Fin m → ℝ) (K₀ : ℕ) (k : Fin m → ℕ)
    (happrox : ∀ g,|(k g:ℝ)-(K₀:ℝ)*v g|≤epsilon m)
    (hrem : ∀ g,(fun t => (S t g:ℝ)-(K₀:ℝ)*v g*X t) =o[atTop] X) :
    ∃ E : ℕ → ℝ, E =o[atTop] X ∧ (∀ t,0≤E t) ∧
      ∀ t,0≤X t → ∀ g,|(S t g:ℝ)-(k g:ℝ)*X t|≤epsilon m*X t+E t := by
  classical
  let E : ℕ → ℝ := fun t => ∑ g,|(S t g:ℝ)-(K₀:ℝ)*v g*X t|
  have hE : E =o[atTop] X := IsLittleO.sum (fun g _ => (hrem g).abs_left)
  refine ⟨E,hE,fun t => Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro t ht g
  have he : |(S t g:ℝ)-(K₀:ℝ)*v g*X t|≤E t := by
    dsimp [E]
    exact Finset.single_le_sum (f:=fun h : Fin m => |(S t h:ℝ)-(K₀:ℝ)*v h*X t|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ g)
  have ha : |((K₀:ℝ)*v g-(k g:ℝ))*X t|≤epsilon m*X t := by
    rw [abs_mul,abs_of_nonneg ht,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (happrox g) ht
  have hid : (S t g:ℝ)-(k g:ℝ)*X t=
      ((S t g:ℝ)-(K₀:ℝ)*v g*X t)+((K₀:ℝ)*v g-(k g:ℝ))*X t := by ring
  rw [hid]
  exact (abs_add_le _ _).trans (by linarith)

/-- Before allocating parity bits, approximation already guarantees enough
vertices to pay for every bit. -/
theorem total_large_of_approximation {m q : ℕ} (name : Fin q → Fin m)
    (S : Fin m → ℕ) (X : ℝ) (hq : 0<q) (hmq : m≤q) (hX : 24≤X)
    (herr : ∀ g,|(S g:ℝ)-(∑ i,if name i=g then (1:ℝ) else 0)*X|≤X/6) :
    q≤∑ g,S g := by
  classical
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  let k : Fin m → ℝ := fun g => ∑ i,if name i=g then (1:ℝ) else 0
  have hk : ∀ g,0≤k g := by intro g; dsimp [k]; positivity
  have hksum : ∑ g,k g=(q:ℝ) := by dsimp [k]; rw [Finset.sum_comm]; simp
  have hl := weighted_mean_lower (fun g => (S g:ℝ)) k X (X/6) (q:ℝ) hqr hk hksum herr
  simp only [Fintype.card_fin] at hl
  have hmr : (m:ℝ)≤q := by exact_mod_cast hmq
  have he : (m:ℝ)*(X/6)/(q:ℝ)≤X/6 := by
    apply (div_le_iff₀ hqr).mpr
    nlinarith
  have hs : 1≤(∑ g,(S g:ℝ))/(q:ℝ) := by linarith
  have ht : (q:ℝ)≤∑ g,(S g:ℝ) := by simpa using (le_div_iff₀ hqr).mp hs
  exact_mod_cast ht

/-- The actual rounded baseline and actual integer group deficits eventually
satisfy the compound-piece reserve. No independent demand or width assumption
is imposed: both are derived from the actual totals. -/
theorem eventually_actual_baseline_sufficient {m q : ℕ}
    (name : Fin q → Fin m) (S : ℕ → Fin m → ℕ) (X C E : ℕ → ℝ)
    (hq : 0<q) (hmq : m≤q) (hX : Tendsto X atTop atTop)
    (hC : C =o[atTop] X) (hE : E =o[atTop] X)
    (herr : ∀ᶠ t in atTop,∀ g,
      |(S t g:ℝ)-(∑ i,if name i=g then (1:ℝ) else 0)*X t|≤epsilon m*X t+E t) :
    ∀ᶠ t in atTop, q≤∑ g,S t g ∧
      ∀ p : Fin q → ℕ, (∀ i,p i≤1) →
        (∀ g,(∑ i,if name i=g then p i else 0)%2=S t g%2) →
        100*((q:ℝ)+1)^2*(C t+1)+200*((m:ℝ)+1)^2*
          (∑ g,|(deficit name (budget p (S t)) p (S t) g:ℝ)|)≤(budget p (S t)/q:ℕ) := by
  have hn := eventually_sufficient_of_bounds m q X C E
    (fun t => X t/3) (fun t => (m:ℝ)*(epsilon m*X t+E t)+3*(q:ℝ))
    hX hC hE (Eventually.of_forall (fun _ => le_rfl))
    (Eventually.of_forall (fun _ => le_rfl))
  have heb := hE.bound (epsilon_pos m)
  filter_upwards [hX.eventually (eventually_ge_atTop 24),heb,herr,hn]
    with t hxt het hert hnt
  have hx0 : 0≤X t := by linarith
  simp only [Real.norm_eq_abs,abs_of_nonneg hx0] at het
  have he : E t≤epsilon m*X t := (le_abs_self (E t)).trans het
  have he6 : epsilon m*X t+E t≤X t/6 := by
    have hh := mul_le_mul_of_nonneg_right (twice_epsilon_le_sixth m) hx0
    nlinarith
  have herr6 : ∀ g,|(S t g:ℝ)-(∑ i,if name i=g then (1:ℝ) else 0)*X t|≤X t/6 :=
    fun g => (hert g).trans he6
  have hlarge := total_large_of_approximation name (S t) (X t) hq hmq hxt herr6
  refine ⟨hlarge,?_⟩
  intro p hp hpar
  have ht := total_exact name p (S t) hq hp hlarge hpar
  have htr : (∑ g,(S t g:ℝ))=∑ i,(PieceBaseline.size (budget p (S t)) p i:ℝ) := by
    exact_mod_cast ht.symm
  have hw := baseline_width_of_approximation name (budget p (S t)) p
    (fun g => (S t g:ℝ)) (X t) 6 hq hmq hp hxt (by norm_num) htr herr6
  have hd := (allocation_bounds name p (S t) (X t) (epsilon m*X t+E t)
    hq hp hlarge hpar hert).2.2
  have hh := mul_le_mul_of_nonneg_left hd (show 0≤200*((m:ℝ)+1)^2 by positivity)
  linarith

/-- Compound-compatible parity allocation with its eventual exact reserve,
allowing the marked seed orders to vary along the subsequence. -/
theorem eventually_exists_marked_allocation {m q : ℕ}
    (name : Fin q → Fin m) (marked : Fin q → Prop)
    (seedOrder : ℕ → Fin q → ℕ) (S : ℕ → Fin m → ℕ) (X C E : ℕ → ℝ)
    (hq : 0<q) (hmq : m≤q)
    (free : ∀ g, ∃ i,name i=g ∧ ¬marked i)
    (hX : Tendsto X atTop atTop) (hC : C =o[atTop] X) (hE : E =o[atTop] X)
    (herr : ∀ᶠ t in atTop,∀ g,
      |(S t g:ℝ)-(∑ i,if name i=g then (1:ℝ) else 0)*X t|≤epsilon m*X t+E t) :
    ∀ᶠ t in atTop, ∃ p : Fin q → ℕ, (∀ i,p i≤1) ∧
      (∀ i,marked i → p i=seedOrder t i%2) ∧
      (∀ g,(∑ i,if name i=g then p i else 0)%2=S t g%2) ∧
      (∑ i,PieceBaseline.size (budget p (S t)) p i)=∑ g,S t g ∧
      (∀ g,2*deficit name (budget p (S t)) p (S t) g=(S t g:ℤ)-
        (∑ i,if name i=g then (PieceBaseline.size (budget p (S t)) p i:ℤ) else 0)) ∧
      (∑ g,deficit name (budget p (S t)) p (S t) g)=0 ∧
      100*((q:ℝ)+1)^2*(C t+1)+200*((m:ℝ)+1)^2*
        (∑ g,|(deficit name (budget p (S t)) p (S t) g:ℝ)|)≤(budget p (S t)/q:ℕ) := by
  filter_upwards [eventually_actual_baseline_sufficient name S X C E hq hmq hX hC hE herr]
    with t ht
  obtain ⟨p,hp,hmarked,hpar,htotal,hdef,hzero⟩ :=
    exists_exact_marked_allocation name marked (seedOrder t) (S t) hq ht.1 free
  exact ⟨p,hp,hmarked,hpar,htotal,hdef,hzero,ht.2 p hp hpar⟩

end ExactPath.MultiscaleAllocation
