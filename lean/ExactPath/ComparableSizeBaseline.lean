import ExactPath.ComparableMean
import ExactPath.PieceBaseline
import ExactPath.ComparableThreshold

namespace ExactPath
open scoped BigOperators

/-- The actual rounded allocation differs from its exact mean by at most three. -/
theorem baseline_size_mean_bounds {q : ℕ} (H : ℕ) (p : Fin q → ℕ)
    (hq : 0<q) (hp : ∀ i,p i≤1) :
    let A : ℝ := (∑ i, (PieceBaseline.size H p i : ℝ))/(q:ℝ)
    (2*(H/q:ℕ):ℝ) ≤ A ∧ A ≤ 2*(H/q:ℕ)+3 ∧
    (∀ i, |(PieceBaseline.size H p i:ℝ)-A|≤3) := by
  classical
  dsimp only
  let W : ℝ := (H/q:ℕ)
  have hb (i : Fin q) : 2*W ≤ (PieceBaseline.size H p i:ℝ) ∧
      (PieceBaseline.size H p i:ℝ)≤2*W+3 := by
    have he : PieceBaseline.extra H i≤1 := by unfold PieceBaseline.extra; split <;> omega
    have hh := hp i
    have hn : 2*(H/q)≤PieceBaseline.size H p i ∧
        PieceBaseline.size H p i≤2*(H/q)+3 := by
      simp only [PieceBaseline.size,PieceBaseline.upper,PieceBaseline.lower]
      omega
    dsimp [W]
    constructor
    · exact_mod_cast hn.1
    · exact_mod_cast hn.2
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hlo : 2*W≤(∑ i,(PieceBaseline.size H p i:ℝ))/(q:ℝ) := by
    apply (le_div_iff₀ hqr).mpr
    calc
      _ = ∑ _i : Fin q,2*W := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun i _ => (hb i).1)
  have hhi : (∑ i,(PieceBaseline.size H p i:ℝ))/(q:ℝ)≤2*W+3 := by
    apply (div_le_iff₀ hqr).mpr
    calc
      _ ≤ ∑ _i : Fin q,(2*W+3) := Finset.sum_le_sum (fun i _ => (hb i).2)
      _ = _ := by simp; ring
  refine ⟨hlo,hhi,?_⟩
  intro i
  apply abs_le.mpr
  have := hb i
  constructor <;> linarith

/-- Grouping pieces cannot increase the aggregate absolute deviation. -/
theorem grouped_deviation_bound {m q : ℕ} (name : Fin q → Fin m)
    (b : Fin q → ℝ) (S : Fin m → ℝ) (A C : ℝ)
    (hb : ∀ i,|b i-A|≤C) :
    (∑ g, |S g-(∑ i,if name i=g then b i else 0)|) ≤
      (∑ g, |S g-(∑ i,if name i=g then (1:ℝ) else 0)*A|)+(q:ℝ)*C := by
  classical
  have hlocal (g : Fin m) :
      |S g-(∑ i,if name i=g then b i else 0)| ≤
      |S g-(∑ i,if name i=g then (1:ℝ) else 0)*A|+
        ∑ i,if name i=g then |b i-A| else 0 := by
    have he : S g-(∑ i,if name i=g then b i else 0) =
        (S g-(∑ i,if name i=g then (1:ℝ) else 0)*A) -
        ∑ i,if name i=g then b i-A else 0 := by
      rw [Finset.sum_mul]
      simp only [ite_mul,one_mul,zero_mul]
      have hh : (∑ i,if name i=g then b i-A else 0) =
          (∑ i, ((if name i=g then b i else 0)-(if name i=g then A else 0))) := by
        apply Finset.sum_congr rfl; intro i hi; split <;> simp_all
      rw [hh,Finset.sum_sub_distrib]
      ring
    rw [he]
    calc
      _ ≤ |S g-(∑ i,if name i=g then (1:ℝ) else 0)*A|+
          |∑ i,if name i=g then b i-A else 0| := abs_sub _ _
      _ ≤ _ := by
        gcongr
        simpa only [abs_ite,abs_zero] using
          (Finset.abs_sum_le_sum_abs (fun i : Fin q => if name i=g then b i-A else 0) Finset.univ)
  calc
    _ ≤ ∑ g, (|S g-(∑ i,if name i=g then (1:ℝ) else 0)*A|+
        ∑ i,if name i=g then |b i-A| else 0) := Finset.sum_le_sum (fun g _ => hlocal g)
    _ = (∑ g, |S g-(∑ i,if name i=g then (1:ℝ) else 0)*A|)+∑ i,|b i-A| := by
      rw [Finset.sum_add_distrib,Finset.sum_comm]
      simp
    _ ≤ _ := by
      gcongr
      calc
        _ ≤ ∑ _i : Fin q,C := Finset.sum_le_sum (fun i _ => hb i)
        _ = _ := by simp

/-- The demands here are computed from the actual baseline allocation, not supplied
as independent error bounds. Counts are the fibers of the chosen group map. -/
theorem baseline_actual_demands {m q : ℕ} (name : Fin q → Fin m)
    (H : ℕ) (p : Fin q → ℕ) (S : Fin m → ℝ) (X ε : ℝ)
    (hq : 0<q) (hp : ∀ i,p i≤1)
    (htotal : (∑ g,S g)=∑ i,(PieceBaseline.size H p i:ℝ))
    (herr : ∀ g, |S g-(∑ i,if name i=g then (1:ℝ) else 0)*X|≤ε) :
    let A := (∑ g,S g)/(q:ℝ)
    let D := (∑ g,|S g-(∑ i,if name i=g then (PieceBaseline.size H p i:ℝ) else 0)|)/2
    A/2-2 ≤ (H/q:ℕ) ∧ D≤(m:ℝ)*ε+3*(q:ℝ) := by
  classical
  dsimp only
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  let k : Fin m → ℝ := fun g => ∑ i,if name i=g then (1:ℝ) else 0
  have hk : ∀ g,0≤k g := by intro g; dsimp [k]; positivity
  have hksum : ∑ g,k g=(q:ℝ) := by
    dsimp [k]
    rw [Finset.sum_comm]
    simp
  have he := (weighted_mean_error S k X ε (q:ℝ) hqr hk hksum herr).2
  simp only [Fintype.card_fin] at he
  have hb := baseline_size_mean_bounds H p hq hp
  dsimp only at hb
  rw [← htotal] at hb
  have hg := grouped_deviation_bound name
    (fun i => (PieceBaseline.size H p i:ℝ)) S ((∑ g,S g)/(q:ℝ)) 3 hb.2.2
  dsimp [k] at he
  constructor
  · linarith [hb.2.1]
  · nlinarith [Nat.cast_nonneg (α:=ℝ) q]

/-- A large comparison scale converts the actual rounded width into `X/3`. -/
theorem baseline_width_of_approximation {m q : ℕ} (name : Fin q → Fin m)
    (H : ℕ) (p : Fin q → ℕ) (S : Fin m → ℝ) (X T : ℝ)
    (hq : 0<q) (hmq : m≤q) (hp : ∀ i,p i≤1)
    (hX : 24≤X) (hT : 6≤T)
    (htotal : (∑ g,S g)=∑ i,(PieceBaseline.size H p i:ℝ))
    (herr : ∀ g, |S g-(∑ i,if name i=g then (1:ℝ) else 0)*X|≤X/T) :
    X/3≤(H/q:ℕ) := by
  classical
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hmr : (m:ℝ)≤q := by exact_mod_cast hmq
  let k : Fin m → ℝ := fun g => ∑ i,if name i=g then (1:ℝ) else 0
  have hk : ∀ g,0≤k g := by intro g; dsimp [k]; positivity
  have hksum : ∑ g,k g=(q:ℝ) := by dsimp [k]; rw [Finset.sum_comm]; simp
  have hl := weighted_mean_lower S k X (X/T) (q:ℝ) hqr hk hksum herr
  simp only [Fintype.card_fin] at hl
  have hw := (baseline_actual_demands name H p S X (X/T) hq hp htotal herr).1
  have hε : X/T≤X/6 := (div_le_div_iff_of_pos_left (by linarith) (by linarith) (by norm_num)).mpr hT
  have hme : (m:ℝ)*(X/T)/(q:ℝ)≤X/6 := by
    apply (div_le_iff₀ hqr).mpr
    calc
      _ ≤ (m:ℝ)*(X/6) := mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg m)
      _ ≤ (q:ℝ)*(X/6) := mul_le_mul_of_nonneg_right hmr (by positivity)
      _ = _ := by ring
  linarith

/-- The sufficient margin inequality follows for the concrete rounded baseline
and its actual group demands from the explicit scale threshold. -/
theorem comparable_baseline_sufficient {m q : ℕ} (name : Fin q → Fin m)
    (H : ℕ) (p : Fin q → ℕ) (S : Fin m → ℝ) (X Q : ℝ)
    (hm : 2≤m) (hmq : m≤q) (hqQ : (q:ℝ)≤Q)
    (hX : 1000000*((m:ℝ)+1)^2*Q^2<X) (hp : ∀ i,p i≤1)
    (htotal : (∑ g,S g)=∑ i,(PieceBaseline.size H p i:ℝ))
    (herr : ∀ g, |S g-(∑ i,if name i=g then (1:ℝ) else 0)*X|≤
      X/(2000*((m:ℝ)+1)^3)) :
    100*((q:ℝ)+1)^2+200*((m:ℝ)+1)^2*
      ((∑ g,|S g-(∑ i,if name i=g then (PieceBaseline.size H p i:ℝ) else 0)|)/2)
      ≤(H/q:ℕ) := by
  have hmr : (2:ℝ)≤m := by exact_mod_cast hm
  have hmqr : (m:ℝ)≤q := by exact_mod_cast hmq
  have hQ : 2≤Q := hmr.trans (hmqr.trans hqQ)
  have hsq : 1≤((m:ℝ)+1)^2 := by nlinarith
  have hqsq : 1≤Q^2 := by nlinarith
  have hprod : 1≤((m:ℝ)+1)^2*Q^2 := by nlinarith
  have hX24 : 24≤X := by nlinarith
  have hcub : 1≤((m:ℝ)+1)^3 := by nlinarith [sq_nonneg ((m:ℝ)+1)]
  have hT : 6≤2000*((m:ℝ)+1)^3 := by linarith
  have hq : 0<q := by omega
  have hw := baseline_width_of_approximation name H p S X
    (2000*((m:ℝ)+1)^3) hq hmq hp hX24 hT htotal herr
  have hd := (baseline_actual_demands name H p S X
    (X/(2000*((m:ℝ)+1)^3)) hq hp htotal herr).2
  apply comparable_sufficient_inequality (m:ℝ) (q:ℝ) Q X _ _ hmr hmqr hqQ hX hw
  simpa only [mul_div_assoc] using hd

/-- Group parity selection makes these explicit integer demands exact: no
rounding of a half-demand is left as an assumption. -/
theorem baseline_integer_group_demands {m q : ℕ} (name : Fin q → Fin m)
    (H : ℕ) (p : Fin q → ℕ) (S : Fin m → ℕ)
    (hpar : ∀ g,(∑ i,if name i=g then p i else 0)=S g%2) :
    let d : Fin m → ℤ := fun g => (S g/2:ℕ) -
      (∑ i,if name i=g then (PieceBaseline.lower H i:ℤ) else 0)
    (∀ g,2*d g=(S g:ℤ)-(∑ i,if name i=g then (PieceBaseline.size H p i:ℤ) else 0)) ∧
    (∑ g, |(d g:ℝ)|) =
      (∑ g, |(S g:ℝ)-(∑ i,if name i=g then (PieceBaseline.size H p i:ℝ) else 0)|)/2 := by
  classical
  dsimp only
  have hs (g : Fin m) :
      (∑ i,if name i=g then (PieceBaseline.size H p i:ℤ) else 0) =
      2*(∑ i,if name i=g then (PieceBaseline.lower H i:ℤ) else 0)+(S g%2:ℕ) := by
    have he (i : Fin q) :
        (if name i=g then (PieceBaseline.size H p i:ℤ) else 0) =
        2*(if name i=g then (PieceBaseline.lower H i:ℤ) else 0)+
          (if name i=g then (p i:ℤ) else 0) := by
      split <;> simp [PieceBaseline.size,PieceBaseline.upper] <;> ring
    simp_rw [he]
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    have hp' : (∑ i,if name i=g then (p i:ℤ) else 0)=(S g%2:ℕ) := by
      exact_mod_cast hpar g
    rw [hp']
  have hd (g : Fin m) :
      2*((S g/2:ℕ)-(∑ i,if name i=g then (PieceBaseline.lower H i:ℤ) else 0))=
      (S g:ℤ)-(∑ i,if name i=g then (PieceBaseline.size H p i:ℤ) else 0) := by
    rw [hs]
    have ht : (S g:ℤ)=2*(S g/2:ℕ)+(S g%2:ℕ) := by omega
    omega
  refine ⟨hd,?_⟩
  have hr (g : Fin m) :
      2*|(((S g/2:ℕ)-(∑ i,if name i=g then (PieceBaseline.lower H i:ℤ) else 0):ℤ):ℝ)| =
      |(S g:ℝ)-(∑ i,if name i=g then (PieceBaseline.size H p i:ℝ) else 0)| := by
    have hh : 2*((((S g/2:ℕ)-(∑ i,if name i=g then (PieceBaseline.lower H i:ℤ) else 0)):ℤ):ℝ) =
        (S g:ℝ)-(∑ i,if name i=g then (PieceBaseline.size H p i:ℝ) else 0) := by
      exact_mod_cast hd g
    rw [← hh,abs_mul]
    norm_num
  have hsum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun g _ => hr g)
  rw [← Finset.mul_sum] at hsum
  linarith

/-- Exact global allocation makes the actual integer group demands sum to zero. -/
theorem baseline_integer_demands_zero {m q : ℕ} (name : Fin q → Fin m)
    (H : ℕ) (p : Fin q → ℕ) (S : Fin m → ℕ)
    (hpar : ∀ g,(∑ i,if name i=g then p i else 0)=S g%2)
    (htotal : (∑ g,S g)=∑ i,PieceBaseline.size H p i) :
    (∑ g, (((S g/2:ℕ):ℤ)-
      (∑ i,if name i=g then (PieceBaseline.lower H i:ℤ) else 0)))=0 := by
  classical
  have hd := (baseline_integer_group_demands name H p S hpar).1
  have hgroup : (∑ g,∑ i,if name i=g then (PieceBaseline.size H p i:ℤ) else 0)=
      ∑ i,(PieceBaseline.size H p i:ℤ) := by rw [Finset.sum_comm]; simp
  have ht : (∑ g,(S g:ℤ))=∑ i,(PieceBaseline.size H p i:ℤ) := by exact_mod_cast htotal
  have hz : 2*(∑ g, (((S g/2:ℕ):ℤ)-
      (∑ i,if name i=g then (PieceBaseline.lower H i:ℤ) else 0)))=0 := by
    calc
      _ = ∑ g, 2*(((S g/2:ℕ):ℤ)-
        (∑ i,if name i=g then (PieceBaseline.lower H i:ℤ) else 0)) := Finset.mul_sum _ _ _
      _ = ∑ g, ((S g:ℤ)-(∑ i,if name i=g then (PieceBaseline.size H p i:ℤ) else 0)) :=
        Finset.sum_congr rfl (fun g _ => hd g)
      _ = 0 := by rw [Finset.sum_sub_distrib,hgroup,ht,sub_self]
  omega

/-- Selecting each group's parity bit fixes the paired budget and automatically
makes the baseline global total exact. -/
theorem baseline_total_from_group_parity {m q : ℕ} (name : Fin q → Fin m)
    (p : Fin q → ℕ) (S : Fin m → ℕ) (hq : 0<q)
    (hpar : ∀ g,(∑ i,if name i=g then p i else 0)=S g%2) :
    (∑ g,S g)=∑ i,PieceBaseline.size (∑ g,S g/2) p i := by
  classical
  have hf : (∑ i,p i)=∑ g,S g%2 := by
    have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun g _ => hpar g)
    rw [Finset.sum_comm] at hh
    simpa using hh
  rw [PieceBaseline.total_exact _ p hq,hf,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g hg
  omega

/-- A completely allocated baseline, with integer zero-sum demands, satisfies
the sufficient numerical inequality. Only parity placement and the approximation
are inputs; the width and demand estimates are conclusions of the construction. -/
theorem comparable_actual_integer_baseline_sufficient {m q : ℕ}
    (name : Fin q → Fin m) (p : Fin q → ℕ) (S : Fin m → ℕ) (X Q : ℝ)
    (hm : 2≤m) (hmq : m≤q) (hqQ : (q:ℝ)≤Q)
    (hX : 1000000*((m:ℝ)+1)^2*Q^2<X) (hp : ∀ i,p i≤1)
    (hpar : ∀ g,(∑ i,if name i=g then p i else 0)=S g%2)
    (herr : ∀ g, |(S g:ℝ)-(∑ i,if name i=g then (1:ℝ) else 0)*X|≤
      X/(2000*((m:ℝ)+1)^3)) :
    let H := ∑ g,S g/2
    let d : Fin m → ℤ := fun g => (S g/2:ℕ) -
      (∑ i,if name i=g then (PieceBaseline.lower H i:ℤ) else 0)
    (∑ g,d g)=0 ∧
    100*((q:ℝ)+1)^2+200*((m:ℝ)+1)^2*(∑ g,|(d g:ℝ)|)≤(H/q:ℕ) := by
  classical
  dsimp only
  have hq : 0<q := by omega
  have ht := baseline_total_from_group_parity name p S hq hpar
  refine ⟨baseline_integer_demands_zero name _ p S hpar ht,?_⟩
  rw [(baseline_integer_group_demands name _ p S hpar).2]
  apply comparable_baseline_sufficient name _ p (fun g => (S g:ℝ)) X Q hm hmq hqQ hX hp
  · exact_mod_cast ht
  · exact herr

/-- The paired budget above is precisely the floor formula in the finite reduction. -/
theorem baseline_paired_budget_formula {m q : ℕ} (name : Fin q → Fin m)
    (p : Fin q → ℕ) (S : Fin m → ℕ) (hq : 0<q)
    (hpar : ∀ g,(∑ i,if name i=g then p i else 0)=S g%2) :
    (∑ g,S g/2)=((∑ g,S g)-(∑ i,p i))/2 := by
  have ht := baseline_total_from_group_parity name p S hq hpar
  rw [PieceBaseline.total_exact _ p hq] at ht
  omega

end ExactPath
