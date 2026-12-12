import ExactPath.ClosePendantOrder

namespace ExactPath.ClosePendant
open Discrepancy NestedPacket
open scoped BigOperators

/-- Prefix order of only the inserted arms. -/
def natPrefix {h : ℕ} (f : Fin h → ℕ) (j : ℕ) : ℕ := ((List.ofFn f).take j).sum

@[simp] theorem prefix_zero {h : ℕ} (f : Fin h → ℕ) : natPrefix f 0=0 := by simp [natPrefix]
@[simp] theorem prefix_total {h : ℕ} (f : Fin h → ℕ) : natPrefix f h=∑ i,f i := by
  rw [natPrefix,List.take_of_length_le (by simp),List.sum_ofFn]

theorem prefix_cast {h : ℕ} (f : Fin h → ℕ) (j : ℕ) :
    (natPrefix f j : ℝ)=prefixSum (fun i => (f i : ℝ)) (List.ofFn id) j := by
  simp only [natPrefix,prefixSum,← List.map_take,List.map_ofFn,Function.comp_def,id_eq]
  norm_cast
  simp [List.map_take,List.map_ofFn,Function.comp_def]

theorem prefix_add {h : ℕ} (f g : Fin h → ℕ) (j : ℕ) :
    natPrefix (fun i => f i+g i) j=natPrefix f j+natPrefix g j := by
  apply Nat.cast_injective (R := ℝ)
  simp only [Nat.cast_add,prefix_cast,Discrepancy.prefixSum_add]

theorem prefix_le_total {h : ℕ} (f : Fin h → ℕ) (j : ℕ) : natPrefix f j≤∑ i,f i := by
  have hh := List.sum_take_add_sum_drop (List.ofFn f) j
  rw [List.sum_ofFn] at hh
  dsimp [natPrefix]
  omega

/-- Path endpoint bands: the larger class is the prescribed endpoint's class. -/
def leftWidth (k : ℕ) (depth : ℕ) (side : Bool) : ℕ :=
  if tipLow depth side then (k+1)/2 else k/2

def rightWidth (k : ℕ) (depth : ℕ) (side : Bool) : ℕ :=
  if tipLow depth side then k/2 else (k+1)/2

@[simp] theorem widths_add (k depth : ℕ) (side : Bool) :
    leftWidth k depth side+rightWidth k depth side=k := by
  unfold leftWidth rightWidth
  split_ifs <;> omega

theorem path_error_bound (k : ℕ) (side : Bool) :
    |markedError ((k+1)/2) (k/2) side|≤(1:ℝ)/2 := by
  have hk : (k+1)/2=k/2 ∨ (k+1)/2=k/2+1 := by omega
  unfold markedError
  rcases hk with hk | hk <;> rw [hk] <;> cases side <;> simp <;> norm_num

/-- The original core is entirely absent from these bounds. -/
theorem exists_width_order {h : ℕ} (k : Fin h → ℕ) (side : Fin h → Bool)
    (L Δ : ℕ) (hk : ∀ i,L≤k i ∧ k i≤L+Δ) :
    ∃ μ : ℝ, ∃ e : Equiv.Perm (Fin h),
      let n := fun i => k (e i)
      let a := fun i => leftWidth (n i) (i.val+1) (side (e i))
      let b := fun i => rightWidth (n i) (i.val+1) (side (e i))
      (∀ j,j≤h → |(natPrefix n j : ℝ)-j*μ|≤2*Δ) ∧
      |(natPrefix n h : ℝ)-h*μ|≤Δ ∧
      (∀ j,j≤h → |(natPrefix a j : ℝ)-j*μ/2|≤Δ+3/2) ∧
      (∀ j,j≤h → |(natPrefix b j : ℝ)-j*μ/2|≤Δ+3/2) := by
  let w := fun i => (k i : ℝ)/2
  let g := fun i => markedError ((k i+1)/2) (k i/2) (side i)
  obtain ⟨μ,e,hp,ht,he⟩ := exists_indexed_pendant_order w g
    ((L:ℝ)/2) (((L:ℝ)+Δ)/2) 1 (by have := Nat.cast_nonneg (α := ℝ) Δ; linarith) (by norm_num)
    (by intro i; dsimp [w]; exact div_le_div_of_nonneg_right (by exact_mod_cast (hk i).1) (by norm_num))
    (by intro i; dsimp [w]; apply div_le_div_of_nonneg_right _ (by norm_num); exact_mod_cast (hk i).2)
    (fun i => path_error_bound _ _)
  refine ⟨2*μ,e,?_⟩
  dsimp only
  let n := fun i => k (e i)
  let a := fun i => leftWidth (n i) (i.val+1) (side (e i))
  let b := fun i => rightWidth (n i) (i.val+1) (side (e i))
  let ε := fun i : Fin h => if i.val%2=0 then -g (e i) else g (e i)
  have hw (j : ℕ) : prefixSum (fun i => w (e i)) (List.ofFn id) j=(natPrefix n j : ℝ)/2 := by
    rw [prefix_cast]
    dsimp [prefixSum,w,n]
    induction (List.ofFn id).take j with
    | nil => simp
    | cons x xs ih => simp [ih,add_div]
  have ha (i : Fin h) : (a i : ℝ)=w (e i)+ε i := by
    have hh := tipLow_width_error (i.val+1) ((n i+1)/2) (n i/2) (side (e i))
    have ht : (((n i+1)/2 : ℕ) : ℝ)+(n i/2 : ℕ)=(n i : ℝ) := by
      exact_mod_cast (show (n i+1)/2+n i/2=n i by omega)
    have hm : ((i.val+1)%2=0) ↔ ¬ i.val%2=0 := by omega
    simpa only [leftWidth,a,w,ε,g,n,ht,hm,ite_not] using hh
  have hb (i : Fin h) : (b i : ℝ)=w (e i)-ε i := by
    have hh := widths_add (n i) (i.val+1) (side (e i))
    have hc : (a i : ℝ)+(b i : ℝ)=(n i : ℝ) := by exact_mod_cast hh
    rw [ha] at hc
    dsimp [w,n] at hc ⊢
    linarith
  have hcenter (j : ℕ) (hj : j≤h) : |(natPrefix n j : ℝ)/2-j*μ|≤(Δ:ℝ) := by
    have hh := hp j hj
    rw [prefixSum_centered _ _ _ j (by simpa using hj),hw] at hh
    linarith
  have htotal : |(natPrefix n h : ℝ)/2-h*μ|≤(Δ:ℝ)/2 := by
    have hh := ht
    rw [← prefixSum_length] at hh
    rw [prefixSum_centered _ _ _ _ le_rfl,List.length_ofFn,hw] at hh
    linarith
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    have hh := abs_le.mp (hcenter j hj)
    rw [abs_le]
    constructor <;> linarith
  · have hh := abs_le.mp htotal
    rw [abs_le]
    constructor <;> linarith
  · intro j hj
    have hh := abs_le.mp (hcenter j hj)
    have hh' := abs_le.mp (he j)
    change |(natPrefix a j : ℝ)-j*(2*μ)/2|≤_
    rw [prefix_cast,show (fun i => (a i : ℝ))=(fun i => w (e i)+ε i) from funext ha,
      Discrepancy.prefixSum_add,hw,abs_le]
    constructor <;> linarith
  · intro j hj
    have hh := abs_le.mp (hcenter j hj)
    have hh' := abs_le.mp (he j)
    change |(natPrefix b j : ℝ)-j*(2*μ)/2|≤_
    rw [prefix_cast,show (fun i => (b i : ℝ))=(fun i => w (e i)-ε i) from funext hb,
      Discrepancy.prefixSum_sub,hw,abs_le]
    constructor <;> linarith

/-- Alternate the largest and smallest remaining palette vacancies. -/
def vacancyIndex {h : ℕ} (i : Fin h) : Fin h :=
  ⟨if i.val%2=0 then i.val/2 else h-1-i.val/2,by
    have := i.isLt
    split_ifs <;> omega⟩

theorem vacancyIndex_injective {h : ℕ} : Function.Injective (@vacancyIndex h) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hh := congrArg Fin.val hij
  simp only [vacancyIndex] at hh
  apply Fin.ext
  split_ifs at hh <;> omega

noncomputable def vacancyPerm (h : ℕ) : Equiv.Perm (Fin h) :=
  Equiv.ofBijective vacancyIndex ((Finite.injective_iff_bijective).mp vacancyIndex_injective)

@[simp] theorem vacancyPerm_apply {h : ℕ} (i : Fin h) : vacancyPerm h i=vacancyIndex i := rfl

/-- The source's generous integer budget. -/
def budget (Δ : ℕ) : ℕ := 11*Δ+3

/-- The two bridge targets differ from their ideal vacancies by a fixed
amount, with no core-size or arm-count term. -/
theorem prefix_vacancy_bounds {h : ℕ} (n a b : Fin h → ℕ) (μ : ℝ) (Δ : ℕ)
    (hn : ∀ i,a i+b i=n i)
    (hp : ∀ j,j≤h → |(natPrefix n j : ℝ)-j*μ|≤2*Δ)
    (ht : |(natPrefix n h : ℝ)-h*μ|≤Δ)
    (ha : ∀ j,j≤h → |(natPrefix a j : ℝ)-j*μ/2|≤Δ+3/2)
    (hb : ∀ j,j≤h → |(natPrefix b j : ℝ)-j*μ/2|≤Δ+3/2)
    (i : Fin h) :
    let S := natPrefix n (vacancyIndex i).val
    let K := natPrefix n h
    let d := K-S
    (if i.val%2=0 then
      (K-natPrefix a i.val≤d+budget Δ ∧ d≤K-natPrefix a i.val+budget Δ) ∧
      (K-natPrefix b i.val≤d+budget Δ ∧ d≤K-natPrefix b i.val+budget Δ)
    else
      (natPrefix a (i.val+1)≤d+budget Δ ∧ d≤natPrefix a (i.val+1)+budget Δ) ∧
      (natPrefix b (i.val+1)≤d+budget Δ ∧ d≤natPrefix b (i.val+1)+budget Δ)) := by
  intro S K d
  have hi := i.isLt
  have hK : S≤K := by simpa only [S,K,prefix_total] using prefix_le_total n (vacancyIndex i).val
  have hsum : natPrefix a i.val+natPrefix b i.val=natPrefix n i.val := by
    rw [← ClosePendant.prefix_add,show (fun i => a i+b i)=n from funext hn]
  have hpre : natPrefix n i.val≤K := by simpa only [K,prefix_total] using prefix_le_total n i.val
  have hdcast : (d : ℝ)=(K : ℝ)-(S : ℝ) := Nat.cast_sub hK
  have hB : (budget Δ : ℝ)=11*(Δ:ℝ)+3 := by simp [budget]
  by_cases he : i.val%2=0
  · rw [if_pos he]
    have hS : (vacancyIndex i).val=i.val/2 := by simp [vacancyIndex,he]
    have hidx : i.val=2*(i.val/2) := by omega
    have hidxR : (i.val : ℝ)=2*(i.val/2 : ℕ) := by exact_mod_cast hidx
    have hs := abs_le.mp (hp (i.val/2) (by omega))
    have hpa := abs_le.mp (ha i.val (by omega))
    have hpb := abs_le.mp (hb i.val (by omega))
    have hScast : (S : ℝ)=(natPrefix n (i.val/2) : ℝ) := by simp [S,hS]
    have hca : ((K-natPrefix a i.val : ℕ) : ℝ)=(K : ℝ)-(natPrefix a i.val : ℝ) := Nat.cast_sub (by omega)
    have hcb : ((K-natPrefix b i.val : ℕ) : ℝ)=(K : ℝ)-(natPrefix b i.val : ℝ) := Nat.cast_sub (by omega)
    have H : ((K-natPrefix a i.val : ℕ) : ℝ)≤d+budget Δ ∧
        (d : ℝ)≤(K-natPrefix a i.val : ℕ)+budget Δ ∧
        ((K-natPrefix b i.val : ℕ) : ℝ)≤d+budget Δ ∧
        (d : ℝ)≤(K-natPrefix b i.val : ℕ)+budget Δ := by
      rw [hca,hcb,hdcast,hB,hScast,hidxR] at *
      constructor
      · linarith
      constructor
      · linarith
      constructor <;> linarith
    exact ⟨⟨by exact_mod_cast H.1,by exact_mod_cast H.2.1⟩,
      ⟨by exact_mod_cast H.2.2.1,by exact_mod_cast H.2.2.2⟩⟩
  · rw [if_neg he]
    have hS : (vacancyIndex i).val=h-1-i.val/2 := by simp [vacancyIndex,he]
    have hidx : i.val+1=2*(h-(h-1-i.val/2)) := by omega
    have hsub : h-1-i.val/2≤h := by omega
    have hidxR : ((i.val+1 : ℕ) : ℝ)=2*((h : ℝ)-(h-1-i.val/2 : ℕ)) := by
      rw [← Nat.cast_sub hsub]
      exact_mod_cast hidx
    have hs := abs_le.mp (hp (h-1-i.val/2) hsub)
    have hpa := abs_le.mp (ha (i.val+1) (by omega))
    have hpb := abs_le.mp (hb (i.val+1) (by omega))
    have htotal := abs_le.mp ht
    have hScast : (S : ℝ)=(natPrefix n (h-1-i.val/2) : ℝ) := by simp [S,hS]
    have H : (natPrefix a (i.val+1) : ℝ)≤d+budget Δ ∧
        (d : ℝ)≤natPrefix a (i.val+1)+budget Δ ∧
        (natPrefix b (i.val+1) : ℝ)≤d+budget Δ ∧
        (d : ℝ)≤natPrefix b (i.val+1)+budget Δ := by
      rw [hdcast,hB,hScast]
      rw [hidxR] at hpa hpb
      dsimp [K]
      constructor
      · nlinarith
      constructor
      · nlinarith
      constructor <;> nlinarith
    exact ⟨⟨by exact_mod_cast H.1,by exact_mod_cast H.2.1⟩,
      ⟨by exact_mod_cast H.2.2.1,by exact_mod_cast H.2.2.2⟩⟩
end ExactPath.ClosePendant
