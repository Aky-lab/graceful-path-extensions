import ExactPath.PathOrders

/-! # Alpha path orders with a prescribed first pair

Two explicit three-block orders give one seed for every first class index.
-/
namespace ExactPath
namespace TwoPointPath

/-- A cyclic rearrangement of two separated intervals. -/
def gapCycle (a b c i : ℕ) : ℕ :=
  if i = 0 then b else if i ≤ a then i-1 else
    if i < b then i else if i < c then i+1 else a

/-- Two independent interval rotations. -/
def twoCycles (a b c i : ℕ) : ℕ :=
  if i = 0 then a else if i ≤ a then i-1 else
    if i < b then i else if i < c then i+1 else b

theorem gapCycle_perm {a b c : ℕ} (hab : a < b) (hbc : b ≤ c) :
    RangePerm (c+1) (gapCycle a b c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; unfold gapCycle; split_ifs <;> omega
  · intro i hi j hj heq; unfold gapCycle at heq; split_ifs at heq <;> omega
  · intro x hx
    by_cases hxa : x < a
    · refine ⟨x+1, by omega, ?_⟩
      simp [gapCycle, show x+1 ≤ a by omega]
    · by_cases heqa : x = a
      · refine ⟨c, by omega, ?_⟩
        simp [gapCycle, show c ≠ 0 by omega, show ¬c ≤ a by omega,
          show ¬c < b by omega, heqa]
      · by_cases hxb : x < b
        · refine ⟨x, hx, ?_⟩
          simp [gapCycle, show x ≠ 0 by omega, show ¬x ≤ a by omega, hxb]
        · by_cases heqb : x = b
          · refine ⟨0, by omega, ?_⟩; simp [gapCycle, heqb]
          · refine ⟨x-1, by omega, ?_⟩
            simp only [gapCycle, show x-1 ≠ 0 by omega,
              show ¬x-1 ≤ a by omega, show ¬x-1 < b by omega,
              show x-1 < c by omega, if_false, if_true]
            omega

theorem twoCycles_perm {a b c : ℕ} (hab : a < b) (hbc : b ≤ c) :
    RangePerm (c+1) (twoCycles a b c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; unfold twoCycles; split_ifs <;> omega
  · intro i hi j hj heq; unfold twoCycles at heq; split_ifs at heq <;> omega
  · intro x hx
    by_cases hxa : x < a
    · refine ⟨x+1, by omega, ?_⟩; simp [twoCycles, show x+1 ≤ a by omega]
    · by_cases heqa : x = a
      · refine ⟨0, by omega, ?_⟩; simp [twoCycles, heqa]
      · by_cases hxb : x < b
        · refine ⟨x, hx, ?_⟩
          simp [twoCycles, show x ≠ 0 by omega, show ¬x ≤ a by omega, hxb]
        · by_cases heqb : x = b
          · refine ⟨c, by omega, ?_⟩
            simp [twoCycles, show c ≠ 0 by omega, show ¬c ≤ a by omega,
              show ¬c < b by omega, heqb]
          · refine ⟨x-1, by omega, ?_⟩
            simp only [twoCycles, show x-1 ≠ 0 by omega,
              show ¬x-1 ≤ a by omega, show ¬x-1 < b by omega,
              show x-1 < c by omega, if_false, if_true]
            omega

def frontCycle (a i : ℕ) : ℕ :=
  if i = 0 then a else if i ≤ a then i-1 else i

def backCycle (a c i : ℕ) : ℕ :=
  if i < a then i else if i < c then i+1 else a

theorem frontCycle_perm {a n : ℕ} (ha : a < n) :
    RangePerm n (frontCycle a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; unfold frontCycle; split_ifs <;> omega
  · intro i hi j hj heq; unfold frontCycle at heq; split_ifs at heq <;> omega
  · intro x hx
    by_cases hxa : x < a
    · refine ⟨x+1, by omega, ?_⟩; simp [frontCycle, show x+1 ≤ a by omega]
    · by_cases heq : x = a
      · exact ⟨0, by omega, by simp [frontCycle, heq]⟩
      · exact ⟨x, hx, by simp [frontCycle, show x ≠ 0 by omega, show ¬x ≤ a by omega]⟩

theorem backCycle_perm {a c : ℕ} (ha : a ≤ c) :
    RangePerm (c+1) (backCycle a c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; unfold backCycle; split_ifs <;> omega
  · intro i hi j hj heq; unfold backCycle at heq; split_ifs at heq <;> omega
  · intro x hx
    by_cases hxa : x < a
    · exact ⟨x, hx, by simp [backCycle, hxa]⟩
    · by_cases heq : x = a
      · exact ⟨c, by omega, by simp [backCycle, show ¬c < a by omega, heq]⟩
      · refine ⟨x-1, by omega, ?_⟩
        simp only [backCycle, show ¬x-1 < a by omega,
          show x-1 < c by omega, if_false, if_true]; omega

/-- Positive even initial index `2*k`, with majority width `3*k+1`. -/
def evenIndexSeed (k i : ℕ) : ℕ :=
  if i % 2 = 0 then gapCycle k (2*k) (3*k) (i/2) else i/2

theorem evenIndexSeed_alpha {k : ℕ} (hk : 0 < k) :
    IsAlphaPathOrder (3*k+1) (3*k) (evenIndexSeed k) := by
  refine ⟨Or.inr rfl, ?_, ?_, ?_⟩
  · exact (gapCycle_perm (a := k) (b := 2*k) (c := 3*k)
      (by omega) (by omega)).congr (by intro i hi; simp [evenIndexSeed])
  · exact (RangePerm.id (3*k)).congr (by intro i hi; simp [evenIndexSeed]; omega)
  · have h := twoCycles_perm (a := 2*k) (b := 4*k-1) (c := 6*k-1)
      (by omega) (by omega)
    rw [show 6*k-1+1=(3*k+1)+3*k-1 by omega] at h
    apply h.congr
    intro i hi
    by_cases he : i%2=0
    · have ho : ¬(i+1)%2=0 := by omega
      simp only [twoCycles, evenIndexSeed, he, ho, if_true, if_false, gapCycle]
      split_ifs <;> omega
    · have ho : (i+1)%2=0 := by omega
      simp only [twoCycles, evenIndexSeed, he, ho, if_true, if_false, gapCycle]
      split_ifs <;> omega

@[simp] theorem evenIndexSeed_first (k : ℕ) : evenIndexSeed k 0 = 2*k := by
  simp [evenIndexSeed, gapCycle]
@[simp] theorem evenIndexSeed_second (k : ℕ) : evenIndexSeed k 1 = 0 := by
  simp [evenIndexSeed]
@[simp] theorem evenIndexSeed_last {k : ℕ} (hk : 0 < k) :
    evenIndexSeed k (2*(3*k)) = k := by
  simp [evenIndexSeed, gapCycle, show ¬3*k ≤ k by omega, show ¬3*k < 2*k by omega,
    show 3*k ≠ 0 by omega]

/-- Odd initial index `2*k+1`, with both class widths `3*k+3`. -/
def oddIndexSeed (k i : ℕ) : ℕ :=
  if i % 2 = 0 then frontCycle (2*k+1) (i/2)
  else backCycle (k+1) (3*k+2) (i/2)

theorem oddIndexSeed_alpha (k : ℕ) :
    IsAlphaPathOrder (3*k+3) (3*k+3) (oddIndexSeed k) := by
  refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
  · exact (frontCycle_perm (a := 2*k+1) (n := 3*k+3)
      (by omega)).congr (by intro i hi; simp [oddIndexSeed])
  · have h := backCycle_perm (a := k+1) (c := 3*k+2) (by omega)
    rw [show 3*k+2+1=3*k+3 by omega] at h
    exact h.congr (by intro i hi; simp [oddIndexSeed, show (2*i+1)/2=i by omega])
  · have h := twoCycles_perm (a := 2*k+1) (b := 4*k+3) (c := 6*k+4)
      (by omega) (by omega)
    rw [show 6*k+4+1=(3*k+3)+(3*k+3)-1 by omega] at h
    apply h.congr
    intro i hi
    by_cases he : i%2=0
    · have ho : ¬(i+1)%2=0 := by omega
      simp only [twoCycles, oddIndexSeed, he, ho, if_true, if_false, frontCycle, backCycle]
      split_ifs <;> omega
    · have ho : (i+1)%2=0 := by omega
      simp only [twoCycles, oddIndexSeed, he, ho, if_true, if_false, frontCycle, backCycle]
      split_ifs <;> omega

@[simp] theorem oddIndexSeed_first (k : ℕ) : oddIndexSeed k 0 = 2*k+1 := by
  simp [oddIndexSeed, frontCycle]
@[simp] theorem oddIndexSeed_second (k : ℕ) : oddIndexSeed k 1 = 0 := by
  simp [oddIndexSeed, backCycle]
@[simp] theorem oddIndexSeed_last (k : ℕ) :
    oddIndexSeed k (2*(3*k+3)-1) = k+1 := by
  simp only [oddIndexSeed, frontCycle, backCycle]
  split_ifs <;> omega

/-- Append an even order with its two classes exchanged. -/
def extendOdd (p : ℕ) (f g : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i ≤ 2*p then f i else
    if i % 2 = 0 then p+1 + g (i-(2*p+1)) else p + g (i-(2*p+1))

theorem extendOdd_alpha {p t x : ℕ} {f g : ℕ → ℕ}
    (hf : IsAlphaPathOrder (p+1) p f) (hg : IsAlphaPathOrder t t g)
    (hx : x ≤ p) (hxt : x < t)
    (hlast : f (2*p) = p-x) (hfirst : g 0 = x) :
    IsAlphaPathOrder (p+t+1) (p+t) (extendOdd p f g) := by
  refine ⟨Or.inr rfl, ?_, ?_, ?_⟩
  · have h := hf.low.append_perm hg.high
    rw [show (p+1)+t=p+t+1 by omega] at h
    apply h.congr
    intro i hi
    simp only [RangePerm.append, extendOdd, show (2*i)%2=0 by omega, if_true]
    by_cases hlt : i < p+1
    · simp [hlt, show 2*i ≤ 2*p by omega]
    · simp [hlt, show ¬2*i ≤ 2*p by omega,
        show 2*i-(2*p+1)=2*(i-(p+1))+1 by omega]
  · have h := hf.high.append_perm hg.low
    apply h.congr
    intro i hi
    simp only [RangePerm.append, extendOdd, show ¬(2*i+1)%2=0 by omega, if_false]
    by_cases hlt : i < p
    · simp [hlt, show 2*i+1 ≤ 2*p by omega]
    · simp [hlt, show ¬2*i+1 ≤ 2*p by omega,
        show 2*i+1-(2*p+1)=2*(i-p) by omega]
  · have hone : RangePerm 1 (fun _ => 0) := by
      refine ⟨?_, ?_, ?_⟩ <;> intros <;> try omega
      exact ⟨0, by omega, by omega⟩
    have h := (hf.sums.append_perm hone).append_perm hg.sums
    rw [show ((p+1)+p-1+1)+(t+t-1)=(p+t+1)+(p+t)-1 by omega] at h
    apply h.congr
    intro i hi
    simp only [RangePerm.append, extendOdd]
    by_cases hlt : i < 2*p
    · simp only [show i < (p+1)+p-1+1 by omega,
        show i < (p+1)+p-1 by omega, show i ≤ 2*p by omega,
        show i+1 ≤ 2*p by omega, if_true]
    · by_cases heq : i=2*p
      · subst i
        simp only [show 2*p < (p+1)+p-1+1 by omega,
          show ¬2*p < (p+1)+p-1 by omega, if_true, if_false,
          show 2*p ≤ 2*p by omega, show ¬2*p+1 ≤ 2*p by omega,
          show ¬(2*p+1)%2=0 by omega,
          show 2*p+1-(2*p+1)=0 by omega, hlast, hfirst]
        omega
      · simp only [show ¬i < (p+1)+p-1+1 by omega,
          show ¬i ≤ 2*p by omega, show ¬i+1 ≤ 2*p by omega, if_false,
          show i-((p+1)+p-1+1)=i-(2*p+1) by omega,
          show i+1-(2*p+1)=i-(2*p+1)+1 by omega]
        split_ifs <;> omega

theorem extendOdd_first {p : ℕ} {f g : ℕ → ℕ} :
    extendOdd p f g 0 = f 0 := by simp [extendOdd]

theorem extendOdd_second {p : ℕ} {f g : ℕ → ℕ} (hp : 0<p) :
    extendOdd p f g 1 = f 1 := by simp [extendOdd, show 1≤2*p by omega]

theorem extendOdd_last {p t x : ℕ} {f g : ℕ → ℕ} (hxt : x<t)
    (hlast : g (2*t-1) = t-1-x) :
    extendOdd p f g (2*(p+t)) = p+t-x := by
  simp only [extendOdd, show ¬2*(p+t) ≤ 2*p by omega,
    show (2*(p+t))%2=0 by omega, if_false, if_true,
    show 2*(p+t)-(2*p+1)=2*t-1 by omega, hlast]
  omega

/-- Every index occurs as the first member of the pair `(x,0)` in an odd
alpha path, with its complementary majority index at the far endpoint. -/
theorem exists_seed (x : ℕ) :
    ∃ p f, 0<p ∧ x≤p ∧ IsAlphaPathOrder (p+1) p f ∧
      f 0=x ∧ f 1=0 ∧ f (2*p)=p-x := by
  by_cases hx : x=0
  · subst x
    exact ⟨1, fun i => i/2, by omega, by omega,
      IsAlphaPathOrder.walecki (Or.inr rfl), rfl, rfl, rfl⟩
  rcases Nat.mod_two_eq_zero_or_one x with hpar | hpar
  · let k := x/2
    have hk : 0<k := by dsimp [k]; omega
    have heq : x=2*k := by dsimp [k]; omega
    refine ⟨3*k, evenIndexSeed k, by omega, by omega,
      evenIndexSeed_alpha hk, ?_, evenIndexSeed_second k, ?_⟩
    · rw [evenIndexSeed_first, heq]
    · rw [evenIndexSeed_last hk]; omega
  · let k := x/2
    let b := 3*k+3
    let c := 2*x+1
    have heq : x=2*k+1 := by dsimp [k]; omega
    have hxb : x<b := by dsimp [b]; omega
    obtain ⟨g, hg, hgfirst, hglast⟩ := exists_odd_alpha_path_order c x
      (by dsimp [c]; omega) (Or.inr (by dsimp [c]; omega))
    have hf : IsAlphaPathOrder b b (oddIndexSeed k) := oddIndexSeed_alpha k
    have hflast : oddIndexSeed k (2*b-1)=b-1-x := by
      dsimp [b]; rw [oddIndexSeed_last]; omega
    have hj := IsAlphaPathOrder.join_alpha (show 0<b by omega)
      (show 0<(c+1)+c by omega) hf hg hflast hxb hgfirst
    refine ⟨b+c, IsAlphaPathOrder.join b (oddIndexSeed k) g,
      by omega, by omega, ?_, ?_, ?_, ?_⟩
    · simpa only [show b+(c+1)=b+c+1 by omega] using hj
    · simp [IsAlphaPathOrder.join, show 0<2*b by omega, heq]
    · simp [IsAlphaPathOrder.join, show 1<2*b by omega]
    · simp only [IsAlphaPathOrder.join, show ¬2*(b+c)<2*b by omega,
        if_false, show 2*(b+c)-2*b=2*c by omega, hglast]
      dsimp [c]; omega

/-- The first pair `(x,0)` is available at every sufficiently large odd width. -/
theorem exists_eventual (x : ℕ) :
    ∃ P, ∀ p, P≤p → ∃ f, IsAlphaPathOrder (p+1) p f ∧
      f 0=x ∧ f 1=0 ∧ f (2*p)=p-x := by
  obtain ⟨q, f, hq, hxq, hf, hf0, hf1, hflast⟩ := exists_seed x
  refine ⟨q+x+1, ?_⟩
  intro p hp
  let t := p-q
  have hxt : x<t := by dsimp [t]; omega
  have hsum : q+t=p := by dsimp [t]; omega
  obtain ⟨g, hg, hg0, hglast⟩ := exists_even_alpha_path_order t x hxt
  refine ⟨extendOdd q f g, ?_, ?_, ?_, ?_⟩
  · simpa only [hsum] using extendOdd_alpha hf hg hxq hxt hflast hg0
  · rw [extendOdd_first, hf0]
  · rw [extendOdd_second hq, hf1]
  · rw [←hsum]; exact extendOdd_last hxt hglast

end TwoPointPath
end ExactPath
