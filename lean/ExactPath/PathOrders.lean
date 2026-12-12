import Mathlib.Tactic

/-!
# Numeric alpha orders for paths

The even positions are the low class and the odd positions the high class.
`f` gives independent, zero-based indices in these two classes.  Thus an
alpha order is exactly a permutation of each class whose adjacent index sums
are a permutation of the interval of edge indices.  The usual vertex label
at an odd position is `a + b - 1 - f i`; at an even position it is `f i`.

This file is independent of any graph-labeling existence assumption.

Source statements checked against:
* M. A. Ollis, "Sequences in dihedral groups with distinct partial products",
  Australas. J. Combin. 78 (2020), Lemma 5.5:
  https://ajc.maths.uq.edu.au/pdf/78/ajc_v78_p035.pdf
* R. Cattell, "Graceful labellings of paths", Discrete Math. 307 (2007),
  Corollary 1, DOI 10.1016/j.disc.2007.03.046, as stated in Shan and Zhong,
  Lemma 2(c): https://arxiv.org/html/2605.14295v2
The proofs below are self-contained and do not import these results as axioms.
-/
namespace ExactPath

/-- A permutation of the natural-number interval `[0,n)`. Values outside the
interval are irrelevant. -/
structure RangePerm (n : ℕ) (f : ℕ → ℕ) : Prop where
  maps_lt : ∀ i, i < n → f i < n
  injective : ∀ i, i < n → ∀ j, j < n → f i = f j → i = j
  surjective : ∀ x, x < n → ∃ i, i < n ∧ f i = x

namespace RangePerm

/-- Turn bounded-domain permutation evidence into an actual finite equivalence. -/
noncomputable def equiv {n : ℕ} {f : ℕ → ℕ} (h : RangePerm n f) : Fin n ≃ Fin n :=
  Equiv.ofBijective (fun i => ⟨f i, h.maps_lt i i.isLt⟩) (by
    constructor
    · intro i j hij
      apply Fin.ext
      exact h.injective i i.isLt j j.isLt (congrArg Fin.val hij)
    · intro x
      obtain ⟨i, hi, heq⟩ := h.surjective x x.isLt
      exact ⟨⟨i, hi⟩, Fin.ext heq⟩)

@[simp] theorem equiv_apply {n : ℕ} {f : ℕ → ℕ} (h : RangePerm n f) (i : Fin n) :
    (h.equiv i).val = f i := rfl


theorem id (n : ℕ) : RangePerm n (fun i => i) := by
  exact ⟨fun _ h => h, fun _ _ _ _ h => h, fun x hx => ⟨x, hx, rfl⟩⟩

theorem congr {n : ℕ} {f g : ℕ → ℕ} (hf : RangePerm n f)
    (h : ∀ i, i < n → f i = g i) : RangePerm n g := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; rw [← h i hi]; exact hf.maps_lt i hi
  · intro i hi j hj heq
    exact hf.injective i hi j hj (by rwa [h i hi, h j hj])
  · intro x hx
    obtain ⟨i, hi, heq⟩ := hf.surjective x hx
    exact ⟨i, hi, by rwa [← h i hi]⟩

theorem reverse (n : ℕ) : RangePerm n (fun i => n - 1 - i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; omega
  · intro i hi j hj heq; omega
  · intro x hx; exact ⟨n - 1 - x, by omega, by omega⟩

theorem reflect {n : ℕ} {f : ℕ → ℕ} (hf : RangePerm n f) :
    RangePerm n (fun i => n - 1 - f i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; have := hf.maps_lt i hi; omega
  · intro i hi j hj heq
    have := hf.maps_lt i hi
    have := hf.maps_lt j hj
    apply hf.injective i hi j hj; omega
  · intro x hx
    obtain ⟨i, hi, heq⟩ := hf.surjective (n - 1 - x) (by omega)
    exact ⟨i, hi, by omega⟩

/-- Put a second interval permutation after the first, with disjoint ranges. -/
def append (m : ℕ) (f g : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < m then f i else m + g (i - m)

theorem append_perm {m n : ℕ} {f g : ℕ → ℕ}
    (hf : RangePerm m f) (hg : RangePerm n g) :
    RangePerm (m + n) (append m f g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simp only [append]
    split_ifs with h
    · have := hf.maps_lt i h; omega
    · have := hg.maps_lt (i - m) (by omega); omega
  · intro i hi j hj heq
    simp only [append] at heq
    split_ifs at heq with h1 h2
    · exact hf.injective i h1 j h2 heq
    · have := hf.maps_lt i h1; omega
    · have := hf.maps_lt j (by omega); omega
    · have := hg.injective (i-m) (by omega) (j-m) (by omega) (by omega)
      omega
  · intro x hx
    by_cases h : x < m
    · obtain ⟨i, hi, heq⟩ := hf.surjective x h
      exact ⟨i, by omega, by simp [append, hi, heq]⟩
    · obtain ⟨i, hi, heq⟩ := hg.surjective (x-m) (by omega)
      refine ⟨m+i, by omega, ?_⟩
      simp only [append, show ¬ m+i < m by omega, if_false,
        show m+i-m=i by omega, heq]
      omega

end RangePerm

/-- A numeric alpha order on a path. The two classes occupy alternating
positions, and every allowed edge sum occurs exactly once. -/
structure IsAlphaPathOrder (a b : ℕ) (f : ℕ → ℕ) : Prop where
  balanced : a = b ∨ a = b + 1
  low : RangePerm a (fun j => f (2*j))
  high : RangePerm b (fun j => f (2*j+1))
  sums : RangePerm (a+b-1) (fun j => f j + f (j+1))

namespace IsAlphaPathOrder

/-- The elementary Walecki order in class-index coordinates. -/
theorem walecki {a b : ℕ} (hab : a = b ∨ a = b+1) :
    IsAlphaPathOrder a b (fun i => i / 2) := by
  refine ⟨hab, ?_, ?_, ?_⟩
  · exact (RangePerm.id a).congr (by intro i hi; omega)
  · exact (RangePerm.id b).congr (by intro i hi; omega)
  · exact (RangePerm.id (a+b-1)).congr (by intro i hi; omega)

theorem index_lt {a b : ℕ} {f : ℕ → ℕ} (h : IsAlphaPathOrder a b f)
    {i : ℕ} (hi : i < a+b) :
    f i < if i % 2 = 0 then a else b := by
  rcases h.balanced with hab | hab <;> by_cases he : i % 2 = 0
  all_goals simp only [he, if_true, if_false]
  all_goals first
  | have hj : i/2 < a := by omega
    have heq : i = 2*(i/2) := by omega
    simpa only [← heq] using h.low.maps_lt (i/2) hj
  | have hj : i/2 < b := by omega
    have heq : i = 2*(i/2)+1 := by omega
    simpa only [← heq] using h.high.maps_lt (i/2) hj

/-- Reverse the index order separately in each color class. -/
def reflect (a b : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i % 2 = 0 then a - 1 - f i else b - 1 - f i

theorem reflect_alpha {a b : ℕ} {f : ℕ → ℕ} (h : IsAlphaPathOrder a b f) :
    IsAlphaPathOrder a b (reflect a b f) := by
  refine ⟨h.balanced, ?_, ?_, ?_⟩
  · exact h.low.reflect.congr (by intro i hi; simp [reflect])
  · exact h.high.reflect.congr (by intro i hi; simp [reflect])
  · apply h.sums.reflect.congr
    intro i hi
    have h0 := h.index_lt (i := i) (by omega)
    have h1 := h.index_lt (i := i+1) (by omega)
    unfold reflect
    split_ifs at * <;> omega

/-- Concatenate an even order and an order starting in the low class. -/
def join (p : ℕ) (f g : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < 2*p then f i else p + g (i - 2*p)

/-- Matching the first index of the second piece to the complementary last
index of the first fills exactly the missing edge sum. -/
theorem join_alpha {p a b e : ℕ} {f g : ℕ → ℕ}
    (hp : 0 < p) (hab : 0 < a+b)
    (hf : IsAlphaPathOrder p p f) (hg : IsAlphaPathOrder a b g)
    (hlast : f (2*p-1) = p-1-e) (he : e < p) (hfirst : g 0 = e) :
    IsAlphaPathOrder (p+a) (p+b) (join p f g) := by
  refine ⟨by rcases hg.balanced with h | h <;> omega, ?_, ?_, ?_⟩
  · apply (hf.low.append_perm hg.low).congr
    intro i hi
    simp only [RangePerm.append, join]
    by_cases h : i < p
    · simp [h, show 2*i < 2*p by omega]
    · simp [h, show ¬ 2*i < 2*p by omega,
        show 2*i-2*p=2*(i-p) by omega]
  · apply (hf.high.append_perm hg.high).congr
    intro i hi
    simp only [RangePerm.append, join]
    by_cases h : i < p
    · simp [h, show 2*i+1 < 2*p by omega]
    · simp [h, show ¬ 2*i+1 < 2*p by omega,
        show 2*i+1-2*p=2*(i-p)+1 by omega]
  · have hone : RangePerm 1 (fun _ => 0) := by
      refine ⟨?_, ?_, ?_⟩ <;> intros <;> try omega
      exact ⟨0, by omega, by omega⟩
    have hleft := hf.sums.append_perm hone
    have htotal := hleft.append_perm hg.sums
    have hsize : (p+p-1+1)+(a+b-1) = (p+a)+(p+b)-1 := by omega
    rw [hsize] at htotal
    apply htotal.congr
    intro i hi
    simp only [RangePerm.append, join]
    by_cases hlt : i < 2*p-1
    · have hlt0 : i < p+p-1+1 := by omega
      have hlt1 : i < p+p-1 := by omega
      simp only [hlt0, hlt1, if_true, show i < 2*p by omega,
        show i+1 < 2*p by omega]
    · by_cases heq : i = 2*p-1
      · subst i
        simp only [show 2*p-1 < p+p-1+1 by omega,
          show ¬ 2*p-1 < p+p-1 by omega, if_true, if_false,
          show 2*p-1 < 2*p by omega,
          show ¬ 2*p-1+1 < 2*p by omega,
          show 2*p-1+1-2*p=0 by omega, hlast, hfirst]
        omega
      · simp only [show ¬ i < p+p-1+1 by omega,
          show ¬ i < 2*p by omega, show ¬ i+1 < 2*p by omega,
          if_false]
        rw [show i-(p+p-1+1)=i-2*p by omega,
          show i+1-2*p=i-2*p+1 by omega]
        omega


/-- The middle-endpoint order of even width `2*e+1`. It is the join of
two odd Walecki orders, with their majority classes opposite. -/
def middle (e : ℕ) (i : ℕ) : ℕ :=
  if i % 2 = 0 then
    RangePerm.append (e+1) (fun j => e-j) (fun j => e-1-j) (i/2)
  else
    RangePerm.append e (fun j => e-1-j) (fun j => e-j) (i/2)

theorem middle_alpha (e : ℕ) : IsAlphaPathOrder (2*e+1) (2*e+1) (middle e) := by
  refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
  · have h := (RangePerm.reverse (e+1)).append_perm (RangePerm.reverse e)
    rw [show e+1+e=2*e+1 by omega] at h
    exact h.congr (by intro i hi; simp [middle])
  · have h := (RangePerm.reverse e).append_perm (RangePerm.reverse (e+1))
    rw [show e+(e+1)=2*e+1 by omega] at h
    exact h.congr (by intro i hi; simp [middle, show (2*i+1)/2=i by omega])
  · have hone : RangePerm 1 (fun _ => 0) := by
      refine ⟨?_, ?_, ?_⟩ <;> intros <;> try omega
      exact ⟨0, by omega, by omega⟩
    have h := ((RangePerm.reverse (2*e)).append_perm hone).append_perm
      (RangePerm.reverse (2*e))
    have hsize : 2*e+1+2*e = (2*e+1)+(2*e+1)-1 := by omega
    rw [hsize] at h
    apply h.congr
    intro i hi
    simp only [middle, RangePerm.append]
    split_ifs <;> omega

@[simp] theorem middle_first (e : ℕ) : middle e 0 = e := by
  simp [middle, RangePerm.append]

@[simp] theorem middle_last (e : ℕ) : middle e (2*(2*e+1)-1) = e := by
  simp only [middle, RangePerm.append]
  split_ifs <;> omega

end IsAlphaPathOrder

/-- Every index in either class of an even path can be prescribed at its
endpoint. The opposite endpoint has the complementary class index.

The proof uses only explicit Walecki orders, index reflection, concatenation,
and strong induction. In particular, it has no path-labeling provider premise.
This is the class-index form of Ollis, Lemma 5.5 (2020), citing Kotzig (1973).
-/
theorem exists_even_alpha_path_order (b e : ℕ) (he : e < b) :
    ∃ f : ℕ → ℕ, IsAlphaPathOrder b b f ∧ f 0 = e ∧
      f (2*b-1) = b-1-e := by
  induction b using Nat.strong_induction_on generalizing e with
  | h b ih =>
    have lower : ∀ e, e < b → 2*e+1 ≤ b →
        ∃ f : ℕ → ℕ, IsAlphaPathOrder b b f ∧ f 0 = e ∧
          f (2*b-1) = b-1-e := by
      intro e he hlow
      by_cases hmid : b = 2*e+1
      · subst b
        refine ⟨IsAlphaPathOrder.middle e, IsAlphaPathOrder.middle_alpha e,
          IsAlphaPathOrder.middle_first e, ?_⟩
        rw [IsAlphaPathOrder.middle_last]
        omega
      · let p := e+1
        let c := b-p
        have hp : 0 < p := by dsimp [p]; omega
        have hc : e < c := by dsimp [p, c]; omega
        have hcb : c < b := by dsimp [p, c]; omega
        have hsum : p+c=b := by dsimp [p, c]; omega
        obtain ⟨g, hg, hgfirst, hglast⟩ := ih c hcb e hc
        let f := IsAlphaPathOrder.reflect p p (fun i => i/2)
        have hf : IsAlphaPathOrder p p f :=
          (IsAlphaPathOrder.walecki (a := p) (b := p) (Or.inl rfl)).reflect_alpha
        have hffirst : f 0 = e := by simp [f, IsAlphaPathOrder.reflect, p]
        have hflast : f (2*p-1) = p-1-e := by
          simp only [f, IsAlphaPathOrder.reflect]
          split_ifs <;> dsimp [p] at * <;> omega
        refine ⟨IsAlphaPathOrder.join p f g, ?_, ?_, ?_⟩
        · have hj := IsAlphaPathOrder.join_alpha hp (show 0 < c+c by omega)
            hf hg hflast (show e < p by dsimp [p]; omega) hgfirst
          simpa only [hsum] using hj
        · simpa [IsAlphaPathOrder.join, hp] using hffirst
        · have hbnd : ¬ 2*b-1 < 2*p := by omega
          simp only [IsAlphaPathOrder.join, hbnd, if_false,
            show 2*b-1-2*p=2*c-1 by omega, hglast]
          omega
    by_cases hlow : 2*e+1 ≤ b
    · exact lower e he hlow
    · let e' := b-1-e
      have he' : e' < b := by dsimp [e']; omega
      have hlow' : 2*e'+1 ≤ b := by dsimp [e']; omega
      obtain ⟨f, hf, hfirst, hlast⟩ := lower e' he' hlow'
      refine ⟨IsAlphaPathOrder.reflect b b f, hf.reflect_alpha, ?_, ?_⟩
      · simp only [IsAlphaPathOrder.reflect, Nat.zero_mod, if_true, hfirst]
        dsimp [e']; omega
      · simp only [IsAlphaPathOrder.reflect, hlast]
        split_ifs <;> dsimp [e'] at * <;> omega

/-- Every noncentral majority-class index is an endpoint of an odd alpha
path. For the singleton, its unique index zero is included. The excluded
case `b = 2*e > 0` would force the two distinct endpoints to have the same
index. Equivalently, the only excluded index occurs at the middle of the
majority class when the order is `1 mod 4` and is greater than one.

This is the positive endpoint part of Cattell's theorem, proved here by
explicit constructions rather than assumed from that theorem.
-/
theorem exists_odd_alpha_path_order (b e : ℕ) (he : e ≤ b)
    (hcentral : b = 0 ∨ b ≠ 2*e) :
    ∃ f : ℕ → ℕ, IsAlphaPathOrder (b+1) b f ∧ f 0 = e ∧
      f (2*b) = b-e := by
  induction b using Nat.strong_induction_on generalizing e with
  | h b ih =>
    by_cases hb : b = 0
    · subst b
      have he0 : e = 0 := by omega
      subst e
      exact ⟨fun i => i/2, IsAlphaPathOrder.walecki (Or.inr rfl), rfl, rfl⟩
    have lower : ∀ e, 2*e < b →
        ∃ f : ℕ → ℕ, IsAlphaPathOrder (b+1) b f ∧ f 0 = e ∧
          f (2*b) = b-e := by
      intro e hlow
      have hsplit : ∃ p c : ℕ, p+c=b ∧ e<p ∧ e≤c ∧ c<b ∧ (c=0 ∨ c≠2*e) := by
        by_cases hbad : b=3*e+1 ∧ 0<e
        · refine ⟨e+2, b-(e+2), ?_, ?_, ?_, ?_, Or.inr ?_⟩ <;> omega
        · refine ⟨e+1, b-(e+1), ?_, ?_, ?_, ?_, ?_⟩ <;> try omega
      obtain ⟨p, c, hsum, hep, hec, hcb, hc⟩ := hsplit
      obtain ⟨f, hf, hfirst, hlast⟩ := exists_even_alpha_path_order p e hep
      obtain ⟨g, hg, hgfirst, hglast⟩ := ih c hcb e hec hc
      refine ⟨IsAlphaPathOrder.join p f g, ?_, ?_, ?_⟩
      · have hj := IsAlphaPathOrder.join_alpha (show 0<p by omega)
          (show 0<(c+1)+c by omega) hf hg hlast hep hgfirst
        simpa only [show p+(c+1)=b+1 by omega, hsum] using hj
      · simpa [IsAlphaPathOrder.join, show 0<2*p by omega] using hfirst
      · simp only [IsAlphaPathOrder.join, show ¬ 2*b<2*p by omega,
          if_false, show 2*b-2*p=2*c by omega, hglast]
        omega
    by_cases hlow : 2*e < b
    · exact lower e hlow
    · let e' := b-e
      have hlow' : 2*e' < b := by dsimp [e']; omega
      obtain ⟨f, hf, hfirst, hlast⟩ := lower e' hlow'
      refine ⟨IsAlphaPathOrder.reflect (b+1) b f, hf.reflect_alpha, ?_, ?_⟩
      · simp only [IsAlphaPathOrder.reflect, Nat.zero_mod, if_true, hfirst]
        dsimp [e']; omega
      · simp only [IsAlphaPathOrder.reflect, show (2*b)%2=0 by omega,
          if_true, hlast]
        dsimp [e']; omega

/-- The allowed zero-based indices at the initial endpoint of a path of
order `n`. This includes the singleton and excludes just the middle majority
index for nonsingleton orders congruent to one modulo four. -/
def AllowedPathEndpoint (n e : ℕ) : Prop :=
  e < (n+1)/2 ∧ (n = 1 ∨ n ≠ 4*e+1)

/-- Uniform even/odd endpoint theorem in terms of the number of vertices. -/
theorem exists_alpha_path_order (n e : ℕ) (he : AllowedPathEndpoint n e) :
    ∃ f : ℕ → ℕ, IsAlphaPathOrder ((n+1)/2) (n/2) f ∧ f 0 = e ∧
      f (n-1) = (n+1)/2-1-e := by
  obtain ⟨herange, hcentral⟩ := he
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have hwidth : (n+1)/2 = n/2 := by omega
    have hlast : n-1=2*(n/2)-1 := by omega
    simpa only [hwidth, hlast] using
      exists_even_alpha_path_order (n/2) e (by omega)
  · have hwidth : (n+1)/2 = n/2+1 := by omega
    have hlast : n-1=2*(n/2) := by omega
    have hc : n/2=0 ∨ n/2≠2*e := by omega
    simpa only [hwidth, hlast, Nat.add_sub_cancel] using
      exists_odd_alpha_path_order (n/2) e (by omega) hc

end ExactPath
