import Mathlib.Tactic

namespace ExactPath.PathPacketBoundary

/-- An assertion valid for every sufficiently large natural parameter. -/
def Eventually (P : ℕ → Prop) : Prop := ∃ N, ∀ a, N ≤ a → P a

theorem eventually_and {P Q : ℕ → Prop} (hP : Eventually P) (hQ : Eventually Q) :
    Eventually (fun a => P a ∧ Q a) := by
  obtain ⟨N, hN⟩ := hP
  obtain ⟨M, hM⟩ := hQ
  exact ⟨max N M, fun a ha => ⟨hN a (le_trans (le_max_left _ _) ha),
    hM a (le_trans (le_max_right _ _) ha)⟩⟩

theorem eventually_mono {P Q : ℕ → Prop} (hP : Eventually P)
    (h : ∀ a, P a → Q a) : Eventually Q := by
  obtain ⟨N, hN⟩ := hP
  exact ⟨N, fun a ha => h a (hN a ha)⟩

structure Line where
  slope : ℤ
  offset : ℤ
  deriving DecidableEq

def Line.eval (f : Line) (a : ℕ) : ℤ := f.slope * (a : ℤ) + f.offset

def Line.Nonnegative (f : Line) : Prop :=
  0 < f.slope ∨ f.slope = 0 ∧ 0 ≤ f.offset

instance (f : Line) : Decidable f.Nonnegative := inferInstanceAs (Decidable (_ ∨ _))

theorem line_pos (s c : ℤ) (hs : 0 < s) :
    Eventually (fun a => 0 < s * (a : ℤ) + c) := by
  refine ⟨c.natAbs + 1, ?_⟩
  intro a ha
  have hc : - (c.natAbs : ℤ) ≤ c := by simpa only [Int.natCast_natAbs] using neg_abs_le c
  have ha' : (c.natAbs : ℤ) + 1 ≤ (a : ℤ) := by exact_mod_cast ha
  have hs' : 1 ≤ s := hs
  have hmul := mul_le_mul_of_nonneg_right hs' (show 0 ≤ (a : ℤ) by positivity)
  nlinarith

theorem line_sign (f : Line) :
    (f.Nonnegative ∧ Eventually (fun a => 0 ≤ f.eval a)) ∨
    (¬f.Nonnegative ∧ Eventually (fun a => f.eval a < 0)) := by
  by_cases hs : 0 < f.slope
  · exact Or.inl ⟨Or.inl hs, eventually_mono (line_pos f.slope f.offset hs)
      (fun _ h => le_of_lt h)⟩
  by_cases hz : f.slope = 0
  · by_cases hc : 0 ≤ f.offset
    · exact Or.inl ⟨Or.inr ⟨hz, hc⟩, ⟨0, fun a _ => by simpa [Line.eval, hz]⟩⟩
    · exact Or.inr ⟨by simp [Line.Nonnegative, hz, hc],
        ⟨0, fun a _ => by simpa [Line.eval, hz] using (lt_of_not_ge hc)⟩⟩
  · refine Or.inr ⟨by simp [Line.Nonnegative, hs, hz], ?_⟩
    have hn : 0 < -f.slope := by omega
    exact eventually_mono (line_pos (-f.slope) (-f.offset) hn) (fun a h => by
      dsimp [Line.eval]; nlinarith)

def Line.sub (f g : Line) : Line := ⟨f.slope - g.slope, f.offset - g.offset⟩

@[simp] theorem sub_eval (f g : Line) (a : ℕ) :
    (f.sub g).eval a = f.eval a - g.eval a := by simp [Line.sub, Line.eval]; ring

def maxLine (f g : Line) : Line := if (f.sub g).Nonnegative then f else g

def minLine (f g : Line) : Line := if (f.sub g).Nonnegative then g else f

theorem envelopes (f g : Line) : Eventually (fun a =>
    (maxLine f g).eval a = max (f.eval a) (g.eval a) ∧
    (minLine f g).eval a = min (f.eval a) (g.eval a)) := by
  rcases line_sign (f.sub g) with ⟨h, he⟩ | ⟨h, he⟩
  · apply eventually_mono he
    intro a ha
    have hh : g.eval a ≤ f.eval a := by simpa using ha
    simp [maxLine, minLine, h, max_eq_left hh, min_eq_right hh]
  · apply eventually_mono he
    intro a ha
    have hh : f.eval a ≤ g.eval a := by have := ha; simp only [sub_eval] at this; omega
    simp [maxLine, minLine, h, max_eq_right hh, min_eq_left hh]

/-- `positive = true` means sign +1; false means sign -1. -/
structure Constraint where
  positive : Bool
  drift : ℤ
  offset : ℤ
  widthOffset : ℤ
  excludeMidpoint : Bool
  deriving DecidableEq

def Constraint.rank (q : Constraint) (a : ℕ) (R : ℤ) : ℤ :=
  (if q.positive then R else -R) + q.drift * (a : ℤ) + q.offset

def Constraint.lower (q : Constraint) : Line :=
  if q.positive then ⟨-q.drift, -q.offset⟩
  else ⟨q.drift - 1, q.offset - q.widthOffset + 1⟩

def Constraint.upper (q : Constraint) : Line :=
  if q.positive then ⟨1-q.drift, q.widthOffset-1-q.offset⟩
  else ⟨q.drift, q.offset⟩

def Constraint.InRange (q : Constraint) (a : ℕ) (R : ℤ) : Prop :=
  0 ≤ q.rank a R ∧ q.rank a R ≤ (a : ℤ) + q.widthOffset - 1

def Constraint.Valid (q : Constraint) (a : ℕ) (R : ℤ) : Prop :=
  q.InRange a R ∧ (q.excludeMidpoint = true → 2*q.rank a R ≠ (a : ℤ)+q.widthOffset-1)

theorem constraint_interval (q : Constraint) (a : ℕ) (R : ℤ) :
    q.InRange a R ↔ q.lower.eval a ≤ R ∧ R ≤ q.upper.eval a := by
  cases h : q.positive <;>
    simp [Constraint.InRange, Constraint.rank, Constraint.lower, Constraint.upper, h, Line.eval] <;> constructor <;> intro hh <;> constructor <;> nlinarith [hh.1, hh.2]

def lowerEnvelope : List Constraint → Line
  | [] => ⟨0, 0⟩
  | q :: qs => maxLine q.lower (lowerEnvelope qs)

def upperEnvelope (b : ℤ) : List Constraint → Line
  | [] => ⟨1, b-1⟩
  | q :: qs => minLine q.upper (upperEnvelope b qs)

def InRange (b : ℤ) (qs : List Constraint) (a : ℕ) (R : ℤ) : Prop :=
  (0 ≤ R ∧ R ≤ (a : ℤ)+b-1) ∧ ∀ q ∈ qs, q.InRange a R

def Valid (b : ℤ) (qs : List Constraint) (a : ℕ) (R : ℤ) : Prop :=
  InRange b qs a R ∧ ∀ q ∈ qs,
    q.excludeMidpoint = true → 2*q.rank a R ≠ (a : ℤ)+q.widthOffset-1

theorem envelope_interval (b : ℤ) (qs : List Constraint) : Eventually (fun a =>
    ∀ R, InRange b qs a R ↔ (lowerEnvelope qs).eval a ≤ R ∧
      R ≤ (upperEnvelope b qs).eval a) := by
  induction qs with
  | nil => exact ⟨0, fun a _ R => by simp [InRange, lowerEnvelope, upperEnvelope, Line.eval]; omega⟩
  | cons q qs ih =>
    have h := eventually_and ih (eventually_and
      (envelopes q.lower (lowerEnvelope qs)) (envelopes q.upper (upperEnvelope b qs)))
    apply eventually_mono h
    intro a ⟨hi, hl, hu⟩ R
    simp only [lowerEnvelope, upperEnvelope, hl.1, hu.2, max_le_iff, le_min_iff]
    have hc := constraint_interval q a R
    have ht := hi R
    simp only [InRange, List.mem_cons, forall_eq_or_imp] at *
    tauto

theorem eventually_not_false : ¬Eventually (fun _ => False) := by
  rintro ⟨N, hN⟩
  exact hN N le_rfl

theorem line_nonnegative_iff (f : Line) :
    Eventually (fun a => 0 ≤ f.eval a) ↔ f.Nonnegative := by
  rcases line_sign f with ⟨h, he⟩ | ⟨h, he⟩
  · exact ⟨fun _ => h, fun _ => he⟩
  · constructor
    · intro hh
      apply False.elim
      apply eventually_not_false
      exact eventually_mono (eventually_and hh he) (fun _ hh => by omega)
    · exact fun hh => False.elim (h hh)

theorem line_ne_zero (f : Line) (hs : f.slope ≠ 0) :
    Eventually (fun a => f.eval a ≠ 0) := by
  by_cases hp : 0 < f.slope
  · exact eventually_mono (line_pos f.slope f.offset hp) (fun _ h => ne_of_gt h)
  · have hn : 0 < -f.slope := by omega
    exact eventually_mono (line_pos (-f.slope) (-f.offset) hn) (fun a h => by
      dsimp [Line.eval]; nlinarith)

def Constraint.along (q : Constraint) (f : Line) : Line :=
  if q.positive then ⟨f.slope+q.drift, f.offset+q.offset⟩
  else ⟨-f.slope+q.drift, -f.offset+q.offset⟩

@[simp] theorem along_eval (q : Constraint) (f : Line) (a : ℕ) :
    (q.along f).eval a = q.rank a (f.eval a) := by
  cases h : q.positive <;> simp [Constraint.along, Constraint.rank, Line.eval, h] <;> ring

/-- Integer-affine ranks meet the moving midpoint only finitely often. -/
theorem avoid_midpoint (q : Constraint) (f : Line) : Eventually (fun a =>
    2*q.rank a (f.eval a) ≠ (a : ℤ)+q.widthOffset-1) := by
  let d : Line := ⟨2*(q.along f).slope-1, 2*(q.along f).offset-q.widthOffset+1⟩
  have hd : d.slope ≠ 0 := by dsimp [d]; omega
  apply eventually_mono (line_ne_zero d hd)
  intro a ha he
  apply ha
  have he' : 2*(q.along f).eval a = (a : ℤ)+q.widthOffset-1 := by simpa using he
  dsimp [d, Line.eval] at *
  nlinarith

theorem avoid_all_midpoints (qs : List Constraint) (f : Line) : Eventually (fun a =>
    ∀ q ∈ qs, q.excludeMidpoint = true →
      2*q.rank a (f.eval a) ≠ (a : ℤ)+q.widthOffset-1) := by
  induction qs with
  | nil => exact ⟨0, by simp⟩
  | cons q qs ih =>
    apply eventually_mono (eventually_and (avoid_midpoint q f) ih)
    intro a ⟨hq, hqs⟩ p hp _
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hq
    · exact hqs p hp (by assumption)

theorem root_slope (b : ℤ) (f : Line)
    (h : Eventually (fun a => 0 ≤ f.eval a ∧ f.eval a ≤ (a : ℤ)+b-1)) :
    f.slope = 0 ∨ f.slope = 1 := by
  have hl := (line_nonnegative_iff f).mp (eventually_mono h (fun _ hh => hh.1))
  let g : Line := ⟨1-f.slope, b-1-f.offset⟩
  have hu : Eventually (fun a => 0 ≤ g.eval a) := by
    apply eventually_mono h
    intro a hh
    dsimp [g, Line.eval] at *
    nlinarith [hh.2]
  have hg := (line_nonnegative_iff g).mp hu
  dsimp [Line.Nonnegative, g] at hl hg
  omega

/-- Exact eventual decision: the lower envelope is an affine witness, or no root works. -/
theorem eventual_decision (b : ℤ) (qs : List Constraint) :
    ((lowerEnvelope qs).slope = 0 ∨ (lowerEnvelope qs).slope = 1) ∧
      Eventually (fun a => Valid b qs a ((lowerEnvelope qs).eval a)) ∨
    Eventually (fun a => ¬∃ R, Valid b qs a R) := by
  let l := lowerEnvelope qs
  let u := upperEnvelope b qs
  rcases line_sign (u.sub l) with ⟨_, hd⟩ | ⟨_, hd⟩
  · have hr : Eventually (fun a => InRange b qs a (l.eval a)) := by
      apply eventually_mono (eventually_and (envelope_interval b qs) hd)
      intro a ⟨hi, hd⟩
      apply (hi (l.eval a)).mpr
      simp only [sub_eval] at hd
      dsimp [l, u] at hd
      exact ⟨le_rfl, by dsimp [l]; omega⟩
    exact Or.inl ⟨root_slope b l (eventually_mono hr (fun _ h => h.1)),
      eventually_and hr (avoid_all_midpoints qs l)⟩
  · apply Or.inr
    apply eventually_mono (eventually_and (envelope_interval b qs) hd)
    intro a ⟨hi, hd⟩ ⟨R, hR⟩
    have hh := (hi R).mp hR.1
    simp only [sub_eval] at hd
    dsimp [l, u] at hd
    omega

/-- A finite system is eventually feasible exactly when one of the two boundary slopes works. -/
theorem eventual_feasible_iff_boundary (b : ℤ) (qs : List Constraint) :
    Eventually (fun a => ∃ R, Valid b qs a R) ↔
      ∃ t c : ℤ, (t = 0 ∨ t = 1) ∧
        Eventually (fun a => Valid b qs a (t*(a : ℤ)+c)) := by
  constructor
  · intro h
    rcases eventual_decision b qs with ⟨hs, hw⟩ | hn
    · exact ⟨(lowerEnvelope qs).slope, (lowerEnvelope qs).offset, hs, hw⟩
    · exfalso
      apply eventually_not_false
      exact eventually_mono (eventually_and h hn) (fun _ hh => hh.2 hh.1)
  · rintro ⟨t, c, _, h⟩
    exact eventually_mono h (fun _ hh => ⟨_, hh⟩)

theorem eventually_all_or_none (b : ℤ) (qs : List Constraint) :
    Eventually (fun a => ∃ R, Valid b qs a R) ∨
    Eventually (fun a => ¬∃ R, Valid b qs a R) := by
  rcases eventual_decision b qs with ⟨_, h⟩ | h
  · exact Or.inl (eventually_mono h (fun _ hh => ⟨_, hh⟩))
  · exact Or.inr h

def Constraint.ofSign (s h c b : ℤ) (exclude : Bool) : Constraint :=
  ⟨decide (s = 1), h, c, b, exclude⟩

theorem ofSign_rank (s h c b : ℤ) (exclude : Bool) (hs : s = 1 ∨ s = -1)
    (a : ℕ) (R : ℤ) :
    (Constraint.ofSign s h c b exclude).rank a R = s*R+h*(a : ℤ)+c := by
  rcases hs with rfl | rfl <;> simp [Constraint.ofSign, Constraint.rank]

/-- The explicit finite test involves only integer arithmetic on the envelope coefficients. -/
theorem eventual_feasible_iff_gap (b : ℤ) (qs : List Constraint) :
    Eventually (fun a => ∃ R, Valid b qs a R) ↔
      ((upperEnvelope b qs).sub (lowerEnvelope qs)).Nonnegative := by
  constructor
  · intro h
    apply (line_nonnegative_iff _).mp
    apply eventually_mono (eventually_and (envelope_interval b qs) h)
    intro a ⟨hi, R, hR⟩
    have hh := (hi R).mp hR.1
    simp only [sub_eval]
    omega
  · intro h
    have hd := (line_nonnegative_iff _).mpr h
    have hr : Eventually (fun a => InRange b qs a ((lowerEnvelope qs).eval a)) := by
      apply eventually_mono (eventually_and (envelope_interval b qs) hd)
      intro a ⟨hi, hd⟩
      apply (hi _).mpr
      simp only [sub_eval] at hd
      exact ⟨le_rfl, by omega⟩
    exact eventually_mono (eventually_and hr (avoid_all_midpoints qs (lowerEnvelope qs)))
      (fun _ hh => ⟨_, hh⟩)

/-- Coefficient criterion for one eventual rank interval, with no asymptotic assumptions. -/
theorem eventual_range_iff (b : ℤ) (f : Line) :
    Eventually (fun a => 0 ≤ f.eval a ∧ f.eval a ≤ (a : ℤ)+b-1) ↔
      (f.slope = 0 ∧ 0 ≤ f.offset) ∨ (f.slope = 1 ∧ f.offset ≤ b-1) := by
  let g : Line := ⟨1-f.slope, b-1-f.offset⟩
  have he : ∀ a, (0 ≤ f.eval a ∧ f.eval a ≤ (a : ℤ)+b-1) ↔
      (0 ≤ f.eval a ∧ 0 ≤ g.eval a) := by
    intro a
    dsimp [g, Line.eval]
    constructor <;> intro h <;> constructor <;> nlinarith [h.1, h.2]
  constructor
  · intro h
    have hs := root_slope b f h
    have hl := (line_nonnegative_iff f).mp (eventually_mono h (fun _ hh => hh.1))
    have hu := (line_nonnegative_iff g).mp
      (eventually_mono h (fun a hh => ((he a).mp hh).2))
    dsimp [Line.Nonnegative, g] at hl hu
    omega
  · intro h
    have hl : f.Nonnegative := by dsimp [Line.Nonnegative]; omega
    have hu : g.Nonnegative := by dsimp [Line.Nonnegative, g]; omega
    apply eventually_mono (eventually_and ((line_nonnegative_iff f).mpr hl)
      ((line_nonnegative_iff g).mpr hu))
    intro a hh
    exact (he a).mpr hh

theorem eventually_forall_list {α : Type*} (xs : List α) (P : α → ℕ → Prop) :
    Eventually (fun a => ∀ x ∈ xs, P x a) ↔ ∀ x ∈ xs, Eventually (P x) := by
  constructor
  · intro h x hx
    exact eventually_mono h (fun _ hh => hh x hx)
  · intro h
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons x xs ih =>
      have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      apply eventually_mono (eventually_and (h x (List.mem_cons_self)) ht)
      intro a ⟨hx, ht⟩ y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact ht y hy

def CoefficientsInRange (b : ℤ) (f : Line) : Prop :=
  (f.slope = 0 ∧ 0 ≤ f.offset) ∨ (f.slope = 1 ∧ f.offset ≤ b-1)

/-- The two boundary tests reduce to exact integer conditions on every propagated form. -/
theorem eventual_valid_iff_coefficients (b : ℤ) (qs : List Constraint) (f : Line) :
    Eventually (fun a => Valid b qs a (f.eval a)) ↔
      CoefficientsInRange b f ∧ ∀ q ∈ qs, CoefficientsInRange q.widthOffset (q.along f) := by
  constructor
  · intro h
    constructor
    · exact (eventual_range_iff b f).mp (eventually_mono h (fun _ hh => hh.1.1))
    · intro q hq
      apply (eventual_range_iff q.widthOffset (q.along f)).mp
      apply eventually_mono h
      intro a hh
      simpa only [along_eval] using hh.1.2 q hq
  · rintro ⟨hf, hqs⟩
    have hr := (eventual_range_iff b f).mpr hf
    have hq : Eventually (fun a => ∀ q ∈ qs, q.InRange a (f.eval a)) := by
      apply (eventually_forall_list qs _).mpr
      intro q hq
      have hh := (eventual_range_iff q.widthOffset (q.along f)).mpr (hqs q hq)
      simpa only [along_eval] using hh
    exact eventually_and (eventually_and hr hq) (avoid_all_midpoints qs f)

/-- A finite union of eventual yes/no systems is itself eventually yes or no. -/
theorem eventually_finite_union {α : Type*} (xs : List α) (P : α → ℕ → Prop)
    (h : ∀ x ∈ xs, Eventually (P x) ∨ Eventually (fun a => ¬P x a)) :
    Eventually (fun a => ∃ x ∈ xs, P x a) ∨
      Eventually (fun a => ¬∃ x ∈ xs, P x a) := by
  induction xs with
  | nil => exact Or.inr ⟨0, by simp⟩
  | cons x xs ih =>
    rcases h x List.mem_cons_self with hx | hx
    · exact Or.inl (eventually_mono hx (fun _ hh => ⟨x, List.mem_cons_self, hh⟩))
    rcases ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) with ht | ht
    · apply Or.inl
      apply eventually_mono ht
      rintro a ⟨y, hy, hh⟩
      exact ⟨y, List.mem_cons_of_mem _ hy, hh⟩
    · apply Or.inr
      apply eventually_mono (eventually_and hx ht)
      rintro a ⟨hx, ht⟩ ⟨y, hy, hh⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx hh
      · exact ht ⟨y, hy, hh⟩

theorem finite_systems_all_or_none (systems : List (ℤ × List Constraint)) :
    Eventually (fun a => ∃ S ∈ systems, ∃ R, Valid S.1 S.2 a R) ∨
    Eventually (fun a => ¬∃ S ∈ systems, ∃ R, Valid S.1 S.2 a R) :=
  eventually_finite_union systems _ (fun S _ => eventually_all_or_none S.1 S.2)

/-- Complete two-slope, integer-half-line certificate for eventual feasibility. -/
theorem eventual_feasible_iff_two_slope_test (b : ℤ) (qs : List Constraint) :
    Eventually (fun a => ∃ R, Valid b qs a R) ↔
      ∃ t c : ℤ, (t = 0 ∨ t = 1) ∧ CoefficientsInRange b ⟨t, c⟩ ∧
        ∀ q ∈ qs, CoefficientsInRange q.widthOffset (q.along ⟨t, c⟩) := by
  rw [eventual_feasible_iff_boundary]
  constructor
  · rintro ⟨t, c, ht, h⟩
    exact ⟨t, c, ht, (eventual_valid_iff_coefficients b qs ⟨t, c⟩).mp h⟩
  · rintro ⟨t, c, ht, h⟩
    exact ⟨t, c, ht, (eventual_valid_iff_coefficients b qs ⟨t, c⟩).mpr h⟩

/-- Arbitrarily large feasible parameters already force eventual feasibility. -/
theorem cofinal_feasible_iff (b : ℤ) (qs : List Constraint) :
    (∀ N : ℕ, ∃ a, N ≤ a ∧ ∃ R, Valid b qs a R) ↔
      Eventually (fun a => ∃ R, Valid b qs a R) := by
  constructor
  · intro h
    rcases eventually_all_or_none b qs with hy | ⟨N, hN⟩
    · exact hy
    · obtain ⟨a, ha, hR⟩ := h N
      exact False.elim (hN a ha hR)
  · rintro ⟨M, hM⟩ N
    exact ⟨max M N, le_max_right _ _, hM _ (le_max_left _ _)⟩

end ExactPath.PathPacketBoundary
