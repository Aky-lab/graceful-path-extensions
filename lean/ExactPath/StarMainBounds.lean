import ExactPath.StarConnectorBounds

namespace ExactPath.StarConnector

noncomputable def errorBudget (D b c : ℕ) : ℕ :=
  Discrepancy.boundaryAllowance (((D:ℝ)+2*b)/2) c

/-- The displayed source bound pays for all integer-ceiling and seed losses. -/
theorem source_budgets (L D b c : ℕ) (hbc : b≤c)
    (hL : 80*D+additiveBound c≤L) :
    2*c≤L ∧ 12*errorBudget D b c+50*c+60≤L := by
  constructor
  · unfold additiveBound at hL
    omega
  · have h := width_budget L D b c (((D:ℝ)+2*b)/2) ((L:ℝ)/2)
      (by positivity) le_rfl hbc hL le_rfl
    change 6*(errorBudget D b c:ℝ)+25*c+30≤(L:ℝ)/2 at h
    have hh : (12:ℝ)*errorBudget D b c+50*c+60≤L := by linarith
    exact_mod_cast hh

/-- The marked class in an extended seed has sufficient room. The order
identity is the only input connecting the original connector to its seed. -/
theorem marked_class_room (L D b c n A t v l : ℕ)
    (hbc : b≤c) (hL : 80*D+additiveBound c≤L)
    (hll : L≤l) (hv : 1≤v) (hA : A≤n+1) (hn : n+1≤c)
    (heq : n+2*t+1=v+l-1) :
    4*errorBudget D b c+9*c+8≤A+t := by
  have hbudget := (source_budgets L D b c hbc hL).2
  have herr := seed_class_error n A t c hA hn
  have hminor : (L:ℝ)/2≤((n+2*t+1:ℕ):ℝ)/2 := by
    have hh : L≤n+2*t+1 := by omega
    exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mpr
      (by exact_mod_cast hh)
  have hb : 6*(errorBudget D b c:ℝ)+25*c+30≤((n+2*t+1:ℕ):ℝ)/2 := by
    have hh : (12:ℝ)*errorBudget D b c+50*c+60≤L := by exact_mod_cast hbudget
    linarith
  have hm := (abs_le.mp herr).1
  exact peripheral_room (errorBudget D b c) c (((n+2*t+1:ℕ):ℝ)/2) (A+t) hb (by linarith)

end ExactPath.StarConnector
