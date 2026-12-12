import ExactPath.DiscrepancyBoundary

/-! Explicit arithmetic behind the source's absolute coefficient 80. -/
namespace ExactPath.StarConnector

/-- The bound is independent of the number of peripheral components. -/
def additiveBound (c : ℕ) : ℕ := 260*c+120

/-- The natural ceiling and all seed losses fit the source's width budget. -/
theorem width_budget (L D b c : ℕ) (Δ w : ℝ)
    (hΔ : 0≤Δ) (hspread : Δ≤((D:ℝ)+2*b)/2) (hbc : b≤c)
    (hL : 80*D+additiveBound c≤L) (hw : (L:ℝ)/2≤w) :
    6*(Discrepancy.boundaryAllowance Δ c:ℝ)+25*c+30≤w := by
  have hceil := Nat.ceil_lt_add_one (show (0:ℝ)≤13*Δ+3*c+1 by positivity)
  change (Discrepancy.boundaryAllowance Δ c:ℝ)<13*Δ+3*c+1+1 at hceil
  have hbc' : (b:ℝ)≤c := by exact_mod_cast hbc
  have hL' : (80:ℝ)*D+(260*c+120)≤L := by
    exact_mod_cast hL
  nlinarith

/-- With this choice the distinguished connector's half-length exceeds `3*s`
even after both seed orders are removed. -/
theorem distinguished_room (E c w : ℕ) (h : 6*E+25*c+30≤w) :
    3*(E+3*c+3)<w-c := by omega

/-- Peripheral band widths satisfy the stronger room inequality used in the
exact prescribed-port construction. -/
theorem peripheral_room (E c : ℕ) (w : ℝ) (W : ℕ)
    (h : 6*(E:ℝ)+25*c+30≤w) (hW : w-(c:ℝ)/2≤W) :
    4*E+9*c+8≤W := by
  have hh : (4:ℝ)*E+9*c+8≤W := by linarith
  exact_mod_cast hh

/-- The prescribed margin can be reached by two positive even tail segments. -/
theorem port_room (E c ρ x A W : ℕ)
    (hρlo : 2*c+3≤ρ) (hρhi : ρ≤2*E+4*c+3)
    (hA : A≤c) (hx : x<A) (hW : 4*E+9*c+8≤W) :
    A≤ρ ∧ 2*ρ+x+1<W := by omega

/-- The actual piece orders after all stubs are reabsorbed lie in a common
interval whose width does not grow with the number of components. -/
theorem piece_width_bounds (L D b l v : ℕ)
    (hl : L≤l) (hu : l≤L+D) (hv : 1≤v) (hvb : v≤2*b) :
    (L:ℝ)/2≤((v+l-1:ℕ):ℝ)/2 ∧
      ((v+l-1:ℕ):ℝ)/2≤((L:ℝ)+D+2*b)/2 := by
  have h₁ : L≤v+l-1 := by omega
  have h₂ : v+l-1≤L+D+2*b := by omega
  have h₁' : (L:ℝ)≤(v+l-1:ℕ) := by exact_mod_cast h₁
  have h₂' : ((v+l-1:ℕ):ℝ)≤(L:ℝ)+D+2*b := by exact_mod_cast h₂
  constructor <;> linarith

/-- Even tail additions preserve the seed's class error. -/
theorem seed_class_error (n A t c : ℕ) (hA : A≤n+1) (hc : n+1≤c) :
    |((A+t:ℕ):ℝ)-((n+2*t+1:ℕ):ℝ)/2|≤(c:ℝ)/2 := by
  push_cast
  have hA' : (A:ℝ)≤n+1 := by exact_mod_cast hA
  have hc' : (n:ℝ)+1≤c := by exact_mod_cast hc
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) A]

/-- The two-seed distinguished piece has at most `c` left-band error. -/
theorem distinguished_class_error (n m a b w c : ℕ)
    (ha : a≤n+1) (hb : b≤m+1) (hn : n+1≤c) (hm : m+1≤c) :
    |(((n+1-a)+b+w:ℕ):ℝ)-((n+m+2*w+2:ℕ):ℝ)/2|≤c := by
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub ha]
  push_cast
  have ha' : (a:ℝ)≤n+1 := by exact_mod_cast ha
  have hb' : (b:ℝ)≤m+1 := by exact_mod_cast hb
  have hn' : (n:ℝ)+1≤c := by exact_mod_cast hn
  have hm' : (m:ℝ)+1≤c := by exact_mod_cast hm
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b]

/-- The signed difference of the two prepared class widths is small before
any ordering or side choice is made. -/
theorem prepared_class_difference (n A t c : ℕ) (hA : A≤n+1) (hc : n+1≤c) :
    |(((A+t:ℕ):ℝ)-((n+1-A+t:ℕ):ℝ))/2|≤(c:ℝ)/2 := by
  rw [Nat.cast_add (n+1-A) t,Nat.cast_sub hA]
  push_cast
  have hA' : (A:ℝ)≤n+1 := by exact_mod_cast hA
  have hc' : (n:ℝ)+1≤c := by exact_mod_cast hc
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) A]

end ExactPath.StarConnector
