import ExactPath.SimultaneousApproximation

/-! The bounded-denominator pigeonhole step of the finite comparable-ratio
reduction. This is separate from unbounded simultaneous approximation. -/
namespace ExactPath

noncomputable def fractionBin (H : ℕ) (hH : 0<H) (x : ℝ) : Fin H :=
  ⟨⌊(H:ℝ)*Int.fract x⌋₊, (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg H) (Int.fract_nonneg x))).mpr (by
    have hh : (0:ℝ)<H := by exact_mod_cast hH
    nlinarith [Int.fract_lt_one x])⟩

theorem fractionBin_error (H : ℕ) (hH : 0<H) (x y : ℝ)
    (he : fractionBin H hH x=fractionBin H hH y) :
    |Int.fract x-Int.fract y|<1/(H:ℝ) := by
  have hh : (0:ℝ)<H := by exact_mod_cast hH
  have hxy : ⌊(H:ℝ)*Int.fract x⌋₊=⌊(H:ℝ)*Int.fract y⌋₊ := congrArg Fin.val he
  have hxlo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg H) (Int.fract_nonneg x))
  have hylo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg H) (Int.fract_nonneg y))
  have hxhi := Nat.lt_floor_add_one ((H:ℝ)*Int.fract x)
  have hyhi := Nat.lt_floor_add_one ((H:ℝ)*Int.fract y)
  rw [hxy] at hxlo hxhi
  have h₁ : Int.fract x-Int.fract y<1/(H:ℝ) :=
    (lt_div_iff₀ hh).mpr (by nlinarith)
  have h₂ : Int.fract y-Int.fract x<1/(H:ℝ) :=
    (lt_div_iff₀ hh).mpr (by nlinarith)
  rw [abs_lt]
  exact ⟨by linarith,h₁⟩

/-- Explicit denominator window from a finite grid pigeonhole argument.
Dimension is the number of coordinates actually approximated. -/
theorem exists_bounded_simultaneous_int_approximation {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (H K₀ : ℕ) (hH : 0<H) (hK : 0<K₀) :
    ∃ K : ℕ, K₀≤K ∧ K≤K₀*H^(Fintype.card ι) ∧ ∃ z : ι → ℤ,
      (∀ i, |(z i:ℝ)-(K:ℝ)*v i|<1/(H:ℝ)) ∧
      (∀ i j,v i=v j→z i=z j) := by
  classical
  let bins : Fin (H^(Fintype.card ι)+1) → (ι → Fin H) :=
    fun j i => fractionBin H hH ((j.val:ℝ)*K₀*v i)
  have hn : ¬Function.Injective bins := by
    intro hinj
    have hc := Fintype.card_le_of_injective bins hinj
    simp only [Fintype.card_fin,Fintype.card_fun] at hc
    omega
  obtain ⟨a,b,he,hab⟩ := Function.not_injective_iff.mp hn
  have hav : a.val≠b.val := by intro hh; apply hab; exact Fin.ext hh
  have pair : ∃ a b : Fin (H^(Fintype.card ι)+1), a.val<b.val ∧ bins a=bins b := by
    rcases lt_or_gt_of_ne hav with hh|hh
    · exact ⟨a,b,hh,he⟩
    · exact ⟨b,a,hh,he.symm⟩
  obtain ⟨a,b,hab,he⟩ := pair
  let K := (b.val-a.val)*K₀
  have hklo : K₀≤K := by
    have hh := Nat.mul_le_mul_right K₀ (show 1≤b.val-a.val by omega)
    simpa only [Nat.one_mul] using hh
  have hkhi : K≤K₀*H^(Fintype.card ι) := by
    have hb := b.isLt
    have hh := Nat.mul_le_mul_right K₀ (show b.val-a.val≤H^(Fintype.card ι) by omega)
    simpa only [K,Nat.mul_comm] using hh
  refine ⟨K,hklo,hkhi,fun i => ⌊(b.val:ℝ)*K₀*v i⌋-⌊(a.val:ℝ)*K₀*v i⌋,?_,?_⟩
  · intro i
    have hh := fractionBin_error H hH ((b.val:ℝ)*K₀*v i) ((a.val:ℝ)*K₀*v i)
      (congrFun he i).symm
    have hEq : ((⌊(b.val:ℝ)*K₀*v i⌋-⌊(a.val:ℝ)*K₀*v i⌋:ℤ):ℝ)-(K:ℝ)*v i=
        -(Int.fract ((b.val:ℝ)*K₀*v i)-Int.fract ((a.val:ℝ)*K₀*v i)) := by
      dsimp [K]
      rw [Int.cast_sub,Nat.cast_mul,Nat.cast_sub hab.le]
      simp only [Int.fract]
      ring
    rw [hEq,abs_neg]
    exact hh
  · intro i j hij
    simp only [hij]

end ExactPath
