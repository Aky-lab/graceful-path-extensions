import ExactPath.NestedPacketRank

namespace ExactPath.NestedPacketPalette

open scoped BigOperators

abbrev innerOrder {h : ℕ} (n : Fin (h + 1) → ℕ) (i : Fin (h + 1)) :=
  NestedPacket.innerOrder n i

 theorem inner_step {h : ℕ} (n : Fin (h + 1) → ℕ)
    {i j : Fin (h + 1)} (hij : i < j) : innerOrder n j + n j ≤ innerOrder n i := by
  classical
  have H : insert j (Finset.univ.filter (fun k : Fin (h+1) => j < k)) ⊆
      Finset.univ.filter (fun k : Fin (h+1) => i < k) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hk
    · exact hij
    · exact lt_trans hij hk
  have := Finset.sum_le_sum_of_subset H (f := n)
  simpa [innerOrder, NestedPacket.innerOrder, Finset.sum_insert, Nat.add_comm] using this

 theorem inner_mono {h : ℕ} (n : Fin (h + 1) → ℕ)
    {i j : Fin (h + 1)} (hij : i ≤ j) : innerOrder n j ≤ innerOrder n i := by
  rcases lt_or_eq_of_le hij with h | rfl
  · exact le_trans (Nat.le_add_right _ _) (inner_step n h)
  · rfl

 theorem inner_positive {h : ℕ} (n : Fin (h + 1) → ℕ) (hn : ∀ i, 1 ≤ n i)
    (t : Fin h) : 1 ≤ innerOrder n t.castSucc := by
  have := inner_step n (i := t.castSucc) (j := t.succ) (by simp)
  have := hn t.succ
  omega

 def paletteMap {h : ℕ} (n : Fin (h + 1) → ℕ) (hn : ∀ i, 1 ≤ n i) :
    ((Σ i, Fin (n i - 1)) ⊕ Fin h) → Fin ((∑ i, n i) - 1)
  | .inl ⟨i, c⟩ => ⟨innerOrder n i + c.val, by
      have := NestedPacket.total_partition n i
      have := c.isLt
      change _ < _
      dsimp only [innerOrder] at *
      omega⟩
  | .inr t => ⟨innerOrder n t.castSucc - 1, by
      have := NestedPacket.total_partition n t.castSucc
      have := hn t.castSucc
      have := inner_positive n hn t
      dsimp only [innerOrder] at *
      omega⟩

 theorem paletteMap_injective {h : ℕ} (n : Fin (h + 1) → ℕ) (hn : ∀ i, 1 ≤ n i) :
    Function.Injective (paletteMap n hn) := by
  intro x y he
  have hv := congrArg Fin.val he
  cases x with
  | inl x =>
    rcases x with ⟨i, c⟩
    cases y with
    | inl y =>
      rcases y with ⟨j, d⟩
      simp only [paletteMap] at hv
      have hi := c.isLt
      have hj := d.isLt
      have hij : i = j := by
        rcases lt_trichotomy i j with h | h | h
        · have := inner_step n h; omega
        · exact h
        · have := inner_step n h; omega
      subst j
      have : c = d := Fin.ext (by omega)
      subst d
      rfl
    | inr t =>
      simp only [paletteMap] at hv
      have hi := c.isLt
      have hp := inner_positive n hn t
      rcases le_or_gt i t.castSucc with h | h
      · have := inner_mono n h; omega
      · have := inner_step n h; omega
  | inr t =>
    cases y with
    | inl y =>
      rcases y with ⟨i, c⟩
      simp only [paletteMap] at hv
      have hi := c.isLt
      have hp := inner_positive n hn t
      rcases le_or_gt i t.castSucc with h | h
      · have := inner_mono n h; omega
      · have := inner_step n h; omega
    | inr s =>
      simp only [paletteMap] at hv
      have ht := inner_positive n hn t
      have hs := inner_positive n hn s
      have hts : t = s := by
        rcases lt_trichotomy t.castSucc s.castSucc with hlt | heq | hgt
        · have := inner_step n hlt; have := hn s.castSucc; omega
        · exact Fin.ext (congrArg (fun x : Fin (h + 1) => x.val) heq)
        · have := inner_step n hgt; have := hn t.castSucc; omega
      subst s
      rfl

 theorem palette_card {h : ℕ} (n : Fin (h + 1) → ℕ) (hn : ∀ i, 1 ≤ n i) :
    Fintype.card ((Σ i, Fin (n i - 1)) ⊕ Fin h) = Fintype.card (Fin ((∑ i, n i) - 1)) := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  have H : (∑ i, (n i - 1)) + (h + 1) = ∑ i, n i := by
    calc
      _ = ∑ i, ((n i - 1) + 1) := by simp [Finset.sum_add_distrib]
      _ = ∑ i, n i := Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hn i))
  omega

/-- Explicit internal and boundary colors exhaust the palette without collision. -/
noncomputable def paletteEquiv {h : ℕ} (n : Fin (h + 1) → ℕ) (hn : ∀ i, 1 ≤ n i) :
    ((Σ i, Fin (n i - 1)) ⊕ Fin h) ≃ Fin ((∑ i, n i) - 1) :=
  Equiv.ofBijective (paletteMap n hn)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨paletteMap_injective n hn, palette_card n hn⟩)

@[simp] theorem paletteEquiv_internal {h : ℕ} (n : Fin (h + 1) → ℕ)
    (hn : ∀ i, 1 ≤ n i) (i : Fin (h + 1)) (c : Fin (n i - 1)) :
    (paletteEquiv n hn (.inl ⟨i, c⟩)).val = innerOrder n i + c.val := rfl

@[simp] theorem paletteEquiv_vacancy {h : ℕ} (n : Fin (h + 1) → ℕ)
    (hn : ∀ i, 1 ≤ n i) (t : Fin h) :
    (paletteEquiv n hn (.inr t)).val = innerOrder n t.castSucc - 1 := rfl

 theorem vacancy_suffix {h : ℕ} (n : Fin (h + 1) → ℕ) (t : Fin h) :
    innerOrder n t.castSucc = ∑ j ∈ Finset.univ.filter (fun j : Fin (h+1) => t.val + 1 ≤ j.val), n j := by
  unfold innerOrder NestedPacket.innerOrder
  congr 1

end ExactPath.NestedPacketPalette
