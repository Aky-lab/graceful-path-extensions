import ExactPath.BlockJoin
import ExactPath.IntervalPalette

namespace ExactPath

open IntervalPalette

/-- The complete palette on the three literal edge classes of an interval join. -/
def intervalTagLength {n m : ℕ} (crossing : ℕ → Bool) (bridge : ℕ) :
    Fin n ⊕ Option (Fin m) → ℕ
  | .inl i => i.val + 1
  | .inr none => bridge
  | .inr (some j) => shift (n+1) crossing (j.val+1)

/-- Collision-freeness of the full palette is equivalent to the exact prefix criterion
and placement of the new bridge at the unique vacant length. -/
theorem intervalTagLength_injective_iff {n m D : ℕ} (crossing : ℕ → Bool)
    (hD : 1 ≤ D) (hDN : D ≤ n+m+1) :
    Function.Injective (@intervalTagLength n m crossing D) ↔
      ∃ t, t*(n+1) ≤ m ∧
        (∀ d, 1 ≤ d → d ≤ m → (crossing d = false ↔ InPrefix (n+1) t d)) ∧
        D = (t+1)*(n+1) := by
  constructor
  · intro hi
    have hl : ∀ d, 1 ≤ d → d ≤ m → n+1 ≤ shift (n+1) crossing d := by
      intro d hd hdm
      have hpos : 1 ≤ shift (n+1) crossing d := by unfold shift; split <;> omega
      by_contra hnot
      let a : Fin n := ⟨shift (n+1) crossing d - 1, by omega⟩
      let b : Fin m := ⟨d-1, by omega⟩
      have hcoll : intervalTagLength (n:=n) (m:=m) crossing D (.inl a) =
          intervalTagLength (n:=n) (m:=m) crossing D (.inr (some b)) := by
        dsimp [intervalTagLength, a, b]
        rw [Nat.sub_add_cancel hd]
        omega
      have := hi hcoll
      cases this
    have ho : ∀ d, 1 ≤ d → d ≤ m → ∀ e, 1 ≤ e → e ≤ m →
        shift (n+1) crossing d = shift (n+1) crossing e → d = e := by
      intro d hd hdm e he hem hde
      let a : Fin m := ⟨d-1, by omega⟩
      let b : Fin m := ⟨e-1, by omega⟩
      have hcoll : intervalTagLength (n:=n) (m:=m) crossing D (.inr (some a)) =
          intervalTagLength (n:=n) (m:=m) crossing D (.inr (some b)) := by
        simpa [intervalTagLength, a, b, Nat.sub_add_cancel hd, Nat.sub_add_cancel he] using hde
      have hh : a = b := by simpa using hi hcoll
      have hv := congrArg Fin.val hh
      dsimp [a, b] at hv
      omega
    obtain ⟨t, ht, hp⟩ := noncrossing_prefix (n+1) m crossing (by omega) hl ho
    refine ⟨t, ht, hp, ?_⟩
    have hDlow : n+1 ≤ D := by
      by_contra hnot
      let a : Fin n := ⟨D-1, by omega⟩
      have hcoll : intervalTagLength (n:=n) (m:=m) crossing D (.inl a) =
          intervalTagLength (n:=n) (m:=m) crossing D (.inr none) := by
        dsimp [intervalTagLength, a]
        omega
      have := hi hcoll
      cases this
    by_contra hmiss
    have himg : D ∈ (Finset.Icc 1 m).image (shift (n+1) crossing) := by
      rw [image_shift (n+1) m t crossing (by omega) ht hp]
      apply Finset.mem_erase.mpr
      exact ⟨hmiss, Finset.mem_Icc.mpr ⟨hDlow, by omega⟩⟩
    obtain ⟨d, hd, hde⟩ := Finset.mem_image.mp himg
    obtain ⟨hd, hdm⟩ := Finset.mem_Icc.mp hd
    let a : Fin m := ⟨d-1, by omega⟩
    have hcoll : intervalTagLength (n:=n) (m:=m) crossing D (.inr (some a)) =
        intervalTagLength (n:=n) (m:=m) crossing D (.inr none) := by
      simpa [intervalTagLength, a, Nat.sub_add_cancel hd] using hde
    have := hi hcoll
    simp at this
  · rintro ⟨t, ht, hp, rfl⟩
    have hl (d : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) :=
      shift_lower_of_prefix (n+1) m t crossing hp hd hdm
    have hm : n+1 ≤ (t+1)*(n+1) := by nlinarith
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        apply congrArg Sum.inl
        apply Fin.ext
        dsimp [intervalTagLength] at hab
        omega
      | inr b =>
        cases b with
        | none => dsimp [intervalTagLength] at hab; have := a.isLt; omega
        | some b =>
          have := hl (b.val+1) (by omega) (by have := b.isLt; omega)
          have := a.isLt
          dsimp [intervalTagLength] at hab
          omega
    | inr a =>
      cases b with
      | inl b =>
        cases a with
        | none => dsimp [intervalTagLength] at hab; have := b.isLt; omega
        | some a =>
          have := hl (a.val+1) (by omega) (by have := a.isLt; omega)
          have := b.isLt
          dsimp [intervalTagLength] at hab
          omega
      | inr b =>
        cases a with
        | none =>
          cases b with
          | none => rfl
          | some b =>
            have hne := shift_ne_missing (n+1) m t crossing (by omega) hp
              (d := b.val+1) (by omega) (by have := b.isLt; omega)
            exact False.elim (hne hab.symm)
        | some a =>
          cases b with
          | none =>
            have hne := shift_ne_missing (n+1) m t crossing (by omega) hp
              (d := a.val+1) (by omega) (by have := a.isLt; omega)
            exact False.elim (hne hab)
          | some b =>
            have hv := shift_injective_of_prefix (n+1) m t crossing hp
              (d := a.val+1) (e := b.val+1) (by omega) (by have := a.isLt; omega)
              (by omega) (by have := b.isLt; omega) hab
            apply congrArg (fun x => Sum.inr (some x))
            apply Fin.ext
            omega

end ExactPath
