import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Numerical subsequence extraction for fixed finite subdivision site sets.
No graph realization or labeling existence is asserted here. -/
namespace ExactPath.SubdivisionSubsequence
open Filter

/-- All finite decorations can be stabilized on a strict subsequence.
Decorations may bundle residues, parity, and pairwise coordinate comparisons. -/
theorem finite_decoration_subsequence {C : Type*} [Finite C] (c : ℕ → C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a, ∀ n, c (φ n) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber c
  have hs : (c ⁻¹' {a}).Infinite := Set.infinite_coe_iff.mp ha
  obtain ⟨φ, hφ, hc⟩ := Nat.exists_strictMono_subsequence (P := fun n => c n = a)
    (fun N => by obtain ⟨n, hn, hN⟩ := hs.exists_gt N; exact ⟨n, hN, hn⟩)
  exact ⟨φ, hφ, a, hc⟩

/-- Dickson's lemma gives a coordinatewise monotone strict subsequence. -/
theorem monotone_coordinates {I : Type*} [Finite I] (x : ℕ → I → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, Monotone (fun n => x (φ n) i) := by
  obtain ⟨φ, hφ⟩ := (wellQuasiOrdered_le (α := I → ℕ)).exists_monotone_subseq x
  exact ⟨φ, φ.strictMono, fun i m n h => hφ m n h i⟩

/-- A bounded monotone natural sequence is eventually exactly constant. -/
theorem bounded_monotone_stabilizes {f : ℕ → ℕ} (hf : Monotone f) (b : ℕ)
    (hb : ∀ n, f n ≤ b) : ∃ N, ∀ n, N ≤ n → f n = f N := by
  induction b with
  | zero => exact ⟨0, fun n _ => by have := hb n; have := hb 0; omega⟩
  | succ b ih =>
    by_cases h : ∃ N, f N = b + 1
    · obtain ⟨N, hN⟩ := h
      exact ⟨N, fun n hn => le_antisymm (by simpa [hN] using hb n) (hf hn)⟩
    · exact ih (fun n => by have := hb n; have : f n ≠ b + 1 := fun hn => h ⟨n, hn⟩; omega)

/-- The scalar bounded/divergent dichotomy, with an exact stabilization threshold. -/
theorem monotone_stabilizes_or_diverges {f : ℕ → ℕ} (hf : Monotone f) :
    (∃ N, ∀ n, N ≤ n → f n = f N) ∨ Tendsto f atTop atTop := by
  by_cases h : ∀ b, ∃ n, b ≤ f n
  · exact Or.inr (hf.tendsto_atTop_atTop_iff.mpr h)
  · push Not at h
    obtain ⟨b, hb⟩ := h
    exact Or.inl (bounded_monotone_stabilizes hf b fun n => (hb n).le)

/-- After discarding a single finite initial segment, every coordinate is
exactly fixed or diverges. The coordinate set may be empty. -/
theorem fixed_or_divergent_subsequence {I : Type*} [Fintype I] (x : ℕ → I → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, (∀ n, x (φ n) i = x (φ 0) i) ∨
        Tendsto (fun n => x (φ n) i) atTop atTop := by
  classical
  obtain ⟨ψ, hψ, hm⟩ := monotone_coordinates x
  have h : ∀ i, ∃ N, (∀ n, N ≤ n → x (ψ n) i = x (ψ N) i) ∨
      Tendsto (fun n => x (ψ n) i) atTop atTop := by
    intro i
    rcases monotone_stabilizes_or_diverges (hm i) with ⟨N, hN⟩ | hd
    · exact ⟨N, Or.inl hN⟩
    · exact ⟨0, Or.inr hd⟩
  choose N hN using h
  let M := Finset.univ.sup N
  have hM : ∀ i, N i ≤ M := fun i => Finset.le_sup (Finset.mem_univ i)
  refine ⟨fun n => ψ (n + M), hψ.comp (fun _ _ h => Nat.add_lt_add_right h M), fun i => ?_⟩
  have hi := hM i
  rcases hN i with hc | hd
  · left
    intro n
    exact (hc (n + M) (by omega)).trans (hc (0 + M) (by omega)).symm
  · right
    exact hd.comp (tendsto_add_atTop_nat M)

/-- An injective finite-dimensional sequence cannot have all coordinates fixed. -/
theorem divergent_coordinate_of_injective {I : Type*} {x : ℕ → I → ℕ}
    (hx : Function.Injective x)
    (h : ∀ i, (∀ n, x n i = x 0 i) ∨ Tendsto (fun n => x n i) atTop atTop) :
    ∃ i, Tendsto (fun n => x n i) atTop atTop := by
  by_contra! hn
  have he : x 1 = x 0 := funext fun i => (h i).resolve_right (hn i) 1
  have := hx he
  omega

/-- A divergent coordinate forces the total subdivision size to diverge. -/
theorem total_diverges {I : Type*} [Fintype I] {x : ℕ → I → ℕ}
    (h : ∃ i, Tendsto (fun n => x n i) atTop atTop) :
    Tendsto (fun n => ∑ i, x n i) atTop atTop := by
  obtain ⟨i, hi⟩ := h
  exact tendsto_atTop_mono (fun n => Finset.single_le_sum (fun j _ => Nat.zero_le (x n j))
    (Finset.mem_univ i)) hi

/-- Simultaneous extraction: strict indices, fixed finite decoration, each
coordinate fixed or divergent, a nonempty divergent set, and unbounded total. -/
theorem decorated_injective_extraction {I C : Type*} [Fintype I] [Finite C]
    (x : ℕ → I → ℕ) (hx : Function.Injective x) (c : ℕ → C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∃ a, ∀ n, c (φ n) = a) ∧
      (∀ i, (∀ n, x (φ n) i = x (φ 0) i) ∨
        Tendsto (fun n => x (φ n) i) atTop atTop) ∧
      (∃ i, Tendsto (fun n => x (φ n) i) atTop atTop) ∧
      Tendsto (fun n => ∑ i, x (φ n) i) atTop atTop := by
  obtain ⟨ψ, hψ, a, ha⟩ := finite_decoration_subsequence c
  obtain ⟨θ, hθ, hc⟩ := fixed_or_divergent_subsequence (fun n => x (ψ n))
  have hinj : Function.Injective (fun n => x (ψ (θ n))) := hx.comp (hψ.injective.comp hθ.injective)
  have hd := divergent_coordinate_of_injective hinj hc
  exact ⟨fun n => ψ (θ n), hψ.comp hθ, ⟨a, fun n => ha (θ n)⟩, hc, hd,
    total_diverges hd⟩

/-- Every infinite bad set of vectors contains a bad sequence with all the
numerical extraction properties. The arbitrary finite decoration can encode
all residues and pairwise order comparisons simultaneously. -/
theorem infinite_set_extraction {I C : Type*} [Fintype I] [Finite C]
    (B : Set (I → ℕ)) (hB : B.Infinite) (c : (I → ℕ) → C) :
    ∃ x : ℕ → I → ℕ, Function.Injective x ∧ (∀ n, x n ∈ B) ∧
      (∃ a, ∀ n, c (x n) = a) ∧
      (∀ i, (∀ n, x n i = x 0 i) ∨ Tendsto (fun n => x n i) atTop atTop) ∧
      (∃ i, Tendsto (fun n => x n i) atTop atTop) ∧
      Tendsto (fun n => ∑ i, x n i) atTop atTop := by
  let e := hB.natEmbedding B
  let y : ℕ → I → ℕ := fun n => (e n).val
  have hy : Function.Injective y := Subtype.val_injective.comp e.injective
  obtain ⟨φ, hφ, hc, hs, hd, ht⟩ := decorated_injective_extraction y hy (c ∘ y)
  exact ⟨y ∘ φ, hy.comp hφ.injective, fun n => (e (φ n)).property, hc, hs, hd, ht⟩

/-- One finite decoration records every residue modulo `m+1` and every
pairwise weak order relation. Taking `m=1` fixes all parities. -/
def residueOrderDecoration {I : Type*} (m : ℕ) (x : I → ℕ) :
    (I → Fin (m + 1)) × (I → I → Bool) :=
  (fun i => ⟨x i % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩,
    fun i j => decide (x i ≤ x j))

/-- A constant bundled decoration really fixes both residues and the entire
coordinate ordering, including ties, rather than merely a selected permutation. -/
theorem residue_order_of_decoration_eq {I : Type*} {m : ℕ} {x y : I → ℕ}
    (h : residueOrderDecoration m x = residueOrderDecoration m y) :
    (∀ i, x i % (m + 1) = y i % (m + 1)) ∧
    (∀ i j, x i ≤ x j ↔ y i ≤ y j) := by
  constructor
  · intro i
    exact congrArg (fun z => (z.1 i).val) h
  · intro i j
    have hd := congrArg (fun z => z.2 i j) h
    change decide (x i ≤ x j) = decide (y i ≤ y j) at hd
    exact decide_eq_decide.mp hd

/-- A finite-exception reduction: it is enough to rule out decorated bad
sequences in the extracted numerical normal form. The substantive eventual
graph-labeling argument remains the explicit hypothesis `rule_out`. -/
theorem finite_of_rule_out_extracted {I C : Type*} [Fintype I] [Finite C]
    (B : Set (I → ℕ)) (c : (I → ℕ) → C)
    (rule_out : ∀ x : ℕ → I → ℕ, Function.Injective x →
      (∃ a, ∀ n, c (x n) = a) →
      (∀ i, (∀ n, x n i = x 0 i) ∨ Tendsto (fun n => x n i) atTop atTop) →
      (∃ i, Tendsto (fun n => x n i) atTop atTop) →
      Tendsto (fun n => ∑ i, x n i) atTop atTop → ∃ n, x n ∉ B) : B.Finite := by
  by_contra hB
  obtain ⟨x, hx, hb, hc, hs, hd, ht⟩ := infinite_set_extraction B hB c
  obtain ⟨n, hn⟩ := rule_out x hx hc hs hd ht
  exact hn (hb n)

end ExactPath.SubdivisionSubsequence
