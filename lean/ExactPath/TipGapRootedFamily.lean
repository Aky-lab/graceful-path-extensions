import ExactPath.TipGapRootedCatalogue
import ExactPath.TipGapCertifiedMoves
import ExactPath.TipGapRootedCertificates0
import ExactPath.TipGapRootedDistinct0
import ExactPath.TipGapRootedCertificates1
import ExactPath.TipGapRootedDistinct1
import ExactPath.TipGapRootedCertificates2
import ExactPath.TipGapRootedDistinct2
import ExactPath.TipGapRootedCertificates3
import ExactPath.TipGapRootedDistinct3
import ExactPath.TipGapRootedCertificates4
import ExactPath.TipGapRootedDistinct4
import ExactPath.TipGapRootedCertificates5
import ExactPath.TipGapRootedDistinct5
import ExactPath.TipGapRootedCertificates6
import ExactPath.TipGapRootedDistinct6
import ExactPath.TipGapRootedCertificates7
import ExactPath.TipGapRootedDistinct7
import ExactPath.TipGapRootedCertificates8
import ExactPath.TipGapRootedDistinct8

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0

def rootedCount : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 9
  | 5 => 20
  | 6 => 48
  | 7 => 115
  | 8 => 286
  | _+9 => 0

def rootedCode : (n : ℕ) → Fin (rootedCount n) → ParentCode n
  | 0 => rootedCodes0
  | 1 => rootedCodes1
  | 2 => rootedCodes2
  | 3 => rootedCodes3
  | 4 => rootedCodes4
  | 5 => rootedCodes5
  | 6 => rootedCodes6
  | 7 => rootedCodes7
  | 8 => rootedCodes8
  | _+9 => fun i => Fin.elim0 i

def checkedRootedCatalogue : RootedCatalogue 8 where
  count := rootedCount
  code := rootedCode
  base := ⟨0,by decide +kernel⟩
  good := by
    intro n hn
    interval_cases n
    · exact rootedGood0
    · exact rootedGood1
    · exact rootedGood2
    · exact rootedGood3
    · exact rootedGood4
    · exact rootedGood5
    · exact rootedGood6
    · exact rootedGood7
    · exact rootedGood8
  closed := by
    intro n hn
    interval_cases n
    · intro i v
      exact ⟨(rootedClosure0 i v).1,
        (rootedClosure0 i v).2.iso (rootedClosureValid0 i v),
        (rootedClosure0 i v).2.iso_root (rootedClosureValid0 i v)⟩
    · intro i v
      exact ⟨(rootedClosure1 i v).1,
        (rootedClosure1 i v).2.iso (rootedClosureValid1 i v),
        (rootedClosure1 i v).2.iso_root (rootedClosureValid1 i v)⟩
    · intro i v
      exact ⟨(rootedClosure2 i v).1,
        (rootedClosure2 i v).2.iso (rootedClosureValid2 i v),
        (rootedClosure2 i v).2.iso_root (rootedClosureValid2 i v)⟩
    · intro i v
      exact ⟨(rootedClosure3 i v).1,
        (rootedClosure3 i v).2.iso (rootedClosureValid3 i v),
        (rootedClosure3 i v).2.iso_root (rootedClosureValid3 i v)⟩
    · intro i v
      exact ⟨(rootedClosure4 i v).1,
        (rootedClosure4 i v).2.iso (rootedClosureValid4 i v),
        (rootedClosure4 i v).2.iso_root (rootedClosureValid4 i v)⟩
    · intro i v
      exact ⟨(rootedClosure5 i v).1,
        (rootedClosure5 i v).2.iso (rootedClosureValid5 i v),
        (rootedClosure5 i v).2.iso_root (rootedClosureValid5 i v)⟩
    · intro i v
      exact ⟨(rootedClosure6 i v).1,
        (rootedClosure6 i v).2.iso (rootedClosureValid6 i v),
        (rootedClosure6 i v).2.iso_root (rootedClosureValid6 i v)⟩
    · intro i v
      exact ⟨(rootedClosure7 i v).1,
        (rootedClosure7 i v).2.iso (rootedClosureValid7 i v),
        (rootedClosure7 i v).2.iso_root (rootedClosureValid7 i v)⟩

/-- All 486 literal representatives have a certified successful insertion under
at least one of the two rules. -/
theorem rooted_codes_union (n : ℕ) (hn : n≤8) (i : Fin (rootedCount n)) :
    HasSequential (codeGraph (rootedCode n i)) 0 ∨ HasAdjacent (codeGraph (rootedCode n i)) 0 := by
  interval_cases n
  · exact (rootedMoves0 i).literal_union (rootedGood0 i) 0 (rootedMovesValid0 i)
  · exact (rootedMoves1 i).literal_union (rootedGood1 i) 0 (rootedMovesValid1 i)
  · exact (rootedMoves2 i).literal_union (rootedGood2 i) 0 (rootedMovesValid2 i)
  · exact (rootedMoves3 i).literal_union (rootedGood3 i) 0 (rootedMovesValid3 i)
  · exact (rootedMoves4 i).literal_union (rootedGood4 i) 0 (rootedMovesValid4 i)
  · exact (rootedMoves5 i).literal_union (rootedGood5 i) 0 (rootedMovesValid5 i)
  · exact (rootedMoves6 i).literal_union (rootedGood6 i) 0 (rootedMovesValid6 i)
  · exact (rootedMoves7 i).literal_union (rootedGood7 i) 0 (rootedMovesValid7 i)
  · exact (rootedMoves8 i).literal_union (rootedGood8 i) 0 (rootedMovesValid8 i)

/-- The smaller bound is checked using the sequential rule alone. -/
theorem rooted_codes_sequential (n : ℕ) (hn : n≤4) (i : Fin (rootedCount n)) :
    HasSequential (codeGraph (rootedCode n i)) 0 := by
  interval_cases n
  · exact (rootedSequential0 i).literal_sequential (rootedGood0 i) 0
      (rootedSequentialValid0 i).1 (rootedSequentialValid0 i).2
  · exact (rootedSequential1 i).literal_sequential (rootedGood1 i) 0
      (rootedSequentialValid1 i).1 (rootedSequentialValid1 i).2
  · exact (rootedSequential2 i).literal_sequential (rootedGood2 i) 0
      (rootedSequentialValid2 i).1 (rootedSequentialValid2 i).2
  · exact (rootedSequential3 i).literal_sequential (rootedGood3 i) 0
      (rootedSequentialValid3 i).1 (rootedSequentialValid3 i).2
  · exact (rootedSequential4 i).literal_sequential (rootedGood4 i) 0
      (rootedSequentialValid4 i).1 (rootedSequentialValid4 i).2

theorem rooted_codes_hash_injective (n : ℕ) (hn : n≤8) :
    Function.Injective (fun i => rootedHash (rootedCode n i)) := by
  interval_cases n
  · exact rootedHashInjective0
  · exact rootedHashInjective1
  · exact rootedHashInjective2
  · exact rootedHashInjective3
  · exact rootedHashInjective4
  · exact rootedHashInjective5
  · exact rootedHashInjective6
  · exact rootedHashInjective7
  · exact rootedHashInjective8

/-- Distinct catalogue indices cannot represent root-preserving isomorphic graphs. -/
theorem rooted_codes_distinct (n : ℕ) (hn : n≤8) (i j : Fin (rootedCount n))
    (e : codeGraph (rootedCode n i) ≃g codeGraph (rootedCode n j)) (he : e 0=0) : i=j :=
  rooted_codes_hash_injective n hn (rootedHash_iso e he)

theorem rooted_representative_count : (∑ n : Fin 9, rootedCount n) = 486 := by decide +kernel

end ExactPath.TipGap.Finite
