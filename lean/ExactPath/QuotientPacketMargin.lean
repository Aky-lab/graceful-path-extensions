import ExactPath.QuotientPacketPacking
import ExactPath.ClassIndexChainUniversalPath

namespace ExactPath.QuotientPacket

/-- Within-block coordinate in increasing physical rank order. The high alpha
class is reflected because its outward class index runs from the right. -/
def physicalIndex {a b : ℕ} : Fin a ⊕ Fin b → ℕ
  | .inl x => x.val
  | .inr x => b-1-x.val

def bandWidth {a b : ℕ} : Fin a ⊕ Fin b → ℕ
  | .inl _ => a
  | .inr _ => b

/-- Algebraic margin, also meaningful for an out-of-range trial coordinate. -/
def margin (w : ℕ) (t : ℤ) : ℤ := min t ((w : ℤ)-1-t)

 theorem physicalIndex_lt {a b : ℕ} (x : Fin a ⊕ Fin b) :
    physicalIndex x < bandWidth x := by
  cases x with
  | inl x => exact x.isLt
  | inr x => have := x.isLt; dsimp [physicalIndex,bandWidth]; omega

 theorem margin_reflect (w : ℕ) (t : ℤ) :
    margin w ((w : ℤ)-1-t) = margin w t := by
  unfold margin
  omega

 theorem margin_bounds {w : ℕ} {t L U : ℤ}
    (hL : L ≤ margin w t) (hU : margin w t ≤ U)
    (hpos : 0 ≤ L) (hmid : 2*U < (w : ℤ)-1) :
    0 ≤ t ∧ t < w ∧ 2*t ≠ (w : ℤ)-1 := by
  unfold margin at *
  omega

 theorem margin_drift {w z : ℕ} {t s C D : ℤ}
    (ht : |s-t| ≤ C) (hw : |(z : ℤ)-w| ≤ D) :
    |margin z s-margin w t| ≤ C+D := by
  rw [abs_le] at ht hw ⊢
  unfold margin
  omega

 theorem physical_margin {a b : ℕ} (x : Fin a ⊕ Fin b) :
    margin (bandWidth x) (physicalIndex x) =
      margin (bandWidth x) (classIndex x) := by
  cases x with
  | inl x => rfl
  | inr x =>
    have hx := x.isLt
    simp only [physicalIndex,bandWidth,classIndex,Sum.elim_inr]
    rw [show ((b-1-x.val : ℕ) : ℤ) = (b : ℤ)-1-x.val by omega]
    exact margin_reflect b x.val

 theorem path_endpoint_widths {n a b : ℕ}
    (F : AlphaIndexing (SimpleGraph.pathGraph (n+1)) a b) :
    bandWidth (F.vertex 0) = (n+2)/2 ∧
    bandWidth (F.vertex (Fin.last n)) = (n+2)/2 := by
  rcases alpha_path_balance_or_swap F with ⟨ha,hb,hfirst⟩ | ⟨hb,ha,hfirst⟩
  · have hp := alpha_path_color_parity F hfirst (Fin.last n)
    constructor
    · cases h : F.vertex 0 <;> simp_all [bandWidth]
    · cases h : F.vertex (Fin.last n) with
      | inl x => simpa [h,bandWidth] using ha
      | inr x =>
        have hn : n%2≠0 := by simpa [h] using hp.symm
        simp only [bandWidth]
        omega
  · have hs : (F.swapClasses.vertex 0).isLeft = true := by simp [hfirst]
    have hp := alpha_path_color_parity F.swapClasses hs (Fin.last n)
    constructor
    · cases h : F.vertex 0 <;> simp_all [bandWidth]
    · cases h : F.vertex (Fin.last n) with
      | inl x =>
        have hn : n%2≠0 := by simpa [h] using hp.symm
        simp only [bandWidth]
        omega
      | inr x => simpa [h,bandWidth] using hb

/-- The two actual endpoints have identical margin for every alpha path order,
including either band orientation and repeated use of the same endpoint. -/
 theorem path_endpoint_margin {n a b : ℕ}
    (F : AlphaIndexing (SimpleGraph.pathGraph (n+1)) a b) :
    margin (bandWidth (F.vertex 0)) (physicalIndex (F.vertex 0)) =
      margin (bandWidth (F.vertex (Fin.last n)))
        (physicalIndex (F.vertex (Fin.last n))) := by
  rw [physical_margin,physical_margin]
  obtain ⟨hfirst,hlast⟩ := path_endpoint_widths F
  rw [hfirst,hlast]
  have hs := alpha_path_endpoint_sum_universal F
  have hp : 0 < (n+2)/2 := by omega
  unfold margin
  omega

/-- Exact finite constant in the unequal packet lifting argument. -/
 theorem robust_margin_window (n A D : ℕ)
    (hlarge : 8*n*(2*n+1)*D+16 ≤ A) :
    0 < (A/4 : ℤ) - n*(2*n+1)*D ∧
    2*((A/4 : ℤ)+n*(2*n+1)*D) < (A : ℤ)-1 := by
  have hdiv : A = 4*(A/4)+A%4 := by omega
  have hmod : A%4 < 4 := Nat.mod_lt _ (by omega)
  have h : 8*(n*(2*n+1)*D)+16 ≤ A := by nlinarith
  have hz : (8 : ℤ)*(n*(2*n+1)*D)+16 ≤ A := by exact_mod_cast h
  omega

/-- One bridge cannot accumulate error from edges outside its ancestry. -/
 theorem propagated_margin_window {w z : ℕ} {t s R C B : ℤ}
    (hparent : R-B ≤ margin w t ∧ margin w t ≤ R+B)
    (hbridge : |margin z s-margin w t| ≤ C) :
    R-(B+C) ≤ margin z s ∧ margin z s ≤ R+(B+C) := by
  rw [abs_le] at hbridge
  omega

end ExactPath.QuotientPacket
