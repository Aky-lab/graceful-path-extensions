import ExactPath.DiscrepancyPortPacking
import ExactPath.DiscrepancyPortOrder
import ExactPath.FixedLengthPort

namespace ExactPath
open NestedPacket

universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

theorem AlphaLabeling.toAlphaIndexing_classSize (f : AlphaLabeling G n) (v : V) :
    indexedClassSize (f.toAlphaIndexing.vertex v)=f.classSize v := by
  have hs := f.toAlphaIndexing_isLeft v
  cases hx : f.toAlphaIndexing.vertex v with
  | inl x =>
    have hl : f.low v := hs.mp (by simp [hx])
    change f.cut=f.classSize v
    unfold AlphaLabeling.classSize
    exact (if_pos hl).symm
  | inr x =>
    have hl : ¬f.low v := by intro hl; have := hs.mpr hl; simp [hx] at this
    simp only [indexedClassSize,Sum.elim_inr,AlphaLabeling.classSize]
    exact (if_neg hl).symm

/-- Fixed band widths for a nondistinguished piece are chosen from the seed,
not extracted from the eventual endpoint-labeling choice. -/
def prescribedLowWidth (f : AlphaLabeling G n) (r : V) (t : ℕ) (wantLow : Bool) : ℕ :=
  if wantLow then f.classSize r+t else n+2*t+1-(f.classSize r+t)

def prescribedHighWidth (f : AlphaLabeling G n) (r : V) (t : ℕ) (wantLow : Bool) : ℕ :=
  if wantLow then n+2*t+1-(f.classSize r+t) else f.classSize r+t

/-- Realize a port as an AlphaIndexing with a priori fixed band sizes. This
removes the local-labeling existence input from nested-packet assembly. -/
theorem exists_prescribed_index_port (f : AlphaLabeling G n) (r : V) (t ρ : ℕ)
    (hmargin : f.classSize r≤ρ)
    (hroom : 2*ρ+f.outward r+1<f.classSize r+t)
    (wantLow outwardEnd : Bool) :
    ∃ hp : 0<2*t, ∃ F : AlphaIndexing (pendantGraph G r (2*t))
      (prescribedLowWidth f r t wantLow) (prescribedHighWidth f r t wantLow),
      (F.vertex (pendantTip (2*t) hp)).isLeft=wantLow ∧
      indexedClassSize (F.vertex (pendantTip (2*t) hp))=f.classSize r+t ∧
      classIndex (F.vertex (pendantTip (2*t) hp))=
        if outwardEnd then ρ else f.classSize r+t-1-ρ := by
  obtain ⟨hp,A,hl,hcut,hsize,ho⟩ := exists_fixed_length_port f r t ρ hmargin hroom wantLow outwardEnd
  have hs : (A.toAlphaIndexing.vertex (pendantTip (2*t) hp)).isLeft=wantLow := by
    have hh := A.toAlphaIndexing_isLeft (pendantTip (2*t) hp)
    cases wantLow <;> simp_all
  have hw : f.classSize r+t≤n+2*t+1 := by
    have hc := f.cut_le
    unfold AlphaLabeling.classSize
    split_ifs <;> omega
  have hb : n+2*t+1-A.cut=prescribedHighWidth f r t wantLow := by
    rw [hcut]
    unfold prescribedHighWidth
    cases wantLow <;> simp <;> omega
  have ha : A.cut=prescribedLowWidth f r t wantLow := hcut
  have result : ∃ F : AlphaIndexing (pendantGraph G r (2*t)) A.cut (n+2*t+1-A.cut),
      (F.vertex (pendantTip (2*t) hp)).isLeft=wantLow ∧
      indexedClassSize (F.vertex (pendantTip (2*t) hp))=f.classSize r+t ∧
      classIndex (F.vertex (pendantTip (2*t) hp))=
        if outwardEnd then ρ else f.classSize r+t-1-ρ :=
    ⟨A.toAlphaIndexing,hs,(A.toAlphaIndexing_classSize _).trans hsize,
      (A.toAlphaIndexing_outward _).trans ho⟩
  rw [hb,ha] at result
  exact ⟨hp,result⟩

end ExactPath
