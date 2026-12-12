import ExactPath.CompoundColors
import ExactPath.QuotientPacketRootedPorts
import ExactPath.QuotientPacketMargin
import ExactPath.DiscrepancyPortGeometry

namespace ExactPath.QuotientPacket

universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

 theorem indexing_bandWidth (F : AlphaLabeling G n) (v : V) :
    bandWidth (F.toAlphaIndexing.vertex v)=F.classSize v := by
  have hl := F.toAlphaIndexing_isLeft v
  cases hv : F.toAlphaIndexing.vertex v with
  | inl x =>
    have hh : F.low v := hl.mp (by simp [hv])
    change F.cut=F.classSize v
    simp only [AlphaLabeling.classSize,show (F.label v).val<F.cut from hh,if_true]
  | inr x =>
    have hh : ¬F.low v := by intro hh; have := hl.mpr hh; simp [hv] at this
    change n+1-F.cut=F.classSize v
    simp only [AlphaLabeling.classSize,show ¬(F.label v).val<F.cut from hh,if_false]

 theorem indexing_physicalIndex (F : AlphaLabeling G n) (v : V) :
    physicalIndex (F.toAlphaIndexing.vertex v)=
      if F.low v then F.outward v else F.inward v := by
  have hl := F.toAlphaIndexing_isLeft v
  have hi := F.toAlphaIndexing_outward v
  have hw := indexing_bandWidth F v
  cases hv : F.toAlphaIndexing.vertex v with
  | inl x =>
    have hh : F.low v := hl.mp (by simp [hv])
    simpa [hv,hh,classIndex,physicalIndex] using hi
  | inr x =>
    have hh : ¬F.low v := by intro hh; have := hl.mpr hh; simp [hv] at this
    simp only [hv,classIndex,Sum.elim_inr] at hi
    simp only [hv,bandWidth] at hw
    simp only [physicalIndex,if_neg hh,AlphaLabeling.inward]
    omega

/-- The algebraic propagation margin agrees with the literal alpha-band margin. -/
 theorem indexing_margin (F : AlphaLabeling G n) (v : V) :
    margin (bandWidth (F.toAlphaIndexing.vertex v))
      (physicalIndex (F.toAlphaIndexing.vertex v)) = (F.margin v : ℤ) := by
  rw [physical_margin,indexing_bandWidth,F.toAlphaIndexing_outward]
  have hh := F.outward_add_inward v
  dsimp [margin,AlphaLabeling.margin]
  omega

/-- Prescribe an actual increasing within-band coordinate at the tip of the
fixed even tail. Every old vertex is an available exit with additive error `c`.
No extra vertices or variable tail length are hidden in the conclusion. -/
theorem exists_compound_physical_port (f : AlphaLabeling G n) (r : V)
    (t x c : ℕ) (hn : n+1≤c) (wantLow : Bool)
    (hx : x<f.classSize r+t)
    (hmargin : (c : ℤ)≤margin (f.classSize r+t) x)
    (hroom : 2*margin (f.classSize r+t) x+2*c<(f.classSize r+t : ℕ)-1) :
    ∃ hp : 0<2*t, ∃ F : AlphaLabeling (pendantGraph G r (2*t)) (n+2*t),
      (F.low (pendantTip (2*t) hp) ↔ wantLow=true) ∧
      F.cut=(if wantLow then f.classSize r+t else n+2*t+1-(f.classSize r+t)) ∧
      F.classSize (pendantTip (2*t) hp)=f.classSize r+t ∧
      physicalIndex (F.toAlphaIndexing.vertex (pendantTip (2*t) hp))=x ∧
      ∀ v, |margin (bandWidth (F.toAlphaIndexing.vertex (.inl v)))
        (physicalIndex (F.toAlphaIndexing.vertex (.inl v)))-
          margin (f.classSize r+t) x|≤c := by
  let w := f.classSize r+t
  let ρ := min x (w-1-x)
  let y := if wantLow then x else w-1-x
  have hm : margin w x=(ρ : ℤ) := by dsimp [margin,ρ,w] at *; omega
  have hrho : c≤ρ := by rw [hm] at hmargin; omega
  have hroom' : 2*ρ+2*c<w := by rw [hm] at hroom; omega
  have hy : y<w := by dsimp [y]; split_ifs <;> dsimp [w] at * <;> omega
  have hxw : x<w := hx
  have hyρ : y=ρ ∨ y=w-1-ρ := by dsimp [y,ρ]; split_ifs <;> omega
  let out := decide (y=ρ)
  have hout : (if out then ρ else w-1-ρ)=y := by
    by_cases hh : y=ρ
    · simp only [out,hh,decide_true,if_true]
    · simp only [out,hh,decide_false,Bool.false_eq_true,if_false]
      exact (hyρ.resolve_left hh).symm
  obtain ⟨hp,F,hl,hclass,ho,hold⟩ :=
    exists_compound_port f r t ρ c hn hrho hroom' wantLow out
  have ho' : F.outward (pendantTip (2*t) hp)=y := ho.trans hout
  have hs := F.outward_add_inward (pendantTip (2*t) hp)
  have hcut : F.cut=(if wantLow then w else n+2*t+1-w) := by
    have hb := F.cut_le
    change (if F.low (pendantTip (2*t) hp) then F.cut else n+2*t+1-F.cut)=w at hclass
    cases wantLow with
    | true => rw [if_pos (hl.mpr rfl)] at hclass; simpa using hclass
    | false =>
      have hh : ¬F.low (pendantTip (2*t) hp) := by simpa using hl
      rw [if_neg hh] at hclass
      simp only [Bool.false_eq_true,if_false]
      omega
  have hcoord : physicalIndex (F.toAlphaIndexing.vertex (pendantTip (2*t) hp))=x := by
    rw [indexing_physicalIndex]
    cases wantLow with
    | true => rw [if_pos (hl.mpr rfl),ho']; rfl
    | false =>
      have hh : ¬F.low (pendantTip (2*t) hp) := by simpa using hl
      rw [if_neg hh]
      dsimp [y] at ho'
      dsimp [w] at *
      omega
  refine ⟨hp,F,hl,hcut,hclass,hcoord,?_⟩
  intro v
  rw [indexing_margin,hm]
  have hh := hold v
  rw [← nat_dist_cast]
  exact_mod_cast hh

/-- The physical-coordinate realizer with all old-port bands fixed relative to
its entry, as required by a common global nested block layout. -/
theorem exists_compound_physical_port_colors (f : AlphaLabeling G n) (hG : G.Connected)
    (r : V) (t x c : ℕ) (hn : n+1≤c) (wantLow : Bool)
    (hx : x<f.classSize r+t)
    (hmargin : (c : ℤ)≤margin (f.classSize r+t) x)
    (hroom : 2*margin (f.classSize r+t) x+2*c<(f.classSize r+t : ℕ)-1) :
    ∃ hp : 0<2*t, ∃ F : AlphaLabeling (pendantGraph G r (2*t)) (n+2*t),
      (F.low (pendantTip (2*t) hp) ↔ wantLow=true) ∧
      F.cut=(if wantLow then f.classSize r+t else n+2*t+1-(f.classSize r+t)) ∧
      F.classSize (pendantTip (2*t) hp)=f.classSize r+t ∧
      physicalIndex (F.toAlphaIndexing.vertex (pendantTip (2*t) hp))=x ∧
      (∀ v, |margin (bandWidth (F.toAlphaIndexing.vertex (.inl v)))
        (physicalIndex (F.toAlphaIndexing.vertex (.inl v)))-
          margin (f.classSize r+t) x|≤c) ∧
      ∀ v,(F.low (.inl v) ↔ wantLow=true) ↔ (f.low v ↔ f.low r) := by
  obtain ⟨hp,F,hl,hcut,hclass,hcoord,hm⟩ :=
    exists_compound_physical_port f r t x c hn wantLow hx hmargin hroom
  refine ⟨hp,F,hl,hcut,hclass,hcoord,hm,?_⟩
  intro v
  let e : G →g pendantGraph G r (2*t) :=
    { toFun := Sum.inl, map_rel' := by intro x y h; exact h }
  have hh := f.low_relative_of_connected F e hG r v
  have ht := F.even_pendant_low G r t hp
  change (F.low (.inl v) ↔ F.low (.inl r)) ↔ _ at hh
  rw [← ht,hl] at hh
  exact hh

end ExactPath.QuotientPacket
