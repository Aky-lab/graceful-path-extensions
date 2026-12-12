import ExactPath.TwoWingOffsets
import ExactPath.ConnectorGraph

namespace ExactPath
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
  {n m : ℕ}

/-- Inserting an inner alpha interval preserves every outer outward distance
and outer band side. -/
theorem blockJoin_outer_offsets (f : AlphaLabeling G n) (g : AlphaLabeling H m)
    (a : V) (b : W) (hm : (g.label b).val=g.cut+(f.label a).val)
    (hl : (f.label a).val<f.cut) (w : W) :
    ((f.blockJoin g a b hm hl).low (.inr w) ↔ g.low w) ∧
    (f.blockJoin g a b hm hl).outward (.inr w)=g.outward w := by
  have hv := (g.label w).isLt
  have hc := f.cut_le
  change ((if (g.label w).val<g.cut then (g.label w).val else
      (g.label w).val+(n+1))<g.cut+f.cut ↔ (g.label w).val<g.cut) ∧ _
  dsimp [AlphaLabeling.outward, AlphaLabeling.blockJoin,
    GracefulLabeling.blockJoin]
  split_ifs <;> omega

/-- The distinguished connector, with all central vertices controlled. The
parameters are the three even half-tail lengths in the constructive proof. -/
theorem exists_distinguished_piece_parameters
    (f : AlphaLabeling G n) (g : AlphaLabeling H m) (a : V) (b : W)
    (ha : f.low a) (hb : g.low b) (s p r z : ℕ)
    (hp : f.outward a<p) (hr : p+f.inward a<r)
    (hz : g.outward b<z)
    (hps : p+f.inward a=s) (hzs : z+g.inward b=s) :
    ∃ F : AlphaLabeling (connectorGraph G H a b ((2*p+2*r)+2*z))
        ((m+2*z)+(n+2*p+2*r)+1),
      ∀ v, (F.low (.inl (.inl v)) ↔ ¬f.low v) ∧
        F.outward (.inl (.inl v))=p+f.outward v := by
  obtain ⟨hpr,A,hAc,hAo,hAl,hAx,hAi,hAs⟩ := exists_two_wing_offsets f a p r hp hr
  obtain ⟨hz2,B,hBc,hBo,hBl,hBx,hBs⟩ := exists_even_tail_offsets g b z hz
  have hBi : B.inward (pendantTip (2*z) hz2)=s := by
    have h1 := B.outward_add_inward (pendantTip (2*z) hz2)
    have h2 := g.outward_add_inward b
    rw [hBx,hBs] at h1
    omega
  have hAlow : (A.label (pendantTip (2*p+2*r) hpr)).val<A.cut := hAl.mpr ha
  have hBlow : B.invertBands.low (pendantTip (2*z) hz2) := by
    simpa using hBl.mpr hb
  have hBrank : (B.invertBands.label (pendantTip (2*z) hz2)).val=s := by
    have hh : B.invertBands.outward (pendantTip (2*z) hz2)=s := by
      rw [AlphaLabeling.invertBands_outward,hBi]
    have hBlow' : (B.invertBands.label (pendantTip (2*z) hz2)).val<B.invertBands.cut := hBlow
    simpa only [AlphaLabeling.outward,if_pos hBlow'] using hh
  have hArank : (A.label (pendantTip (2*p+2*r) hpr)).val=s := by
    simpa only [AlphaLabeling.outward,if_pos hAlow,hps] using hAx
  have hm : (A.invertBands.complement.label (pendantTip (2*p+2*r) hpr)).val=
      A.invertBands.complement.cut+(B.invertBands.label (pendantTip (2*z) hz2)).val := by
    rw [invertBands_complement_low_offset A _ hAlow,hArank,hBrank]
  let D := B.invertBands.blockJoin A.invertBands.complement
    (pendantTip (2*z) hz2) (pendantTip (2*p+2*r) hpr) hm hBlow
  let i := (pendantJoinConnectorIso H G b a (2*z) (2*p+2*r) hz2 hpr).trans
    (connectorSwapIso H G b a (2*z+(2*p+2*r)))
  have hn : 2*z+(2*p+2*r)=(2*p+2*r)+2*z := by omega
  have result : ∃ F : AlphaLabeling (connectorGraph G H a b (2*z+(2*p+2*r)))
      ((m+2*z)+(n+2*p+2*r)+1),
      ∀ v, (F.low (.inl (.inl v)) ↔ ¬f.low v) ∧
        F.outward (.inl (.inl v))=p+f.outward v := by
    refine ⟨D.pullback i.symm,?_⟩
    intro v
    have hi : i.symm (.inl (.inl v))=.inr (.inl v) := by
      apply i.injective
      rw [i.apply_symm_apply]
      rfl
    simp only [AlphaLabeling.pullback_low,AlphaLabeling.pullback_outward,hi]
    have ho := blockJoin_outer_offsets B.invertBands A.invertBands.complement
      (pendantTip (2*z) hz2) (pendantTip (2*p+2*r) hpr) hm hBlow (.inl v)
    change (D.low (.inr (.inl v)) ↔ ¬f.low v) ∧ _
    constructor
    · exact ho.1.trans ((AlphaLabeling.complement_low _ _).trans
        (not_congr ((AlphaLabeling.invertBands_low _ _).trans (hAo v).1)))
    · change D.outward (.inr (.inl v))=_
      rw [ho.2,AlphaLabeling.complement_outward,AlphaLabeling.invertBands_outward,
        (hAo v).2.2.1]
  rw [hn] at result
  exact result

/-- The source bounds alone supply the distinguished construction. Seed order
means number of vertices; `w` is half the connector length minus its bridge. -/
theorem exists_distinguished_piece_bounded
    (f : AlphaLabeling G n) (g : AlphaLabeling H m) (a : V) (b : W)
    (ha : f.low a) (hb : g.low b) (c s w : ℕ)
    (hn : n+1≤c) (hm : m+1≤c) (hs : c≤s) (hw : 3*s<w) :
    ∃ F : AlphaLabeling (connectorGraph G H a b (2*w)) (n+m+2*w+1),
      ∀ v, (F.low (.inl (.inl v)) ↔ ¬f.low v) ∧
        F.outward (.inl (.inl v))=(s-f.inward a)+f.outward v := by
  have hfc : f.classSize a≤c := by
    have := f.cut_le
    unfold AlphaLabeling.classSize
    split_ifs <;> omega
  have hgc : g.classSize b≤c := by
    have := g.cut_le
    unfold AlphaLabeling.classSize
    split_ifs <;> omega
  have hf := f.outward_add_inward a
  have hg := g.outward_add_inward b
  let p := s-f.inward a
  let z := s-g.inward b
  let r := w-p-z
  have hp : f.outward a<p := by dsimp [p]; omega
  have hz : g.outward b<z := by dsimp [z]; omega
  have hps : p+f.inward a=s := by dsimp [p]; omega
  have hzs : z+g.inward b=s := by dsimp [z]; omega
  have hr : p+f.inward a<r := by dsimp [r,p,z]; omega
  have hsum : p+r+z=w := by dsimp [r,p,z]; omega
  obtain ⟨F,hF⟩ := exists_distinguished_piece_parameters f g a b ha hb s p r z
    hp hr hz hps hzs
  have hnum : (m+2*z)+(n+2*p+2*r)+1=n+m+2*w+1 := by omega
  have hlen : (2*p+2*r)+2*z=2*w := by omega
  have result : ∃ F : AlphaLabeling (connectorGraph G H a b ((2*p+2*r)+2*z))
      ((m+2*z)+(n+2*p+2*r)+1),
      ∀ v, (F.low (.inl (.inl v)) ↔ ¬f.low v) ∧
        F.outward (.inl (.inl v))=(s-f.inward a)+f.outward v := ⟨F,hF⟩
  rw [hnum,hlen] at result
  exact result

/-- All distinguished central ports lie in the source's common rank window. -/
theorem distinguished_central_offset_bounds
    (f : AlphaLabeling G n) (a v : V) (c s : ℕ) (hn : n+1≤c) :
    s-c ≤ (s-f.inward a)+f.outward v ∧
    (s-f.inward a)+f.outward v ≤ s+c := by
  have ha : f.classSize a≤c := by
    have := f.cut_le
    unfold AlphaLabeling.classSize
    split_ifs <;> omega
  have hv : f.classSize v≤c := by
    have := f.cut_le
    unfold AlphaLabeling.classSize
    split_ifs <;> omega
  have := f.outward_add_inward a
  have := f.outward_add_inward v
  omega

end ExactPath
