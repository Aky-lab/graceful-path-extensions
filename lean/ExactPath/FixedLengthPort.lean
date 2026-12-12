import ExactPath.PrescribedPort

namespace ExactPath
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- The exact same graph supports every admissible margin. Its band widths are
fixed before the margin is chosen. Only the labeling changes. -/
theorem exists_fixed_length_port (f : AlphaLabeling G n) (r : V) (t ρ : ℕ)
    (hmargin : f.classSize r≤ρ)
    (hroom : 2*ρ+f.outward r+1<f.classSize r+t)
    (wantLow outwardEnd : Bool) :
    ∃ hp : 0<2*t, ∃ F : AlphaLabeling (pendantGraph G r (2*t)) (n+2*t),
      (F.low (pendantTip (2*t) hp) ↔ wantLow=true) ∧
      F.cut=(if wantLow then f.classSize r+t else n+2*t+1-(f.classSize r+t)) ∧
      F.classSize (pendantTip (2*t) hp)=f.classSize r+t ∧
      F.outward (pendantTip (2*t) hp)=
        if outwardEnd then ρ else f.classSize r+t-1-ρ := by
  have hex := exists_even_port_oriented f r (f.classSize r+t) ρ
    hmargin hroom wantLow outwardEnd
  rw [show f.classSize r+t-f.classSize r=t by omega] at hex
  obtain ⟨hp,F,hl,hc,ho⟩ := hex
  refine ⟨hp,F,hl,?_,hc,ho⟩
  have hbound := F.cut_le
  change (if (F.label (pendantTip (2*t) hp)).val<F.cut then F.cut
    else n+2*t+1-F.cut)=f.classSize r+t at hc
  cases wantLow with
  | true =>
    have hlow : (F.label (pendantTip (2*t) hp)).val<F.cut := hl.mpr rfl
    change F.cut=f.classSize r+t
    simpa only [if_pos hlow] using hc
  | false =>
    have hlow : ¬(F.label (pendantTip (2*t) hp)).val<F.cut := by
      intro hh
      have := hl.mp hh
      contradiction
    change F.cut=n+2*t+1-(f.classSize r+t)
    rw [if_neg hlow] at hc
    omega

end ExactPath
