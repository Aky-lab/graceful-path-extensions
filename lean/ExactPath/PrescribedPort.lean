import ExactPath.TwoWingOffsets

/-! Exact port realization on a fixed seed, with prescribed final band width. -/
namespace ExactPath
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- Realize an outward offset in a band of the specified width, consuming
exactly twice the difference between final and initial band widths. -/
theorem exists_even_port (f : AlphaLabeling G n) (r : V) (W ρ : ℕ)
    (hmargin : f.classSize r≤ρ) (hroom : 2*ρ+f.outward r+1<W) :
    ∃ hp : 0<2*(W-f.classSize r), ∃ F :
      AlphaLabeling (pendantGraph G r (2*(W-f.classSize r)))
        (n+2*(W-f.classSize r)),
      (F.low (pendantTip (2*(W-f.classSize r)) hp) ↔ f.low r) ∧
      F.outward (pendantTip (2*(W-f.classSize r)) hp)=ρ ∧
      F.inward (pendantTip (2*(W-f.classSize r)) hp)=W-1-ρ ∧
      F.classSize (pendantTip (2*(W-f.classSize r)) hp)=W := by
  let p := ρ-f.inward r
  let q := W-f.classSize r-p
  have hsum := f.outward_add_inward r
  have hp : f.outward r<p := by dsimp [p]; omega
  have hq : p+f.inward r<q := by dsimp [p,q]; omega
  have he : p+q=W-f.classSize r := by dsimp [p,q]; omega
  have htip : p+f.inward r=ρ := by dsimp [p]; omega
  obtain ⟨hpos,F,_,_,hl,ho,hi,hc⟩ := exists_two_wing_offsets f r p q hp hq
  have result : ∃ hpos : 0<2*p+2*q, ∃ F :
      AlphaLabeling (pendantGraph G r (2*p+2*q)) (n+2*p+2*q),
      (F.low (pendantTip (2*p+2*q) hpos) ↔ f.low r) ∧
      F.outward (pendantTip (2*p+2*q) hpos)=ρ ∧
      F.inward (pendantTip (2*p+2*q) hpos)=W-1-ρ ∧
      F.classSize (pendantTip (2*p+2*q) hpos)=W :=
    ⟨hpos,F,hl,by omega,by omega,by omega⟩
  have hsize : 2*p+2*q=2*(W-f.classSize r) := by omega
  have hn : n+2*p+2*q=n+2*(W-f.classSize r) := by omega
  rw [hsize,hn] at result
  exact result

/-- Either global band can hold a port without changing its two margins. -/
theorem AlphaLabeling.orient_port (f : AlphaLabeling G n) (r : V) (wantLow : Bool) :
    ∃ F : AlphaLabeling G n,
      (F.low r ↔ wantLow=true) ∧ F.outward r=f.outward r ∧
      F.inward r=f.inward r ∧ F.classSize r=f.classSize r := by
  by_cases h : f.low r ↔ wantLow=true
  · exact ⟨f,h,rfl,rfl,rfl⟩
  · refine ⟨f.complement,?_,by simp,by simp,by simp⟩
    rw [AlphaLabeling.complement_low]
    cases wantLow <;> simp_all

/-- The tip may be placed in either band and measured from either end of
its band, without changing the number or identities of vertices. -/
theorem exists_even_port_oriented (f : AlphaLabeling G n) (r : V) (W ρ : ℕ)
    (hmargin : f.classSize r≤ρ) (hroom : 2*ρ+f.outward r+1<W)
    (wantLow outwardEnd : Bool) :
    ∃ hp : 0<2*(W-f.classSize r), ∃ F :
      AlphaLabeling (pendantGraph G r (2*(W-f.classSize r)))
        (n+2*(W-f.classSize r)),
      (F.low (pendantTip (2*(W-f.classSize r)) hp) ↔ wantLow=true) ∧
      F.classSize (pendantTip (2*(W-f.classSize r)) hp)=W ∧
      F.outward (pendantTip (2*(W-f.classSize r)) hp)=
        if outwardEnd then ρ else W-1-ρ := by
  obtain ⟨hp,A,_,hao,hai,hac⟩ := exists_even_port f r W ρ hmargin hroom
  cases outwardEnd with
  | true =>
    obtain ⟨F,hfl,hfo,_,hfc⟩ := A.orient_port _ wantLow
    exact ⟨hp,F,hfl,by omega,by simpa using hfo.trans hao⟩
  | false =>
    obtain ⟨F,hfl,hfo,_,hfc⟩ := A.invertBands.orient_port _ wantLow
    rw [AlphaLabeling.invertBands_classSize] at hfc
    rw [AlphaLabeling.invertBands_outward] at hfo
    exact ⟨hp,F,hfl,by omega,by simpa using hfo.trans hai⟩

end ExactPath
