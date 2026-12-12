import ExactPath.FixedLengthPort

namespace ExactPath
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

namespace AlphaLabeling
/-- Distance to the nearer end of the vertex's alpha band. -/
def margin (f : AlphaLabeling G n) (v : V) : ℕ := min (f.outward v) (f.inward v)

@[simp] theorem complement_margin (f : AlphaLabeling G n) (v : V) :
    f.complement.margin v=f.margin v := by simp [margin]
@[simp] theorem invertBands_margin (f : AlphaLabeling G n) (v : V) :
    f.invertBands.margin v=f.margin v := by simp [margin,Nat.min_comm]

/-- Global complementation chooses either port band and preserves every margin. -/
theorem orient_preserving_margins (f : AlphaLabeling G n) (r : V) (wantLow : Bool) :
    ∃ F : AlphaLabeling G n,
      (F.low r ↔ wantLow=true) ∧ F.outward r=f.outward r ∧
      F.classSize r=f.classSize r ∧ ∀ v,F.margin v=f.margin v := by
  by_cases h : f.low r ↔ wantLow=true
  · exact ⟨f,h,rfl,rfl,fun _ => rfl⟩
  · refine ⟨f.complement,?_,by simp,by simp,by simp⟩
    rw [complement_low]
    cases wantLow <;> simp_all
end AlphaLabeling

/-- A compound component has a prescribed entry margin while every old port
has margin within the seed order of it. All vertices and lengths are literal. -/
theorem exists_compound_port (f : AlphaLabeling G n) (r : V) (t ρ c : ℕ)
    (hn : n+1≤c) (hmargin : c≤ρ)
    (hroom : 2*ρ+2*c<f.classSize r+t) (wantLow outwardEnd : Bool) :
    ∃ hp : 0<2*t, ∃ F : AlphaLabeling (pendantGraph G r (2*t)) (n+2*t),
      (F.low (pendantTip (2*t) hp) ↔ wantLow=true) ∧
      F.classSize (pendantTip (2*t) hp)=f.classSize r+t ∧
      F.outward (pendantTip (2*t) hp)=
        (if outwardEnd then ρ else f.classSize r+t-1-ρ) ∧
      ∀ v,Nat.dist (F.margin (.inl v)) ρ≤c := by
  have hsize (v : V) : f.classSize v≤c := by
    have := f.cut_le
    unfold AlphaLabeling.classSize
    split_ifs <;> omega
  have hsum := f.outward_add_inward r
  have hc : 0<c := by omega
  let p := ρ-f.inward r
  let q := t-p
  have hp : f.outward r<p := by dsimp [p]; have := hsize r; omega
  have hq : p+f.inward r<q := by dsimp [p,q]; have := hsize r; omega
  have ht : p+q=t := by dsimp [p,q]; have := hsize r; omega
  have hrho : p+f.inward r=ρ := by dsimp [p]; have := hsize r; omega
  obtain ⟨hpos,A,hcut,hold,hside,hout,hin,hclass⟩ := exists_two_wing_offsets f r p q hp hq
  have hm (v : V) : Nat.dist (A.margin (.inl v)) ρ≤c := by
    have hv := f.outward_add_inward v
    have hs := hsize v
    have hs' := hsize r
    have he := hold v
    have hsmall : p+f.outward v≤q+f.inward v := by dsimp [p,q] at *; omega
    have hmin : A.margin (.inl v)=p+f.outward v := by
      unfold AlphaLabeling.margin
      rw [he.2.1,he.2.2.1,Nat.min_eq_right hsmall]
    rw [hmin]
    simp only [Nat.dist]
    omega
  have hw : f.classSize r+p+q=f.classSize r+t := by omega
  have hi : q+f.outward r=f.classSize r+t-1-ρ := by omega
  have result : ∃ F : AlphaLabeling (pendantGraph G r (2*p+2*q)) (n+2*p+2*q),
      (F.low (pendantTip (2*p+2*q) hpos) ↔ wantLow=true) ∧
      F.classSize (pendantTip (2*p+2*q) hpos)=f.classSize r+t ∧
      F.outward (pendantTip (2*p+2*q) hpos)=
        (if outwardEnd then ρ else f.classSize r+t-1-ρ) ∧
      ∀ v,Nat.dist (F.margin (.inl v)) ρ≤c := by
    cases outwardEnd with
    | true =>
      obtain ⟨F,hl,ho,hc,hm'⟩ := A.orient_preserving_margins _ wantLow
      refine ⟨F,hl,by omega,by simpa using ho.trans (hout.trans hrho),?_⟩
      intro v
      rw [hm']
      exact hm v
    | false =>
      obtain ⟨F,hl,ho,hc,hm'⟩ := A.invertBands.orient_preserving_margins _ wantLow
      simp only [AlphaLabeling.invertBands_classSize,AlphaLabeling.invertBands_outward] at hc ho
      refine ⟨F,hl,by omega,by simpa using ho.trans (hin.trans hi),?_⟩
      intro v
      rw [hm',AlphaLabeling.invertBands_margin]
      exact hm v
  have hlen : 2*p+2*q=2*t := by omega
  have hnum : n+2*p+2*q=n+2*t := by omega
  have hex : ∃ hp : 0<2*p+2*q, ∃ F :
      AlphaLabeling (pendantGraph G r (2*p+2*q)) (n+2*p+2*q),
      (F.low (pendantTip (2*p+2*q) hp) ↔ wantLow=true) ∧
      F.classSize (pendantTip (2*p+2*q) hp)=f.classSize r+t ∧
      F.outward (pendantTip (2*p+2*q) hp)=
        (if outwardEnd then ρ else f.classSize r+t-1-ρ) ∧
      ∀ v,Nat.dist (F.margin (.inl v)) ρ≤c := ⟨hpos,result⟩
  rw [hlen,hnum] at hex
  exact hex

/-- At a root compound no entry is imposed. Quarter-width placement gives
uniform margins at all old ports with a seed-size additive error. -/
theorem exists_root_compound (f : AlphaLabeling G n) (r : V) (t c : ℕ)
    (hn : n+1≤c) (ht : 16*c+16≤t) (wantLow : Bool) :
    ∃ hp : 0<2*t, ∃ F : AlphaLabeling (pendantGraph G r (2*t)) (n+2*t),
      (F.low (pendantTip (2*t) hp) ↔ wantLow=true) ∧
      Nat.dist (F.margin (pendantTip (2*t) hp)) (t/4)≤c ∧
      ∀ v,Nat.dist (F.margin (.inl v)) (t/4)≤2*c := by
  have hs : f.classSize r≤c := by
    have := f.cut_le
    unfold AlphaLabeling.classSize
    split_ifs <;> omega
  have hx := f.outward_add_inward r
  let ρ := t/4+f.inward r
  have hρ : c≤ρ := by dsimp [ρ]; omega
  have hroom : 2*ρ+2*c<f.classSize r+t := by dsimp [ρ]; omega
  obtain ⟨hp,F,hl,hclass,hout,hm⟩ := exists_compound_port f r t ρ c hn hρ hroom wantLow true
  have ho : F.outward (pendantTip (2*t) hp)=ρ := by simpa using hout
  have hf := F.outward_add_inward (pendantTip (2*t) hp)
  have hsmall : F.outward (pendantTip (2*t) hp)≤F.inward (pendantTip (2*t) hp) := by omega
  have htmargin : F.margin (pendantTip (2*t) hp)=ρ := by
    unfold AlphaLabeling.margin
    rw [Nat.min_eq_left hsmall,ho]
  refine ⟨hp,F,hl,?_,?_⟩
  · rw [htmargin]
    dsimp [ρ]
    simp only [Nat.dist]
    omega
  · intro v
    have hh := hm v
    dsimp [ρ] at hh
    simp only [Nat.dist] at hh ⊢
    omega

end ExactPath
