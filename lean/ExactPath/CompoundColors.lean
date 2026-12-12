import ExactPath.CompoundOffsets

namespace ExactPath
universe u v

namespace AlphaLabeling
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
  {n m : ℕ}

theorem low_adj_iff_not (f : AlphaLabeling G n) {x y : V} (hxy : G.Adj x y) :
    f.low x ↔ ¬f.low y := by
  have h := f.cross hxy
  unfold low
  omega

/-- Two bipartitions of a connected actual graph agree up to a global swap. -/
theorem low_relative_of_connected (f : AlphaLabeling G n) (F : AlphaLabeling H m)
    (e : G →g H) (hc : G.Connected) (r x : V) :
    (F.low (e x) ↔ F.low (e r)) ↔ (f.low x ↔ f.low r) := by
  have walk : ∀ {x y : V} (p : G.Walk x y),
      (F.low (e x) ↔ F.low (e y)) ↔ (f.low x ↔ f.low y) := by
    intro x y p
    induction p with
    | nil => tauto
    | @cons x y z hxy p ih =>
      have hf := f.low_adj_iff_not hxy
      have hF := F.low_adj_iff_not (e.map_rel hxy)
      tauto
  obtain ⟨p⟩ := hc x r
  exact walk p

/-- The color of each literal tail position is determined by its parity. -/
theorem pendant_low_parity (G : SimpleGraph V) (r : V) (l : ℕ)
    (F : AlphaLabeling (pendantGraph G r l) n) (i : Fin l) :
    F.low (.inr i) ↔ if i.val%2=0 then ¬F.low (.inl r) else F.low (.inl r) := by
  cases l with
  | zero => exact Fin.elim0 i
  | succ l =>
    induction i using Fin.induction with
    | zero =>
      simp only [Fin.val_zero,Nat.zero_mod,ite_true]
      exact F.low_adj_iff_not (by simp [pendantGraph])
    | @succ i ih =>
      have hadj : (pendantGraph G r (l+1)).Adj (.inr i.succ) (.inr i.castSucc) := by
        simp [pendantGraph,SimpleGraph.pathGraph_adj]
      have hc := F.low_adj_iff_not hadj
      simp only [Fin.val_succ,Fin.val_castSucc] at ih ⊢
      by_cases he : i.val%2=0
      · have hn : ¬(i.val+1)%2=0 := by omega
        simp only [he,if_true,hn,if_false] at ih ⊢
        tauto
      · have hn : (i.val+1)%2=0 := by omega
        simp only [he,if_false,hn,if_true] at ih ⊢
        tauto

/-- Every alpha labeling of an even pendant extension gives its old root and
new tip the same color, independently of how the labeling was constructed. -/
theorem even_pendant_low (G : SimpleGraph V) (r : V) (t : ℕ) (hp : 0<2*t)
    (F : AlphaLabeling (pendantGraph G r (2*t)) n) :
    F.low (pendantTip (2*t) hp) ↔ F.low (.inl r) := by
  have hlast : (pathLast hp).val%2≠0 := by simp only [pathLast]; omega
  simpa only [pendantTip,if_neg hlast] using F.pendant_low_parity G r (2*t) (pathLast hp)
end AlphaLabeling

/-- Compound entry realization also fixes the global cut and the color of
every old port. The connectedness premise is supplied by an actual seed tree. -/
theorem exists_compound_port_colors {V : Type u} {G : SimpleGraph V} {n : ℕ}
    (f : AlphaLabeling G n) (hG : G.Connected) (r : V) (t ρ c : ℕ)
    (hn : n+1≤c) (hmargin : c≤ρ)
    (hroom : 2*ρ+2*c<f.classSize r+t) (wantLow outwardEnd : Bool) :
    ∃ hp : 0<2*t, ∃ F : AlphaLabeling (pendantGraph G r (2*t)) (n+2*t),
      (F.low (pendantTip (2*t) hp) ↔ wantLow=true) ∧
      F.classSize (pendantTip (2*t) hp)=f.classSize r+t ∧
      F.outward (pendantTip (2*t) hp)=
        (if outwardEnd then ρ else f.classSize r+t-1-ρ) ∧
      (∀ v,Nat.dist (F.margin (.inl v)) ρ≤c) ∧
      F.cut=(if wantLow then f.classSize r+t else n+2*t+1-(f.classSize r+t)) ∧
      (∀ v,(F.low (.inl v) ↔ wantLow=true) ↔ (f.low v ↔ f.low r)) := by
  obtain ⟨hp,F,hl,hclass,hout,hm⟩ :=
    exists_compound_port f r t ρ c hn hmargin hroom wantLow outwardEnd
  refine ⟨hp,F,hl,hclass,hout,hm,?_,?_⟩
  · have hcut := F.cut_le
    change (if F.low (pendantTip (2*t) hp) then F.cut else n+2*t+1-F.cut)=_ at hclass
    cases wantLow with
    | false =>
      have hnot : ¬F.low (pendantTip (2*t) hp) := by simpa using hl
      rw [if_neg hnot] at hclass
      simp only [Bool.false_eq_true,if_false]
      omega
    | true =>
      have hy : F.low (pendantTip (2*t) hp) := by simpa using hl
      rw [if_pos hy] at hclass
      simpa using hclass
  · intro v
    let e : G →g pendantGraph G r (2*t) :=
      { toFun := Sum.inl, map_rel' := by intro x y h; exact h }
    have hh := f.low_relative_of_connected F e hG r v
    have ht := F.even_pendant_low G r t hp
    change (F.low (.inl v) ↔ F.low (.inl r)) ↔ _ at hh
    rw [← ht,hl] at hh
    exact hh

end ExactPath
