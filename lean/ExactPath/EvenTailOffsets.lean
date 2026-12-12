import ExactPath.AlphaOffsets

namespace ExactPath
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

private theorem even_tail_low (f : AlphaLabeling G n) (r : V)
    (hr : (f.label r).val<f.cut) (t : ℕ) (ht : (f.label r).val<t) :
    ∃ F : AlphaLabeling (pendantGraph G r (2*t)) (n+2*t),
      F.cut=f.cut+t ∧
      (∀ v, (F.label (.inl v)).val=t+(f.label v).val) ∧
      (F.label (pendantTip (2*t) (by omega))).val=(f.label r).val := by
  obtain ⟨g,hc,hf,hl⟩ := exists_even_high_path t (f.label r).val ht
  have hn : n+(2*t-1)+1=n+2*t := by omega
  have hg := pendantGraph_eq_bridge G r (2*t) (by omega)
  have result : ∃ F : AlphaLabeling
      (bridgeGraph G (SimpleGraph.pathGraph (2*t)) r (pathFirst (by omega)))
      (n+(2*t-1)+1),
      F.cut=f.cut+t ∧
      (∀ v, (F.label (.inl v)).val=t+(f.label v).val) ∧
      (F.label (pendantTip (2*t) (by omega))).val=(f.label r).val := by
    refine ⟨f.blockJoin g r (pathFirst (by omega)) (by omega) hr, ?_, ?_, ?_⟩
    · change g.cut+f.cut=f.cut+t; omega
    · intro v
      change g.cut+(f.label v).val=t+(f.label v).val
      omega
    · change (if (g.label (pathLast (by omega))).val<g.cut
          then (g.label (pathLast (by omega))).val
          else (g.label (pathLast (by omega))).val+(n+1)) = _
      rw [hl,if_pos (by omega)]
  rw [hn,←hg] at result
  exact result

/-- Exact ordinary ranks of an even pendant extension, with either old side. -/
theorem exists_even_tail_ranks (f : AlphaLabeling G n) (r : V) (t : ℕ)
    (ht : f.outward r<t) :
    ∃ hp : 0<2*t, ∃ F : AlphaLabeling (pendantGraph G r (2*t)) (n+2*t),
      F.cut=f.cut+t ∧
      (∀ v, (F.label (.inl v)).val=t+(f.label v).val) ∧
      (F.label (pendantTip (2*t) hp)).val=
        if f.low r then (f.label r).val else (f.label r).val+2*t := by
  have hp : 0<2*t := by omega
  refine ⟨hp, ?_⟩
  by_cases hr : (f.label r).val<f.cut
  · obtain ⟨F,hc,ho,he⟩ := even_tail_low f r hr t
      (by simpa only [AlphaLabeling.outward,if_pos hr] using ht)
    exact ⟨F,hc,ho,by simpa only [AlphaLabeling.low,if_pos hr] using he⟩
  · have hrc : (f.complement.label r).val<f.complement.cut := by
      change (Fin.revPerm (f.label r)).val<n+1-f.cut
      rw [rev_value]
      have := (f.label r).isLt
      omega
    have htc : (f.complement.label r).val<t := by
      change (Fin.revPerm (f.label r)).val<t
      rw [rev_value]
      simpa only [AlphaLabeling.outward,if_neg hr] using ht
    obtain ⟨F,hc,ho,he⟩ := even_tail_low f.complement r hrc t htc
    refine ⟨F.complement, ?_, ?_, ?_⟩
    · change n+2*t+1-F.cut=f.cut+t
      change F.cut=n+1-f.cut+t at hc
      have := f.cut_le
      omega
    · intro v
      change (Fin.revPerm (F.label (.inl v))).val=t+(f.label v).val
      rw [rev_value,ho]
      change n+2*t-(t+(Fin.revPerm (f.label v)).val)=_
      rw [rev_value]
      have := (f.label v).isLt
      omega
    · change (Fin.revPerm (F.label (pendantTip (2*t) hp))).val= _
      rw [rev_value,he]
      change n+2*t-(Fin.revPerm (f.label r)).val = _
      rw [rev_value]
      simp only [AlphaLabeling.low,if_neg hr]
      have := (f.label r).isLt
      omega

/-- Exact two-band offset laws used in all compound-piece constructions. -/
theorem exists_even_tail_offsets (f : AlphaLabeling G n) (r : V) (t : ℕ)
    (ht : f.outward r<t) :
    ∃ hp : 0<2*t, ∃ F : AlphaLabeling (pendantGraph G r (2*t)) (n+2*t),
      F.cut=f.cut+t ∧
      (∀ v, (F.low (.inl v) ↔ f.low v) ∧
        F.outward (.inl v)=f.outward v+t ∧
        F.inward (.inl v)=f.inward v ∧
        F.classSize (.inl v)=f.classSize v+t) ∧
      (F.low (pendantTip (2*t) hp) ↔ f.low r) ∧
      F.outward (pendantTip (2*t) hp)=f.outward r ∧
      F.classSize (pendantTip (2*t) hp)=f.classSize r+t := by
  obtain ⟨hp,F,hc,ho,he⟩ := exists_even_tail_ranks f r t ht
  refine ⟨hp,F,hc,?_,?_,?_,?_⟩
  · intro v
    have hv := (f.label v).isLt
    have hcut := f.cut_le
    simp only [AlphaLabeling.low,AlphaLabeling.inward,AlphaLabeling.outward,
      AlphaLabeling.classSize,ho,hc]
    split_ifs <;> omega
  all_goals
    have hv := (f.label r).isLt
    have hcut := f.cut_le
    simp only [AlphaLabeling.low,AlphaLabeling.outward,AlphaLabeling.classSize,he,hc]
    split_ifs <;> omega

end ExactPath
