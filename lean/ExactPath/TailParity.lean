import ExactPath.TailAmplification

namespace ExactPath
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- Odd-order auxiliary paths with a chosen high first endpoint. -/
theorem exists_odd_high_path (t y : ℕ) (hy : 2*y<t) :
    ∃ g : AlphaLabeling (SimpleGraph.pathGraph (2*t+1)) (2*t),
      g.cut=t ∧ (g.label (pathFirst (by omega))).val=t+y ∧
      (g.label (pathLast (by omega))).val=2*t-y := by
  obtain ⟨g,hc,hf,hl⟩ := exists_odd_alpha_labeling_path t (t-y) (by omega)
    (Or.inr (by omega))
  refine ⟨g.complement, ?_, ?_, ?_⟩
  · change 2*t+1-g.cut=t
    omega
  · change (Fin.revPerm (g.label (pathFirst (by omega)))).val=t+y
    rw [rev_value,hf]
    omega
  · change (Fin.revPerm (g.label (pathLast (by omega)))).val=2*t-y
    rw [rev_value,hl]
    omega

/-- An odd pendant path changes its far tip's side relative to the attachment.
After complementation the old high vertex and new far tip are both low. -/
theorem exists_parity_changed_pendant (f : AlphaLabeling G n) (u r : V)
    (hr : (f.label r).val<f.cut) (hu : f.cut≤(f.label u).val) :
    ∃ k, ∃ hk : 0<k, ∃ F : AlphaLabeling (pendantGraph G r k) (n+k),
      (F.label (.inl u)).val<F.cut ∧
      (F.label (pendantTip k hk)).val<F.cut := by
  let t := 2*(f.label r).val+1
  have ht : 2*(f.label r).val<t := by dsimp [t]; omega
  obtain ⟨g,hc,hf,hl⟩ := exists_odd_high_path t (f.label r).val ht
  let F := (f.blockJoin g r (pathFirst (by omega)) (by omega) hr).complement
  refine ⟨2*t+1, by omega, ?_⟩
  have hgraph := pendantGraph_eq_bridge G r (2*t+1) (by omega)
  have result : ∃ F : AlphaLabeling
      (bridgeGraph G (SimpleGraph.pathGraph (2*t+1)) r (pathFirst (by omega)))
      (n+2*t+1),
      (F.label (.inl u)).val<F.cut ∧
      (F.label (pendantTip (2*t+1) (by omega))).val<F.cut := by
    refine ⟨F, ?_, ?_⟩
    · change (Fin.revPerm _).val < n+2*t+1+1-(g.cut+f.cut)
      rw [rev_value]
      change n+2*t+1-(g.cut+(f.label u).val) < _
      have hfcut := f.cut_le
      have huval := (f.label u).isLt
      omega
    · change (Fin.revPerm _).val < n+2*t+1+1-(g.cut+f.cut)
      rw [rev_value]
      change n+2*t+1-(if (g.label (pathLast (by omega))).val<g.cut
        then (g.label (pathLast (by omega))).val
        else (g.label (pathLast (by omega))).val+(n+1)) < _
      rw [hl,if_neg (by omega)]
      have hfcut := f.cut_le
      have hrval := (f.label r).isLt
      omega
  rw [hgraph]
  simpa only [Nat.add_assoc] using result

/-- Any given old vertex can be placed on the same low side as the far tip
of a newly appended nonempty path. -/
theorem exists_low_tip_pendant (f : AlphaLabeling G n) (u r : V) :
    ∃ k, ∃ hk : 0<k, ∃ F : AlphaLabeling (pendantGraph G r k) (n+k),
      (F.label (.inl u)).val<F.cut ∧
      (F.label (pendantTip k hk)).val<F.cut := by
  have lowCase : ∀ f : AlphaLabeling G n, (f.label r).val<f.cut →
      ∃ k, ∃ hk : 0<k, ∃ F : AlphaLabeling (pendantGraph G r k) (n+k),
        (F.label (.inl u)).val<F.cut ∧
        (F.label (pendantTip k hk)).val<F.cut := by
    intro f hr
    by_cases hu : (f.label u).val<f.cut
    · obtain ⟨F,hc,hold,htip⟩ := exists_amplified_pendant f r hr
        ((f.label r).val+1) (by omega)
      refine ⟨2*((f.label r).val+1), by omega, F, ?_, ?_⟩
      · rw [hold u hu,hc]
        omega
      · rw [htip,hc]
        omega
    · exact exists_parity_changed_pendant f u r hr (by omega)
  by_cases hr : (f.label r).val<f.cut
  · exact lowCase f hr
  · apply lowCase f.complement
    change (Fin.revPerm (f.label r)).val<n+1-f.cut
    rw [rev_value]
    have hv := (f.label r).isLt
    omega

end ExactPath
