import ExactPath.TailConcatenation
import ExactPath.BlockJoin
import ExactPath.BandInversion

/-! Lengthen an actual pendant path while controlling the old ranks. -/
namespace ExactPath
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- An even outer path starts at any prescribed high-band offset. -/
theorem exists_even_high_path (t y : ℕ) (hy : y<t) :
    ∃ g : AlphaLabeling (SimpleGraph.pathGraph (2*t)) (2*t-1),
      g.cut=t ∧ (g.label (pathFirst (by omega))).val=t+y ∧
      (g.label (pathLast (by omega))).val=y := by
  obtain ⟨g,hc,hf,hl⟩ := exists_even_alpha_labeling_path t (t-1-y) (by omega)
  refine ⟨g.complement, ?_, ?_, ?_⟩
  · change 2*t-1+1-g.cut=t
    omega
  · change (Fin.revPerm (g.label (pathFirst (by omega)))).val=t+y
    rw [rev_value, hf]
    omega
  · change (Fin.revPerm (g.label (pathLast (by omega)))).val=y
    rw [rev_value, hl]
    omega

/-- Appending an even outer path and reversing the two bands fixes every old
low rank after reflection, while the new far tip can be made arbitrarily large. -/
theorem exists_amplified_pendant (f : AlphaLabeling G n) (r : V)
    (hr : (f.label r).val<f.cut) (t : ℕ) (ht : (f.label r).val<t) :
    ∃ F : AlphaLabeling (pendantGraph G r (2*t)) (n+2*t),
      F.cut=f.cut+t ∧
      (∀ v, (f.label v).val<f.cut →
        (F.label (.inl v)).val=f.cut-1-(f.label v).val) ∧
      (F.label (pendantTip (2*t) (by omega))).val=f.cut+t-1-(f.label r).val := by
  obtain ⟨g,hc,hf,hl⟩ := exists_even_high_path t (f.label r).val ht
  let F := (f.blockJoin g r (pathFirst (by omega)) (by omega) hr).invertBands
  have hnum : n+(2*t-1)+1=n+2*t := by omega
  have hgraph := pendantGraph_eq_bridge G r (2*t) (by omega)
  have result : ∃ F : AlphaLabeling
      (bridgeGraph G (SimpleGraph.pathGraph (2*t)) r (pathFirst (by omega)))
      (n+(2*t-1)+1),
      F.cut=f.cut+t ∧
      (∀ v, (f.label v).val<f.cut →
        (F.label (.inl v)).val=f.cut-1-(f.label v).val) ∧
      (F.label (pendantTip (2*t) (by omega))).val=f.cut+t-1-(f.label r).val := by
    refine ⟨F, ?_, ?_, ?_⟩
    · change g.cut+f.cut=f.cut+t
      omega
    · intro v hv
      change (if g.cut+(f.label v).val<g.cut+f.cut
        then g.cut+f.cut-1-(g.cut+(f.label v).val)
        else _) = _
      rw [if_pos (by omega)]
      omega
    · change (if (if (g.label (pathLast (by omega))).val<g.cut
            then (g.label (pathLast (by omega))).val
            else (g.label (pathLast (by omega))).val+(n+1)) < g.cut+f.cut
          then g.cut+f.cut-1-(if (g.label (pathLast (by omega))).val<g.cut
            then (g.label (pathLast (by omega))).val
            else (g.label (pathLast (by omega))).val+(n+1))
          else _) = _
      simp only [hl, if_pos (show (f.label r).val<g.cut by omega)]
      rw [if_pos (by omega)]
      omega
  rw [hnum,←hgraph] at result
  exact result

end ExactPath
