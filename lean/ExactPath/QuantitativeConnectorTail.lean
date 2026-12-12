import ExactPath.EvenTailOffsets
import ExactPath.ConnectorGraph

namespace ExactPath
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} {n m : ℕ}

/-- Normalize the marked side without changing its cardinality or offsets. -/
theorem exists_low_mark_classSize (g : AlphaLabeling H m) (w : W) :
    ∃ F : AlphaLabeling H m, F.low w ∧ F.classSize w=g.classSize w := by
  by_cases hw : g.low w
  · exact ⟨g,hw,rfl⟩
  · exact ⟨g.complement, by simpa using hw, by simp⟩

/-- Two even extensions realize an arbitrary sufficiently large high offset.
The tail length depends only on the marked color class, never on the other class. -/
theorem exists_quantitative_connector_tail (g : AlphaLabeling H m) (w : W)
    (s : ℕ) (hs : g.classSize w≤s) :
    ∃ p, 0<p ∧ p≤s ∧ ∀ q, s<q → ∃ hp : 0<2*p+2*q,
      ∃ F : AlphaLabeling (pendantGraph H w (2*p+2*q)) (m+(2*p+2*q)),
        (F.label (pendantTip (2*p+2*q) hp)).val=F.cut+s := by
  obtain ⟨g',hw,hsize⟩ := exists_low_mark_classSize g w
  let x := (g'.label w).val
  let y := g'.inward w
  let p := s-y
  have hsum : x+y+1=g'.cut := by
    have := g'.outward_add_inward w
    simpa only [AlphaLabeling.outward,AlphaLabeling.classSize,
      show (g'.label w).val<g'.cut from hw,if_true] using this
  have hbound : g'.cut≤s := by
    rw [←hsize] at hs
    simpa only [AlphaLabeling.classSize,show (g'.label w).val<g'.cut from hw,if_true] using hs
  have hp : x<p := by dsimp [p]; omega
  have hp0 : 0<2*p := by omega
  obtain ⟨E,hEc,hEe⟩ := exists_rank_preserving_even_pendant g' w hw p hp
  have hElo : (E.label (pendantTip (2*p) hp0)).val<E.cut := by
    rw [hEe,hEc]; dsimp [x] at hp; omega
  let D := E.invertBands
  have hDs : (D.label (pendantTip (2*p) hp0)).val=s := by
    change (E.invertBands.label _).val=s
    rw [AlphaLabeling.invertBands_label,if_pos hElo,hEc,hEe]
    dsimp [p,x] at *
    omega
  have hDlo : (D.label (pendantTip (2*p) hp0)).val<D.cut := by
    change E.invertBands.low _
    simpa only [AlphaLabeling.invertBands_low] using hElo
  refine ⟨p,by omega,by dsimp [p]; omega,?_⟩
  intro q hq
  obtain ⟨J,hJc,hJe⟩ := exists_rank_preserving_even_pendant D
    (pendantTip (2*p) hp0) hDlo q (by rw [hDs]; exact hq)
  let K := J.concatPendant H w (2*p) (2*q) hp0
  have hk : 0<2*p+2*q := by omega
  have hKs : (K.label (pendantTip (2*p+2*q) hk)).val=s := by
    change ((J.concatPendant H w (2*p) (2*q) hp0).label _).val=s
    rw [AlphaLabeling.concatPendant_tip H w (2*p) (2*q) hp0 (by omega),hJe,hDs]
  have hKlo : (K.label (pendantTip (2*p+2*q) hk)).val<K.cut := by
    change _<J.cut
    rw [hKs,hJc]
    rw [hDs] at hDlo
    omega
  have result : ∃ F : AlphaLabeling (pendantGraph H w (2*p+2*q)) (m+2*p+2*q),
      (F.label (pendantTip (2*p+2*q) hk)).val=F.cut+s := by
    refine ⟨K.invertBands.complement,?_⟩
    rw [invertBands_complement_low_offset K _ hKlo,hKs]
  refine ⟨hk,?_⟩
  rw [show m+2*p+2*q=m+(2*p+2*q) by omega] at result
  exact result

end ExactPath
