import ExactPath.ValleyPatternDegrees
import ExactPath.ValleyPatternSpineExtension

/-! # Normalize a nonempty actual spine to leaf endpoints -/
namespace ExactPath.ValleyPattern
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G)

def PendantsInherited (R : Spine G) : Prop :=
  ∀ w : R.Off, ∃ v : P.Off, v.val = w.val ∧ P.attachment G v = R.attachment G w

 theorem pendantsInherited_refl : PendantsInherited G P P := fun v => ⟨v,rfl,rfl⟩

 theorem pendantsInherited_trans {Q R : Spine G}
    (hPQ : PendantsInherited G P Q) (hQR : PendantsInherited G Q R) :
    PendantsInherited G P R := by
  intro w
  obtain ⟨v,hv,ha⟩ := hQR w
  obtain ⟨u,hu,hb⟩ := hPQ v
  exact ⟨u,hu.trans hv,hb.trans ha⟩

 theorem reverse_pendants_inherited : PendantsInherited G P (reverseSpine G P) := by
  intro w
  have hn : w.val ∉ P.walk.support := by simpa [reverseSpine] using w.property
  let v : P.Off := ⟨w.val,hn⟩
  exact ⟨v,rfl,(reverseSpine G P).neighbor_eq_attachment G w (P.attachment_adj G v)⟩

/-- Extending by an actual pendant, only when necessary, makes the first
endpoint a leaf and leaves the second endpoint unchanged. -/
theorem exists_left_leaf_spine (hT : G.IsTree) (hlen : 0 < P.walk.length) :
    ∃ R : Spine G, G.degree R.left = 1 ∧ R.right = P.right ∧
      0 < R.walk.length ∧ PendantsInherited G P R ∧ P.walk.support.Sublist R.walk.support := by
  classical
  by_cases hl : G.degree P.left = 1
  · exact ⟨P,hl,rfl,hlen,pendantsInherited_refl G P,List.Sublist.refl _⟩
  · have hex : ∃ v : P.Off, P.attachment G v = P.left := by
      by_contra hn
      push_neg at hn
      exact hl (left_degree_eq_one G P hT hlen hn)
    obtain ⟨v,hv⟩ := hex
    refine ⟨extendLeft G P v hv,extendLeft_degree G P v hv,rfl,?_,?_,?_⟩
    · simp [extendLeft]
    · exact extendLeft_pendant_inherited G P v hv
    · exact (List.Sublist.refl _).cons v.val

/-- Every nonempty actual caterpillar spine can be extended to leaf endpoints.
No remaining side edge is new: its original vertex and attachment are retained. -/
theorem exists_leaf_spine (hT : G.IsTree) (hlen : 0 < P.walk.length) :
    ∃ R : Spine G, G.degree R.left = 1 ∧ G.degree R.right = 1 ∧
      0 < R.walk.length ∧ PendantsInherited G P R ∧ P.walk.support.Sublist R.walk.support := by
  obtain ⟨Q,hQl,hQr,hQpos,hPQ,hsubPQ⟩ := exists_left_leaf_spine G P hT hlen
  have hrev : 0 < (reverseSpine G Q).walk.length := by simpa [reverseSpine] using hQpos
  obtain ⟨R,hRl,hRr,hRpos,hQR,hsubQR⟩ := exists_left_leaf_spine G (reverseSpine G Q) hT hrev
  refine ⟨reverseSpine G R,?_,hRl,?_,?_,?_⟩
  · change G.degree R.right = 1
    rw [hRr]
    exact hQl
  · simpa [reverseSpine] using hRpos
  · exact pendantsInherited_trans G P hPQ
      (pendantsInherited_trans G Q (reverse_pendants_inherited G Q)
        (pendantsInherited_trans G (reverseSpine G Q) hQR (reverse_pendants_inherited G R)))
  · apply hsubPQ.trans
    have hh := hsubQR.reverse
    simpa [reverseSpine] using hh

end ExactPath.ValleyPattern
