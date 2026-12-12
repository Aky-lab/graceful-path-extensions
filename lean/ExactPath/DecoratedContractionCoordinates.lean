import ExactPath.DecoratedContractionAssembly

namespace ExactPath.DecoratedContraction
attribute [local instance] Classical.propDecidable
open PacketContraction

 theorem lengthIso_coordinates (S : Skeleton) {a b : S.Group → ℕ} (h : a=b)
    (x : Σe,Fin (a e)) :
    (S.lengthIso h x).1=x.1 ∧ (S.lengthIso h x).2.val=x.2.val := by
  subst b
  exact ⟨rfl,rfl⟩

 theorem reassemble_central_coordinate (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c=none) (k : D.E → ℕ) (w : ∀e,Fin (k e) → ℕ)
    (hw : ∀e i,0<w e i) (hsum : ∀e,∑i,w e i=centralLengths D c e)
    (x : (centralSkeleton D c hc).PieceVertex k w) :
    centralVertex D c (PacketContraction.reassembleIso D c hc k w hw hsum x)=
      (centralSkeleton D c hc).lengthIso (funext hsum) ((centralSkeleton D c hc).flatten k w x) := by
  exact (centralVertexEquiv D c).apply_symm_apply _

 theorem reassemble_coordinate_values (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c=none) (k : D.E → ℕ) (w : ∀e,Fin (k e) → ℕ)
    (hw : ∀e i,0<w e i) (hsum : ∀e,∑i,w e i=centralLengths D c e)
    (e : D.E) (i : Fin (k e)) (x : Fin (w e i)) :
    (centralVertex D c (PacketContraction.reassembleIso D c hc k w hw hsum ⟨⟨e,i⟩,x⟩)).1=e ∧
    (centralVertex D c (PacketContraction.reassembleIso D c hc k w hw hsum ⟨⟨e,i⟩,x⟩)).2.val=
      (finSigmaFinEquiv ⟨i,x⟩).val := by
  rw [reassemble_central_coordinate]
  exact lengthIso_coordinates _ _ _

 theorem reassemble_root_iff (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c=none) (k : D.E → ℕ) (w : ∀e,Fin (k e) → ℕ)
    (hw : ∀e i,0<w e i) (hsum : ∀e,∑i,w e i=centralLengths D c e)
    (e : D.E) (i : Fin (k e)) (x : Fin (w e i)) :
    PacketContraction.reassembleIso D c hc k w hw hsum ⟨⟨e,i⟩,x⟩=none ↔
      e=c ∧ i.val=0 ∧ x.val=0 := by
  rw [← (centralVertexEquiv D c).injective.eq_iff]
  change centralVertex D c _=centralVertex D c none ↔ _
  rw [Skeleton.sigmaFin_eq_iff]
  have hh := reassemble_coordinate_values D c hc k w hw hsum e i x
  rw [hh.2,hh.1]
  change e=c ∧ (finSigmaFinEquiv ⟨i,x⟩).val=0 ↔ _
  rw [coordinate_zero_iff (w e) (hw e)]

 theorem reassemble_child_iff (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c=none) (k : D.E → ℕ) (w : ∀e,Fin (k e) → ℕ)
    (hw : ∀e i,0<w e i) (hsum : ∀e,∑i,w e i=centralLengths D c e)
    (e f : D.E) (i : Fin (k e)) (x : Fin (w e i)) :
    PacketContraction.reassembleIso D c hc k w hw hsum ⟨⟨e,i⟩,x⟩=D.originalVertex (some f) ↔
      e=f ∧ i.val+1=k e ∧ x.val+1=w e i := by
  classical
  rw [← (centralVertexEquiv D c).injective.eq_iff]
  change centralVertex D c _=centralVertex D c (D.originalVertex (some f)) ↔ _
  rw [Skeleton.sigmaFin_eq_iff]
  have hh := reassemble_coordinate_values D c hc k w hw hsum e i x
  rw [hh.2,hh.1]
  change (e=f ∧ (finSigmaFinEquiv ⟨i,x⟩).val=D.length f-1+(if f=c then 1 else 0)) ↔ _
  by_cases he : e=f
  · subst f
    simp only [true_and]
    have hp := D.positive e
    have hs := hsum e
    have hc' : D.length e-1+(if e=c then 1 else 0)+1=∑j,w e j := by
      rw [hs]
      unfold centralLengths
      split_ifs <;> omega
    have hev : (finSigmaFinEquiv ⟨i,x⟩).val=D.length e-1+(if e=c then 1 else 0) ↔
        (finSigmaFinEquiv ⟨i,x⟩).val+1=∑j,w e j := by omega
    rw [hev,coordinate_last_iff (w e) (hw e)]
  · simp [he]

/-- Every non-root source coordinate is recovered by its literal group and
prefix position. This also records ordinary packet interiors. -/
 theorem reassemble_position_iff (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c=none) (k : D.E → ℕ) (w : ∀e,Fin (k e) → ℕ)
    (hw : ∀e i,0<w e i) (hsum : ∀e,∑i,w e i=centralLengths D c e)
    (e f : D.E) (i : Fin (k e)) (x : Fin (w e i)) (j : Fin (D.length f)) :
    PacketContraction.reassembleIso D c hc k w hw hsum ⟨⟨e,i⟩,x⟩=some ⟨f,j⟩ ↔
      e=f ∧ packetPrefix (w e) i+x.val=j.val+(if f=c then 1 else 0) := by
  classical
  rw [← (centralVertexEquiv D c).injective.eq_iff]
  change centralVertex D c _=centralVertex D c (some ⟨f,j⟩) ↔ _
  rw [Skeleton.sigmaFin_eq_iff]
  have hh := reassemble_coordinate_values D c hc k w hw hsum e i x
  rw [hh.2,hh.1]
  change (e=f ∧ (finSigmaFinEquiv ⟨i,x⟩).val=j.val+(if f=c then 1 else 0)) ↔ _
  rw [coordinate_eq_prefix]

end ExactPath.DecoratedContraction
