import ExactPath.TipGapMiddleCertificates
import ExactPath.TipGapEndpointBounds

namespace ExactPath.TipGap

/-- The only possible positions of the degree-five vertex are 0,1,8,9.
The middle-rank certificates fix the endpoints of the compulsory length-nine
edge before enumerating the remaining three core ranks. -/
theorem no_middle_core (c : Core) (hc : CoreGraceful c)
    (hlo : 2 ≤ (c 0).val) (hhi : (c 0).val < 5)
    (hmax : 9 ∈ coreLengths c id) : False := by
  have hv : c = ![c 0,c 1,c 2,c 3,c 4,c 5] := by funext i; fin_cases i <;> rfl
  have hc' : CoreGraceful ![c 0,c 1,c 2,c 3,c 4,c 5] := hv ▸ hc
  have ha : c 0 = 2 ∨ c 0 = 3 ∨ c 0 = 4 := by
    have hvv : (c 0).val=2 ∨ (c 0).val=3 ∨ (c 0).val=4 := by omega
    rcases hvv with h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  simp only [coreLengths, id_eq, List.mem_cons, List.not_mem_nil, or_false] at hmax
  rcases hmax with hab | hbc | hbd | hcu | hdr
  · rcases distance_nine_endpoints hab.symm with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] at hlo hhi <;> norm_num at *
  · rcases distance_nine_endpoints hbc.symm with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · rw [hi,hj] at hc'
      rcases ha with ha | ha | ha
      · rw [ha] at hc'
        exact middle2BC0 _ _ _ hc'
      · rw [ha] at hc'
        exact middle3BC0 _ _ _ hc'
      · rw [ha] at hc'
        exact middle4BC0 _ _ _ hc'
    · rw [hi,hj] at hc'
      rcases ha with ha | ha | ha
      · rw [ha] at hc'
        exact middle2BC1 _ _ _ hc'
      · rw [ha] at hc'
        exact middle3BC1 _ _ _ hc'
      · rw [ha] at hc'
        exact middle4BC1 _ _ _ hc'
  · rcases distance_nine_endpoints hbd.symm with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · rw [hi,hj] at hc'
      rcases ha with ha | ha | ha
      · rw [ha] at hc'
        exact middle2BD0 _ _ _ hc'
      · rw [ha] at hc'
        exact middle3BD0 _ _ _ hc'
      · rw [ha] at hc'
        exact middle4BD0 _ _ _ hc'
    · rw [hi,hj] at hc'
      rcases ha with ha | ha | ha
      · rw [ha] at hc'
        exact middle2BD1 _ _ _ hc'
      · rw [ha] at hc'
        exact middle3BD1 _ _ _ hc'
      · rw [ha] at hc'
        exact middle4BD1 _ _ _ hc'
  · rcases distance_nine_endpoints hcu.symm with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · rw [hi,hj] at hc'
      rcases ha with ha | ha | ha
      · rw [ha] at hc'
        exact middle2Cu0 _ _ _ hc'
      · rw [ha] at hc'
        exact middle3Cu0 _ _ _ hc'
      · rw [ha] at hc'
        exact middle4Cu0 _ _ _ hc'
    · rw [hi,hj] at hc'
      rcases ha with ha | ha | ha
      · rw [ha] at hc'
        exact middle2Cu1 _ _ _ hc'
      · rw [ha] at hc'
        exact middle3Cu1 _ _ _ hc'
      · rw [ha] at hc'
        exact middle4Cu1 _ _ _ hc'
  · rcases distance_nine_endpoints hdr.symm with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · rw [hi,hj] at hc'
      rcases ha with ha | ha | ha
      · rw [ha] at hc'
        exact middle2Dr0 _ _ _ hc'
      · rw [ha] at hc'
        exact middle3Dr0 _ _ _ hc'
      · rw [ha] at hc'
        exact middle4Dr0 _ _ _ hc'
    · rw [hi,hj] at hc'
      rcases ha with ha | ha | ha
      · rw [ha] at hc'
        exact middle2Dr1 _ _ _ hc'
      · rw [ha] at hc'
        exact middle3Dr1 _ _ _ hc'
      · rw [ha] at hc'
        exact middle4Dr1 _ _ _ hc'

theorem graceful_no_middle (f : GracefulLabeling tenGraph 9)
    (hlo : 2 ≤ (f.label 0).val) (hhi : (f.label 0).val < 5) : False := by
  have hc := graceful_core f
  apply no_middle_core (coreOf f.label) hc hlo hhi
  obtain ⟨e,he,_⟩ := f.unique_edge_length (d:=9) (by omega) (by omega)
  obtain ⟨i,rfl⟩ := tenEdgeEquiv.surjective e
  have hm : 9 ∈ oldLengths (coreOf f.label) id := by
    apply (oldLengths_perm f.label id).mem_iff.mpr
    apply List.mem_ofFn.mpr
    exact ⟨i,he⟩
  rcases List.mem_append.mp hm with hcore | hleaf
  · exact hcore
  · obtain ⟨v,_,hv⟩ := List.mem_map.mp hleaf
    change Nat.dist (f.label 0).val v.val = 9 at hv
    rcases distance_nine_endpoints hv with ⟨h,_⟩|⟨h,_⟩ <;>
      rw [h] at hlo hhi <;> norm_num at *

end ExactPath.TipGap
