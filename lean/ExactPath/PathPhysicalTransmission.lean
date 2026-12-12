import ExactPath.PathEndpointExact

namespace ExactPath.QuotientPacket

/-- Exact transmission between actual endpoint coordinates. Using the same
endpoint preserves its coordinate; distinct odd-path endpoints reflect it. -/
def physicalTransmission (n : ℕ) (p q : Bool) (x : ℤ) : ℤ :=
  if p=q ∨ n%2=0 then x else (((n+1)/2:ℕ):ℤ)-1-x

 theorem PathState.transmission {n : ℕ} {hn : 0<n} {firstLow : Bool}
    (F : PathState n hn firstLow) (p q : Bool) :
    (F.coord q:ℤ)=physicalTransmission n p q (F.coord p) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  by_cases hmod : (m+1)%2=0
  · have hm : m%2=1 := by omega
    have he := even_path_physical_endpoint_eq F.indexing hm
    cases p <;> cases q <;>
      simp only [physicalTransmission,hmod,or_true,if_true,PathState.coord,
        pathTip,Bool.false_eq_true,if_false,if_true]
    all_goals first | rfl | exact_mod_cast he | exact_mod_cast he.symm
  · have hm : m%2=0 := by omega
    have hs := (odd_path_physical_endpoint_sum F.indexing hm).1
    change physicalIndex (F.indexing.vertex (pathFirst hn)) +
      physicalIndex (F.indexing.vertex (pathLast hn))=(m+2)/2-1 at hs
    have hw : 0<(m+2)/2 := by omega
    cases p <;> cases q <;>
      simp only [physicalTransmission,hmod,or_false,Bool.false_eq_true,Bool.true_eq_false,
        if_true,if_false,PathState.coord,pathTip]
    all_goals first | rfl | omega

/-- The physical transmission map is always affine of slope one or minus one. -/
 theorem physicalTransmission_involutive (n : ℕ) (p q : Bool) (x : ℤ) :
    physicalTransmission n q p (physicalTransmission n p q x)=x := by
  unfold physicalTransmission
  by_cases h : p=q
  · simp [h]
  · have h' : q≠p := Ne.symm h
    simp only [h,h',false_or]
    split_ifs <;> ring

 theorem physicalTransmission_identity (n : ℕ) (p : Bool) (x : ℤ) :
    physicalTransmission n p p x=x := by simp [physicalTransmission]

end ExactPath.QuotientPacket
