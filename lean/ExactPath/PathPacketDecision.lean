import ExactPath.PathPacketBoundaryFamily

namespace ExactPath.QuotientPacket
universe u
variable {I : Type u} {Q : SimpleGraph I} {r : I} [DecidableEq I]

namespace PathPacketScheme
variable {E : RootedEdgeEncoding Q r} (S : PathPacketScheme E)

/-- Executable ancestor propagation, bounded by the supplied strict rank. -/
def coordinateFuel (R : ℤ) : ℕ → I → ℤ
  | 0, _ => R
  | k+1, i => if hi : i=r then R else
      physicalTransmission (S.order (E.parent i)) (S.entry (E.parent i))
        (S.exitPort i hi) (coordinateFuel R k (E.parent i)) + S.shift i hi

theorem coordinateFuel_eq (R : ℤ) (k : ℕ) (i : I) (hk : E.rank i<k) :
    S.coordinateFuel R k i=S.coordinate R i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases hi : i=r
    · subst i; simp [coordinateFuel]
    · rw [coordinateFuel,dif_neg hi,S.coordinate_child R i hi]
      have hp := E.parent_lt i hi
      rw [ih (E.parent i) (by omega)]

def coordinateExec (R : ℤ) (i : I) : ℤ :=
  S.coordinateFuel R (E.rank i+1) i

@[simp] theorem coordinateExec_eq (R : ℤ) (i : I) :
    S.coordinateExec R i=S.coordinate R i :=
  S.coordinateFuel_eq R _ i (by omega)

variable [Fintype I]

/-- A finite computation on actual root ranks and actual propagated path endpoints. -/
def decideFeasible : Bool :=
  (List.range ((S.order r+1)/2)).any fun R =>
    decide (∀ i, 0≤S.coordinateExec (R:ℤ) i ∧
        S.coordinateExec (R:ℤ) i < (((S.order i+1)/2:ℕ):ℤ) ∧
        (S.order i:ℤ)≠4*S.coordinateExec (R:ℤ) i+1)

/-- The executable test is equivalent to existence of actual alpha-path states. -/
theorem decideFeasible_eq_true_iff : S.decideFeasible=true ↔ ∃ R,S.Feasible R := by
  simp only [decideFeasible,List.any_eq_true,List.mem_range,decide_eq_true_eq,coordinateExec_eq]
  constructor
  · rintro ⟨R,hR,h⟩
    exact ⟨(R:ℤ),(S.feasible_iff _).mpr h⟩
  · rintro ⟨R,h⟩
    have hh := (S.feasible_iff R).mp h
    have hr := hh r
    rw [S.coordinate_root] at hr
    rcases hr with ⟨hr,hu,hm⟩
    have he : (R.toNat:ℤ)=R := Int.toNat_of_nonneg hr
    refine ⟨R.toNat,by omega,?_⟩
    simpa only [he] using hh

end PathPacketScheme
end ExactPath.QuotientPacket
