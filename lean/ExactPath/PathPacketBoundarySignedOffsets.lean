import ExactPath.PathPacketBoundaryNested

namespace ExactPath.QuotientPacket
open ExactPath.PathPacketBoundary

/-- Arbitrary signed corrections are covered by the same actual-graph decision:
choose one common parameter shift, retaining all endpoint incidences, side
choices and the vacancy assignment. Only finitely many initial parameters are
omitted, and the limiting root slopes remain 0 and 1. -/
theorem signed_offset_schemes_eventual
    {h : ℕ} {Q : SimpleGraph (Fin (h+1))} {r : Fin (h+1)}
    (E : RootedEdgeEncoding Q r) (d : Fin (h+1) → ℤ)
    (firstLow entry : Fin (h+1) → Bool) (exitPort : ∀ i,i≠r → Bool)
    (assignment : Q.edgeSet ≃ Fin h) :
    ∃ A : ℕ,∃ S : NestedPathScheme E,
      S.firstLow=firstLow ∧ S.entry=entry ∧ S.exitPort=exitPort ∧ S.assignment=assignment ∧
      (∀ a i,(S.grow a).order i=(2*((A+a:ℕ):ℤ)+d i).toNat) ∧
      (Eventually (fun a => ∃ R,(S.grow a).Feasible R) ∨
        Eventually (fun a => ¬∃ R,(S.grow a).Feasible R)) ∧
      (Eventually (fun a => ∃ R,(S.grow a).Feasible R) ↔
        ∃ t c : ℤ,(t=0 ∨ t=1) ∧
          Eventually (fun a => (S.grow a).Feasible (t*((A+a:ℕ):ℤ)+c))) := by
  obtain ⟨A,k,hk,horder⟩ := signed_order_offsets_tail d
  let S : NestedPathScheme E := ⟨k,hk,firstLow,entry,exitPort,assignment⟩
  refine ⟨A,S,rfl,rfl,rfl,rfl,?_,S.grow_eventually_all_or_none,?_⟩
  · intro a i
    exact (horder a i).symm
  · rw [S.grow_eventual_two_slope]
    constructor
    · rintro ⟨t,c,ht,hh⟩
      refine ⟨t,c-t*(A:ℤ),ht,?_⟩
      apply eventually_mono hh
      intro a ha
      convert ha using 1 <;> push_cast <;> ring
    · rintro ⟨t,c,ht,hh⟩
      refine ⟨t,t*(A:ℤ)+c,ht,?_⟩
      apply eventually_mono hh
      intro a ha
      convert ha using 1 <;> push_cast <;> ring

end ExactPath.QuotientPacket
