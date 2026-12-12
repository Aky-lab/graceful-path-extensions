import ExactPath.ComponentMinorPatternMap

/-! # Exact local minor-edge identities in the induced fine quotient -/
namespace ExactPath.ComponentMinorPattern
open ComponentSubdivision ComponentQuotient
universe u
variable {V : Type u} (G : SimpleGraph V) (F K : Set (Sym2 V)) (hFK : F ⊆ K)
  (hG : G.IsAcyclic) (hK : K ⊆ G.edgeSet) (c : Component G F)

/-- A local designated edge becomes its actual selected fine-quotient edge. -/
def edgeMap (e : minorSites G F K c) : (coarseGroupGraph G F K hFK c).edgeSet :=
  ⟨e.val.map (fineVertex G F K hFK c),by
    rcases e with ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y => exact quotient_adj_of_selected G K hG hK he⟩

 theorem edgeMap_injective : Function.Injective (edgeMap G F K hFK hG hK c) := by
  intro e f h
  apply Subtype.ext
  apply Sym2.map.injective Subtype.val_injective
  apply selected_edge_map_injective G K hG hK e.property f.property
  have hh := congrArg (fun z : (coarseGroupGraph G F K hFK c).edgeSet =>
    z.val.map Subtype.val) h
  change (e.val.map (fineVertex G F K hFK c)).map Subtype.val=
    (f.val.map (fineVertex G F K hFK c)).map Subtype.val at hh
  simpa only [Sym2.map_map] using hh

 theorem edgeMap_surjective : Function.Surjective (edgeMap G F K hFK hG hK c) := by
  rintro ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨x,y,hxy,hsel,hx,hy⟩ :=
      (quotient_adj_iff_exists_original G K hG hK a.val b.val).mp he
    have hxc : componentOf G F x=c := (congrArg (coarseMap G F K hFK) hx).trans a.property
    have hyc : componentOf G F y=c := (congrArg (coarseMap G F K hFK) hy).trans b.property
    let vx : Fiber G F c := ⟨x,hxc⟩
    let vy : Fiber G F c := ⟨y,hyc⟩
    have ha : fineVertex G F K hFK c vx=a := Subtype.ext hx
    have hb : fineVertex G F K hFK c vy=b := Subtype.ext hy
    refine ⟨⟨s(vx,vy),hsel⟩,Subtype.ext ?_⟩
    change s(fineVertex G F K hFK c vx,fineVertex G F K hFK c vy)=s(a,b)
    rw [ha,hb]

/-- Local varying sites and the actual induced quotient's edges are bijective. -/
noncomputable def edgeEquiv : minorSites G F K c ≃ (coarseGroupGraph G F K hFK c).edgeSet :=
  Equiv.ofBijective _ ⟨edgeMap_injective G F K hFK hG hK c,
    edgeMap_surjective G F K hFK hG hK c⟩

@[simp] theorem edgeEquiv_val (e : minorSites G F K c) :
    (edgeEquiv G F K hFK hG hK c e).val=e.val.map (fineVertex G F K hFK c) := rfl

end ExactPath.ComponentMinorPattern
