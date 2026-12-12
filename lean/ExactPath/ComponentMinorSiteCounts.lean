import ExactPath.ComponentMinorPatternLeaves
import ExactPath.ComponentSubdivisionSeeds

/-! # Exact partition of designated sites into major and component-minor sites -/
noncomputable section
namespace ExactPath.ComponentMinorPattern
open ComponentSubdivision ComponentQuotient
universe u
variable {V : Type u} (G : SimpleGraph V) (F K : Set (Sym2 V))
    (hFK : F⊆K) (hK : K⊆G.edgeSet)

def sitePartitionMap : ((Σ c : Component G F,actualSites G F K c) ⊕ F) → K
  | .inl ⟨c,e⟩ => ⟨(seedEdge G F c e.val).val,e.property⟩
  | .inr e => ⟨e.val,hFK e.property⟩

variable [Finite V] (hG : G.IsTree)
include hFK hK hG

theorem sitePartitionMap_injective : Function.Injective (sitePartitionMap G F K hFK) := by
  classical
  let P := Cut.ofTree G F hG (hFK.trans hK)
  intro x y h
  rcases x with ⟨c,e⟩ | e <;> rcases y with ⟨d,f⟩ | f
  · have hh : P.edgePartition hG.isAcyclic (hFK.trans hK) (.inl ⟨c,e.val⟩)=
        P.edgePartition hG.isAcyclic (hFK.trans hK) (.inl ⟨d,f.val⟩) :=
      Subtype.ext (congrArg (fun z : K => z.val) h)
    have hs := Sum.inl.inj ((P.edgePartition hG.isAcyclic (hFK.trans hK)).injective hh)
    have hcd : c=d := congrArg Sigma.fst hs
    subst d
    have hef : e.val=f.val := by simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using hs
    have he : e=f := Subtype.ext hef
    subst f
    rfl
  · exfalso
    apply seedEdge_not_selected G F hG.isAcyclic c e.val
    have he : (seedEdge G F c e.val).val=f.val := congrArg Subtype.val h
    rw [he]
    exact f.property
  · exfalso
    apply seedEdge_not_selected G F hG.isAcyclic d f.val
    have he : (seedEdge G F d f.val).val=e.val := congrArg Subtype.val h.symm
    rw [he]
    exact e.property
  · have he : e.val=f.val := congrArg (fun z : K => z.val) h
    exact congrArg Sum.inr (Subtype.ext he)

theorem sitePartitionMap_surjective : Function.Surjective (sitePartitionMap G F K hFK) := by
  classical
  let P := Cut.ofTree G F hG (hFK.trans hK)
  intro e
  by_cases he : e.val∈F
  · exact ⟨.inr ⟨e.val,he⟩,rfl⟩
  · let f : G.edgeSet := ⟨e.val,hK e.property⟩
    obtain ⟨⟨c,g⟩,hg,_⟩ := P.exists_unique_seed_edge hG.isAcyclic (hFK.trans hK) f he
    have hm : g∈actualSites G F K c := by
      change (seedEdge G F c g).val∈K
      rw [hg]
      exact e.property
    refine ⟨.inl ⟨c,⟨g,hm⟩⟩,Subtype.ext ?_⟩
    exact congrArg (fun z : G.edgeSet => z.val) hg

/-- Every original designated edge appears once: either as an actual major
connector or as a site in exactly one actual component host. -/
def sitePartition : ((Σ c : Component G F,actualSites G F K c) ⊕ F) ≃ K :=
  Equiv.ofBijective (sitePartitionMap G F K hFK)
    ⟨sitePartitionMap_injective G F K hFK hK hG,
      sitePartitionMap_surjective G F K hFK hK hG⟩

theorem card_all_minor_add_major :
    Nat.card (Σ c : Component G F,actualSites G F K c)+Nat.card F=Nat.card K := by
  rw [← Nat.card_sum]
  exact Nat.card_congr (sitePartition G F K hFK hK hG)

theorem sum_minor_card_add_major [Fintype (Component G F)] :
    (∑ c,Nat.card (actualSites G F K c))+Nat.card F=Nat.card K := by
  rw [← Nat.card_sigma]
  exact card_all_minor_add_major G F K hFK hK hG

/-- The exact local quantitative bound needed in the multi-major branch. -/
theorem actualSites_card_add_major_le (c : Component G F) :
    Nat.card (actualSites G F K c)+Nat.card F≤Nat.card K := by
  have hi : Function.Injective (fun e : actualSites G F K c =>
      (⟨c,e⟩ : Σ d : Component G F,actualSites G F K d)) := by
    intro e f h
    simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using h
  have hh := Nat.card_le_card_of_injective _ hi
  have he := card_all_minor_add_major G F K hFK hK hG
  omega

theorem actualSites_card_le_sub (c : Component G F) :
    Nat.card (actualSites G F K c)≤Nat.card K-Nat.card F := by
  have := actualSites_card_add_major_le G F K hFK hK hG c
  omega

end ExactPath.ComponentMinorPattern
