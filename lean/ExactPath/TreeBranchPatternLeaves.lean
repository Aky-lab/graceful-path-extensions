import ExactPath.ComponentQuotientTree
import ExactPath.RootedTreeInduction

/-! # Degree-one leaves of actual tree components and contractions -/
namespace ExactPath.TreeBranchPattern

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- A leaf is an actual vertex with exactly one neighbor. A singleton has no leaves. -/
def IsLeaf (v : V) : Prop := ∃! w, G.Adj v w

abbrev Leaves := {v : V // IsLeaf G v}

 theorem isLeaf_iff_degree [Fintype V] [DecidableRel G.Adj] (v : V) :
    IsLeaf G v ↔ G.degree v = 1 := by
  classical
  exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.symm

/-- A finite pendant induced tree, attached by exactly one actual edge, contains
an original leaf. The witness retains its original vertex identity. -/
theorem exists_leaf_of_unique_boundary [Finite V] (S : Set V)
    (hS : (G.induce S).IsTree) (a b : V) (ha : a ∈ S) (_hb : b ∉ S)
    (hab : G.Adj a b)
    (hboundary : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → x = a ∧ y = b) :
    ∃ v ∈ S, IsLeaf G v := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype S := Fintype.ofFinite S
  by_cases hs : Subsingleton S
  · letI := hs
    refine ⟨a, ha, b, hab, ?_⟩
    intro y hay
    by_cases hy : y ∈ S
    · have he : y = a := congrArg Subtype.val (Subsingleton.elim (⟨y,hy⟩ : S) ⟨a,ha⟩)
      exact (hay.ne he.symm).elim
    · exact (hboundary a ha y hy hay).2
  · letI : Nontrivial S := not_subsingleton_iff_nontrivial.mp hs
    obtain ⟨v, hva, hv⟩ := exists_leaf_ne_root (G.induce S) hS ⟨a,ha⟩
    obtain ⟨w, hvw, hw⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
    refine ⟨v.val,v.property,w.val,hvw,?_⟩
    intro y hvy
    have hy : y ∈ S := by
      by_contra hy
      have he := (hboundary v.val v.property y hy hvy).1
      exact hva (Subtype.ext he)
    exact congrArg Subtype.val (hw ⟨y,hy⟩ hvy)

/-- Graph isomorphisms identify leaves by their actual vertex map. -/
theorem isLeaf_iso_iff {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    IsLeaf G v ↔ IsLeaf H (e v) := by
  constructor
  · rintro ⟨w,hvw,hw⟩
    refine ⟨e w,e.map_adj_iff.mpr hvw,?_⟩
    intro z hvz
    have hh : G.Adj v (e.symm z) := by simpa using e.symm.map_adj_iff.mpr hvz
    simpa using congrArg e (hw (e.symm z) hh)
  · rintro ⟨w,hvw,hw⟩
    refine ⟨e.symm w,by simpa using e.symm.map_adj_iff.mpr hvw,?_⟩
    intro z hvz
    simpa using congrArg e.symm (hw (e z) (e.map_adj_iff.mpr hvz))

/-- The induced equivalence of leaf vertices. -/
def isoLeaves {W : Type*} {H : SimpleGraph W} (e : G ≃g H) : Leaves G ≃ Leaves H :=
  e.toEquiv.subtypeEquiv (isLeaf_iso_iff G e)

open ComponentQuotient

/-- Every leaf of the actual cut-component quotient contains a leaf of the
original tree. No choice of abstract tree representation is involved. -/
theorem quotient_leaf_contains_leaf [Finite V] (F : Set (Sym2 V))
    (hG : G.IsTree) (hF : F ⊆ G.edgeSet) (c : Component G F)
    (hc : IsLeaf (quotient G F) c) :
    ∃ v : V, componentOf G F v = c ∧ IsLeaf G v := by
  classical
  obtain ⟨d,hcd,hd⟩ := hc
  have he : s(c,d) ∈ (quotient G F).edgeSet := hcd
  rw [quotient_edgeSet G F hG.isAcyclic hF] at he
  obtain ⟨e,he,hed⟩ := he
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at hed
    have hboundary (a b : V) (hab : s(a,b) ∈ F)
        (ha : componentOf G F a = c) (hb : componentOf G F b = d) :
        ∀ x ∈ c.supp, ∀ y ∉ c.supp, G.Adj x y → x = a ∧ y = b := by
      intro x hx y hy hxy
      change componentOf G F x = c at hx
      change componentOf G F y ≠ c at hy
      have hsel : s(x,y) ∈ F := by
        by_contra hn
        have hh := SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.deleteEdges_adj.mpr ⟨hxy,hn⟩).reachable
        exact hy (hh.symm.trans hx)
      have hyD : componentOf G F y = d := by
        apply hd
        have hq := quotient_adj_of_selected G F hG.isAcyclic hF hsel
        simpa only [hx] using hq
      have hmap : (s(x,y)).map (componentOf G F) =
          (s(a,b)).map (componentOf G F) := by simp only [Sym2.map_mk,hx,hyD,ha,hb]
      have hh := selected_edge_map_injective G F hG.isAcyclic hF hsel hab hmap
      rcases Sym2.eq_iff.mp hh with hh | hh
      · exact hh
      · exact (hy (hh.2 ▸ ha)).elim
    rcases hed with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · have hb' : b ∉ c.supp := by
        change componentOf G F b ≠ c
        rw [hb]
        exact hcd.ne.symm
      exact exists_leaf_of_unique_boundary G c.supp
        (componentGraph_isTree G F hG.isAcyclic c) a b ha hb' (hF he)
        (hboundary a b he ha hb)
    · have hb' : a ∉ c.supp := by
        change componentOf G F a ≠ c
        rw [hb]
        exact hcd.ne.symm
      have he' : s(b,a) ∈ F := by simpa only [Sym2.eq_swap] using he
      exact exists_leaf_of_unique_boundary G c.supp
        (componentGraph_isTree G F hG.isAcyclic c) b a ha hb' (hF he')
        (hboundary b a he' ha hb)

/-- Choose an original leaf in each leaf component. -/
noncomputable def quotientLeafEmbedding [Finite V] (F : Set (Sym2 V))
    (hG : G.IsTree) (hF : F ⊆ G.edgeSet) :
    Leaves (quotient G F) ↪ Leaves G where
  toFun c := ⟨Classical.choose (quotient_leaf_contains_leaf G F hG hF c.val c.property),
    (Classical.choose_spec (quotient_leaf_contains_leaf G F hG hF c.val c.property)).2⟩
  inj' := by
    intro c d h
    apply Subtype.ext
    have hc := (Classical.choose_spec
      (quotient_leaf_contains_leaf G F hG hF c.val c.property)).1
    have hd := (Classical.choose_spec
      (quotient_leaf_contains_leaf G F hG hF d.val d.property)).1
    exact hc.symm.trans ((congrArg (componentOf G F) (congrArg Subtype.val h)).trans hd)

@[simp] theorem quotientLeafEmbedding_component [Finite V] (F : Set (Sym2 V))
    (hG : G.IsTree) (hF : F ⊆ G.edgeSet) (c : Leaves (quotient G F)) :
    componentOf G F (quotientLeafEmbedding G F hG hF c).val = c.val :=
  (Classical.choose_spec (quotient_leaf_contains_leaf G F hG hF c.val c.property)).1

/-- Contracting any collection of original tree edges cannot increase the
number of degree-one leaves. Here `F` is exactly the set of uncontracted edges. -/
theorem quotient_card_leaves_le [Finite V] (F : Set (Sym2 V))
    (hG : G.IsTree) (hF : F ⊆ G.edgeSet) :
    Nat.card (Leaves (quotient G F)) ≤ Nat.card (Leaves G) :=
  Nat.card_le_card_of_injective (quotientLeafEmbedding G F hG hF)
    (quotientLeafEmbedding G F hG hF).injective

end ExactPath.TreeBranchPattern
