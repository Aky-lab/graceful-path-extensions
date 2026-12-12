import ExactPath.RootedTreeInduction

namespace ExactPath.TipGap.Finite
universe u
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

/-- The two local deletion shapes proposed in the note: a leaf with a
 degree-two parent, or two different leaves sharing their parent. -/
def HasPrunablePair {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  (∃ x p, G.Adj x p ∧ G.degree x=1 ∧ G.degree p=2) ∨
  ∃ x y p, x≠y ∧ G.Adj x p ∧ G.Adj y p ∧ G.degree x=1 ∧ G.degree y=1

theorem degree_delete_vertex {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V) (v : {w : V // w∈({z}ᶜ : Set V)}) :
    (G.induce {z}ᶜ).degree v=((G.neighborFinset v.val).erase z).card := by
  calc
    _ = (((G.induce {z}ᶜ).neighborFinset v).map (.subtype (·∈({z}ᶜ : Set V)))).card := by simp
    _ = _ := by
      rw [G.map_neighborFinset_induce]
      congr 1
      ext w
      simp [and_comm]

theorem degree_delete_neighbor {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V) (v : {w : V // w∈({z}ᶜ : Set V)})
    (hv : G.Adj v.val z) : (G.induce {z}ᶜ).degree v=G.degree v.val-1 := by
  rw [degree_delete_vertex,Finset.card_erase_of_mem (by simpa using hv)]
  simp

theorem degree_delete_other {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V) (v : {w : V // w∈({z}ᶜ : Set V)})
    (hv : ¬G.Adj v.val z) : (G.induce {z}ᶜ).degree v=G.degree v.val := by
  rw [degree_delete_vertex]
  simp [hv]

/-- Every finite tree with at least three vertices has one of the two actual
local deletion shapes. The proof uses leaf deletion induction and does not
assume a root-ordering or an enumerated catalogue. -/
theorem tree_has_prunable_pair {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (hcard : 3≤Fintype.card V) : HasPrunablePair G := by
  classical
  generalize hN : Fintype.card V=N
  induction N using Nat.strong_induction_on generalizing V with
  | h N ih =>
    haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨r⟩ := (inferInstance : Nonempty V)
    obtain ⟨z,_,hz⟩ := exists_leaf_ne_root G hG r
    obtain ⟨p,hzp,hunique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hz
    let C := {v : V // v∈({z}ᶜ : Set V)}
    let P : C := ⟨p,hzp.ne.symm⟩
    have hC : Fintype.card C=Fintype.card V-1 := by
      simpa [C] using Fintype.card_compl_set ({z} : Set V)
    have hT : (G.induce {z}ᶜ).IsTree := tree_delete_leaf G hG hz
    haveI : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hpos := hT.preconnected.degree_pos_of_nontrivial P
    have hPdeg : (G.induce {z}ᶜ).degree P=G.degree p-1 :=
      degree_delete_neighbor G z P hzp.symm
    by_cases hp2 : G.degree p=2
    · exact Or.inl ⟨z,p,hzp,hz,hp2⟩
    have hp3 : 3≤G.degree p := by omega
    have hP2 : 2≤(G.induce {z}ᶜ).degree P := by omega
    have hpcard := G.degree_lt_card_verts p
    have hC3 : 3≤Fintype.card C := by omega
    have hlt : Fintype.card C<N := by omega
    have hsmall : HasPrunablePair (G.induce {z}ᶜ) :=
      ih (Fintype.card C) hlt (G.induce {z}ᶜ) hT hC3 rfl
    have hoff (v : C) (hv : v.val≠p) :
        (G.induce {z}ᶜ).degree v=G.degree v.val := by
      apply degree_delete_other G z v
      intro he
      exact hv (hunique v.val he.symm)
    have hleaf (v : C) (hv : (G.induce {z}ᶜ).degree v=1) :
        v.val≠p ∧ G.degree v.val=1 := by
      have hne : v.val≠p := by
        intro he
        have hvP : v=P := Subtype.ext he
        rw [hvP] at hv
        omega
      exact ⟨hne,(hoff v hne).symm.trans hv⟩
    rcases hsmall with ⟨x,q,hxq,hx,hq⟩ | ⟨x,y,q,hxy,hxq,hyq,hx,hy⟩
    · obtain ⟨hxp,hxold⟩ := hleaf x hx
      by_cases hqp : q.val=p
      · right
        refine ⟨z,x.val,p,Ne.symm x.property,hzp,?_,hz,hxold⟩
        change G.Adj x.val q.val at hxq
        simpa only [hqp] using hxq
      · left
        exact ⟨x.val,q.val,hxq,hxold,(hoff q hqp).symm.trans hq⟩
    · right
      refine ⟨x.val,y.val,q.val,?_,hxq,hyq,(hleaf x hx).2,(hleaf y hy).2⟩
      exact fun he => hxy (Subtype.ext he)

/-- The selected two vertices can actually be removed in leaf-deletion order,
leaving a tree. The survivor count includes the three-vertex/singleton case. -/
theorem tree_two_vertex_deletion {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (hcard : 3≤Fintype.card V) :
    ∃ x, G.degree x=1 ∧ ∃ y : {v : V // v∈({x}ᶜ : Set V)},
      ((G.Adj x y.val ∧ G.degree y.val=2) ∨
        ∃ p, G.Adj x p ∧ G.Adj y.val p ∧ G.degree y.val=1) ∧
      (G.induce {x}ᶜ).degree y=1 ∧
      ((G.induce {x}ᶜ).induce {y}ᶜ).IsTree ∧
      Fintype.card {w : {v : V // v∈({x}ᶜ : Set V)} // w∈({y}ᶜ : Set _)} =
        Fintype.card V-2 := by
  classical
  have finish (x : V) (hx : G.degree x=1) (y : {v : V // v∈({x}ᶜ : Set V)})
      (hy : (G.induce {x}ᶜ).degree y=1) :
      ((G.induce {x}ᶜ).induce {y}ᶜ).IsTree ∧
      Fintype.card {w : {v : V // v∈({x}ᶜ : Set V)} // w∈({y}ᶜ : Set _)} =
        Fintype.card V-2 := by
    refine ⟨tree_delete_leaf _ (tree_delete_leaf G hG hx) hy,?_⟩
    simp [Fintype.card_compl_set,Nat.sub_sub]
  rcases tree_has_prunable_pair G hG hcard with ⟨x,p,hxp,hx,hp⟩ |
      ⟨x,y,p,hxy,hxp,hyp,hx,hy⟩
  · let y : {v : V // v∈({x}ᶜ : Set V)} := ⟨p,hxp.ne.symm⟩
    have hy : (G.induce {x}ᶜ).degree y=1 := by
      rw [degree_delete_neighbor G x y hxp.symm]
      exact hp ▸ rfl
    exact ⟨x,hx,y,Or.inl ⟨hxp,hp⟩,hy,finish x hx y hy⟩
  · let y' : {v : V // v∈({x}ᶜ : Set V)} := ⟨y,hxy.symm⟩
    have hnot : ¬G.Adj y x := by
      intro hyx
      obtain ⟨q,_,hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hx
      exact hyp.ne ((hu y hyx.symm).trans (hu p hxp).symm)
    have hy' : (G.induce {x}ᶜ).degree y'=1 := by
      rw [degree_delete_other G x y' hnot]
      exact hy
    exact ⟨x,hx,y',Or.inr ⟨p,hxp,hyp,hy⟩,hy',finish x hx y' hy'⟩

end
end ExactPath.TipGap.Finite
