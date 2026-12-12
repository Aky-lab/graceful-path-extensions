import ExactPath.TreeBranchPatternFiveQuotient
import ExactPath.TreeBranchPatternThreeFourQuotient

/-! # Actual source-tree branch assembly through six edges -/
noncomputable section
namespace ExactPath.TreeBranchPattern
attribute [local instance] Classical.propDecidable
open PacketContraction
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Six leaves in a tree with at most six edges leave exactly one nonleaf.
Every other original vertex is directly adjacent to that degree-six center. -/
theorem six_leaf_six_edge_star [Nontrivial V] (hG : G.IsTree)
    (hL : Nat.card (Leaves G)=6) (hE : G.edgeFinset.card≤6) :
    ∃ r,G.degree r=6 ∧ ∀ v,v≠r → G.Adj r v ∧ IsLeaf G v := by
  classical
  let N := Finset.univ.filter (fun v=>G.degree v≠1)
  have hN : N.card≤1 := by
    have hc := hG.card_edgeFinset
    have hs : (Finset.univ.filter (fun v=>G.degree v=1)).card+N.card=Fintype.card V := by
      simpa [N] using Finset.card_filter_add_card_filter_not (fun v=>G.degree v=1) (s:=Finset.univ)
    have hl := card_leaves_eq_filter G
    omega
  have hsub : branches G⊆N := by
    intro v hv
    have := (mem_branches G v).mp hv
    simp only [N,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  have hb : (branches G).card≤1 := (Finset.card_le_card hsub).trans hN
  have hex := leaf_excess_identity G hG
  rw [sum_excess_eq_sum_branches G,hL] at hex
  have hb1 : (branches G).card=1 := by
    by_contra hh
    have hz : branches G=∅ := Finset.card_eq_zero.mp (by omega)
    simp [hz] at hex
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hb1
  have hNr : N={r} := by
    have hh : branches G=N := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← hh,hr]
  have hd : G.degree r=6 := by
    simp only [hr,Finset.sum_singleton] at hex
    omega
  have hrest : ∀ v,v≠r → IsLeaf G v := by
    intro v hv
    apply (isLeaf_iff_degree G v).mpr
    have hn : v∉N := by simp [hNr,hv]
    simpa only [N,Finset.mem_filter,Finset.mem_univ,true_and,not_not] using hn
  refine ⟨r,hd,fun v hv=>⟨?_,hrest v hv⟩⟩
  let R := treeEncoding G r hG
  let e : {v : V // v≠r} := ⟨v,hv⟩
  have hp : R.parent v=r := by
    by_contra hn
    let f : {v : V // v≠r} := ⟨R.parent v,hn⟩
    have hp' : (OrderedBranchPacketData.ofRooted R (fun _=>1)
        (fun _=>Nat.zero_lt_one)).parent e=some f :=
      (rooted_parent_some_iff R _ _ e f).mpr rfl
    exact rooted_leaf_no_children R _ _ f (hrest f.val f.property) e hp'
  exact (R.adj_iff r v).mpr (Or.inr ⟨hv,hp⟩)

/-- All actual source trees through six edges and at most five leaves admit
a fixed central edge whose every even long packet quotient is graceful. -/
theorem small_source_graceful_center [Nontrivial V] (hG : G.IsTree)
    (hE : G.edgeFinset.card≤6) (hL : Nat.card (Leaves G)≤5) :
    ∃ r s,∃ hrs : G.Adj r s,∀ (k : {v : V // v≠r} → ℕ),
      (∀ e,6≤k e) → (∀ e,k e%2=0) →
      ∃ t,Nonempty (GracefulLabeling (treeQuotient G r s hG hrs k) t) := by
  classical
  by_cases h4 : Nat.card (Leaves G)≤4
  · obtain ⟨r⟩ := (inferInstance : Nonempty V)
    obtain ⟨s,hrs⟩ := (G.degree_pos_iff_exists_adj r).mp (hG.preconnected.degree_pos_of_nontrivial r)
    refine ⟨r,s,hrs,fun k hk heven=>?_⟩
    obtain ⟨t,F,_⟩ := treeQuotient_small_leaf_balanced_alpha G r s hG hrs h4 k hk heven
    exact ⟨t,⟨F.toGracefulLabeling⟩⟩
  · have h5 : Nat.card (Leaves G)=5 := by omega
    rcases five_leaf_six_edge_junctions G hG h5 hE with ⟨r,hr,_⟩ | ⟨r,s,_,hrs,hr,hs,hd⟩
    · obtain ⟨s,hrs⟩ := (G.degree_pos_iff_exists_adj r).mp (by omega : 0<G.degree r)
      exact ⟨r,s,hrs,fun k hk heven=>treeQuotient_five_graceful G r s hG hrs hL
        (by simpa only [← SimpleGraph.card_neighborSet_eq_degree,← Nat.card_eq_fintype_card] using hr)
        k hk heven⟩
    · exact ⟨r,s,hrs,fun k hk heven=>treeQuotient_three_four_graceful G r s hG hrs
        (fun v hvr hvs=>(isLeaf_iff_degree G v).mpr (hd v hvr hvs)) hr hs k hk heven⟩

end ExactPath.TreeBranchPattern
