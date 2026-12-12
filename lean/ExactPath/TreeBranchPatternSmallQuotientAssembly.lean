import ExactPath.TreeBranchPatternSmallSource
import ExactPath.TreeBranchPatternStarQuotient
import ExactPath.TreeBranchPatternQuotientCounts

/-! # Complete small-source quotient construction retaining approximation -/
noncomputable section
namespace ExactPath.TreeBranchPattern
attribute [local instance] Classical.propDecidable
open PacketContraction MultiscaleAllocation
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

 theorem six_edge_leaf_bound (hG : G.IsTree) (hE : G.edgeFinset.card≤6) :
    Nat.card (Leaves G)≤6 := by
  classical
  let L := Finset.univ.filter (fun v=>G.degree v=1)
  have hl : Nat.card (Leaves G)=L.card := card_leaves_eq_filter G
  have hc := hG.card_edgeFinset
  have hle : L.card≤Fintype.card V := Finset.card_le_card (Finset.filter_subset _ _)
  by_contra hn
  have hLc : L.card=7 := by omega
  have hVc : Fintype.card V=7 := by omega
  have heq : L=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (by simp only [Finset.card_univ,hLc,hVc]; omega)
  have hd : ∀ v,G.degree v=1 := by
    intro v
    have hv : v∈L := by rw [heq]; exact Finset.mem_univ v
    exact (Finset.mem_filter.mp hv).2
  have hs := G.sum_degrees_eq_twice_card_edges
  simp only [hd,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at hs
  omega

/-- The root is selected from the actual source topology. The central source
edge is then fixed from the limiting ratios, before the scale or packet counts
are selected. Every witness retains the same simultaneous approximation and
has a graceful labeling of the literal packet quotient. -/
theorem small_source_quotient_with_approximation [Nontrivial V]
    (hG : G.IsTree) (hE : G.edgeFinset.card≤6) :
    ∃ r : V,∀ (v : {x : V // x≠r} → ℝ), (∀ i,0<v i) →
      ∃ s : V,∃ hrs : G.Adj r s,∀ B : ℕ,
        ∃ K : ℕ,B<K ∧ ∃ k : {x : V // x≠r} → ℕ,
          (∀ i,6≤k i) ∧ (∀ i,k i%2=0) ∧
          (∀ i,|(k i:ℝ)-(K:ℝ)*v i|<epsilon (Fintype.card {x : V // x≠r})) ∧
          (∀ i j,v i=v j → k i=k j) ∧
          ∃ t,Nonempty (GracefulLabeling (treeQuotient G r s hG hrs k) t) := by
  classical
  by_cases h5 : Nat.card (Leaves G)≤5
  · obtain ⟨r,s,hrs,hlabel⟩ := small_source_graceful_center G hG hE h5
    refine ⟨r,fun v hv=>⟨s,hrs,fun B=>?_⟩⟩
    obtain ⟨K,hK,k,hk,heven,happrox,horder⟩ := exists_fixed_even_quotient_counts v hv B
    exact ⟨K,hK,k,hk,heven,happrox,
      fun i j hij=>Nat.le_antisymm (horder i j hij.le) (horder j i hij.ge),hlabel k hk heven⟩
  · have h6 : Nat.card (Leaves G)=6 := by have := six_edge_leaf_bound G hG hE; omega
    obtain ⟨r,hr,hstar⟩ := six_leaf_six_edge_star G hG h6 hE
    refine ⟨r,fun v hv=>?_⟩
    obtain ⟨s,hs⟩ := exists_ne r
    letI : Nonempty {x : V // x≠r} := ⟨⟨s,hs⟩⟩
    obtain ⟨c,_,hc⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
    have hc' : ∀ i,v c≤v i := fun i=>hc i (Finset.mem_univ i)
    let hrs := (hstar c.val c.property).1
    refine ⟨c.val,hrs,fun B=>?_⟩
    obtain ⟨K,hK,k,hk,heven,happrox,hmin,heq⟩ := exists_fixed_even_quotient_counts_min v hv c hc' B
    refine ⟨K,hK,k,hk,heven,happrox,heq,?_⟩
    exact treeQuotient_six_star_graceful G r c.val hG hrs
      (fun x hx=>(hstar x hx).1) hr k hk heven hmin

end ExactPath.TreeBranchPattern
