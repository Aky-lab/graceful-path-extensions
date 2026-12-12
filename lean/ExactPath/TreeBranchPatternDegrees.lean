import ExactPath.TreeBranchPatternLeaves

/-! # The exact degree restrictions behind small-leaf tree shapes

These statements classify actual junction vertices, rather than taking a shape
classification as a hypothesis. The separate path-decomposition layer must still
supply a graph isomorphism to a canonical subdivided shape.
-/
namespace ExactPath.TreeBranchPattern

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Junction vertices have degree at least three. -/
def branches : Finset V := Finset.univ.filter (fun v => 3 ≤ G.degree v)

@[simp] theorem mem_branches (v : V) : v ∈ branches G ↔ 3 ≤ G.degree v := by
  simp [branches]

 theorem card_leaves_eq_filter : Nat.card (Leaves G) =
    (Finset.univ.filter (fun v => G.degree v = 1)).card := by
  classical
  rw [Nat.card_eq_fintype_card]
  simp only [Leaves, ← isLeaf_iff_degree G]
  exact Fintype.card_subtype _

/-- The leaf-excess identity, with no suppression or abstract classification
premise: every junction contributes its actual degree minus two. -/
theorem leaf_excess_identity [Nontrivial V] (hG : G.IsTree) :
    Nat.card (Leaves G) = (∑ v : V, (G.degree v - 2)) + 2 := by
  classical
  have hlocal (v : V) : G.degree v + (if G.degree v = 1 then 1 else 0) =
      2 + (G.degree v - 2) := by
    have hp := hG.preconnected.degree_pos_of_nontrivial v
    split <;> omega
  have hh := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun v _ => hlocal v)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hh
  have hl : (∑ v : V, if G.degree v = 1 then 1 else 0) = Nat.card (Leaves G) := by
    rw [card_leaves_eq_filter G]
    simp
  rw [hl,G.sum_degrees_eq_twice_card_edges] at hh
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hh
  have he := hG.card_edgeFinset
  omega

 theorem degree_le_card_leaves [Nontrivial V] (hG : G.IsTree) (v : V) :
    G.degree v ≤ Nat.card (Leaves G) := by
  have he := leaf_excess_identity G hG
  have hv : G.degree v - 2 ≤ ∑ w : V, (G.degree w - 2) :=
    Finset.single_le_sum (f := fun w => G.degree w - 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  omega

 theorem card_branches_le_excess [Nontrivial V] (hG : G.IsTree) :
    (branches G).card + 2 ≤ Nat.card (Leaves G) := by
  classical
  rw [leaf_excess_identity G hG]
  have hs : ∑ v ∈ branches G, 1 ≤ ∑ v ∈ branches G, (G.degree v - 2) := by
    apply Finset.sum_le_sum
    intro v hv
    have := (mem_branches G v).mp hv
    omega
  have ht : ∑ v ∈ branches G, (G.degree v - 2) ≤ ∑ v : V, (G.degree v - 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at hs
  omega

 theorem pair_degree_le_card_leaves_add_two [Nontrivial V] (hG : G.IsTree)
    (a b : V) (hab : a ≠ b) (ha : 2 ≤ G.degree a) (hb : 2 ≤ G.degree b) :
    G.degree a + G.degree b ≤ Nat.card (Leaves G) + 2 := by
  classical
  have hs : (G.degree a - 2) + (G.degree b - 2) ≤ ∑ v : V, (G.degree v - 2) := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({a,b} : Finset V))
      (fun v _ _ => Nat.zero_le (G.degree v - 2))
    simpa [hab] using hh
  have he := leaf_excess_identity G hG
  omega

/-- The actual possible junction sets for a tree with at most four leaves.
The alternatives are: no junction; one degree-three/four junction; or exactly
two degree-three junctions. Degree-two path lengths remain unrestricted. -/
theorem four_leaf_degree_patterns [Nontrivial V] (hG : G.IsTree)
    (hL : Nat.card (Leaves G) ≤ 4) :
    (∀ v, G.degree v ≤ 2) ∨
    (∃ c, (G.degree c = 3 ∨ G.degree c = 4) ∧ ∀ v, v ≠ c → G.degree v ≤ 2) ∨
    (∃ a b, a ≠ b ∧ G.degree a = 3 ∧ G.degree b = 3 ∧
      ∀ v, v ≠ a → v ≠ b → G.degree v ≤ 2) := by
  classical
  have hcard := card_branches_le_excess G hG
  have hc : (branches G).card ≤ 2 := by omega
  have hc' : (branches G).card = 0 ∨ (branches G).card = 1 ∨ (branches G).card = 2 := by omega
  rcases hc' with hz | ho | ht
  · left
    have hb : branches G = ∅ := Finset.card_eq_zero.mp hz
    intro v
    have hh : ¬ 3 ≤ G.degree v := by
      rw [← mem_branches G v,hb]
      simp
    omega
  · right; left
    obtain ⟨c,hc⟩ := Finset.card_eq_one.mp ho
    refine ⟨c,?_,?_⟩
    · have hd : 3 ≤ G.degree c := by rw [← mem_branches G c,hc]; simp
      have hu := degree_le_card_leaves G hG c
      omega
    · intro v hv
      have hd : ¬ 3 ≤ G.degree v := by rw [← mem_branches G v,hc]; simpa using hv
      omega
  · right; right
    obtain ⟨a,b,hab,hb⟩ := Finset.card_eq_two.mp ht
    have haD : 3 ≤ G.degree a := by rw [← mem_branches G a,hb]; simp
    have hbD : 3 ≤ G.degree b := by rw [← mem_branches G b,hb]; simp
    have hp := pair_degree_le_card_leaves_add_two G hG a b hab (by omega) (by omega)
    refine ⟨a,b,hab,by omega,by omega,?_⟩
    intro v hva hvb
    have hd : ¬ 3 ≤ G.degree v := by
      rw [← mem_branches G v,hb]
      simp [hva,hvb]
    omega

 theorem sum_excess_eq_sum_branches :
    (∑ v : V, (G.degree v - 2)) = ∑ v ∈ branches G, (G.degree v - 2) := by
  classical
  symm
  apply Finset.sum_subset (f := fun v => G.degree v - 2) (Finset.subset_univ _)
  intro v _ hv
  have hh : ¬ 3 ≤ G.degree v := by simpa using hv
  omega

/-- At most six edges and five leaves leave room for at most two nonleaf
vertices. This is an actual vertex-count bound, not a shape assumption. -/
theorem five_leaf_nonleaf_card_le_two (hG : G.IsTree)
    (hL : Nat.card (Leaves G) = 5) (hE : G.edgeFinset.card ≤ 6) :
    (Finset.univ.filter (fun v => G.degree v ≠ 1)).card ≤ 2 := by
  classical
  have he := hG.card_edgeFinset
  have hp : (Finset.univ.filter (fun v => G.degree v = 1)).card +
      (Finset.univ.filter (fun v => G.degree v ≠ 1)).card = Fintype.card V := by
    simpa only [Finset.card_univ, ne_eq] using
      Finset.card_filter_add_card_filter_not (fun v => G.degree v = 1) (s := Finset.univ)
  have hl := card_leaves_eq_filter G
  omega

/-- In the five-leaf, at-most-six-edge case the actual junction degrees are
five, or three and four. In the latter case every other vertex is a leaf. -/
theorem five_leaf_six_edge_degree_patterns [Nontrivial V] (hG : G.IsTree)
    (hL : Nat.card (Leaves G) = 5) (hE : G.edgeFinset.card ≤ 6) :
    (∃ c, G.degree c = 5 ∧ ∀ v, v ≠ c → G.degree v ≤ 2) ∨
    (∃ a b, a ≠ b ∧ G.degree a = 3 ∧ G.degree b = 4 ∧
      ∀ v, v ≠ a → v ≠ b → G.degree v = 1) := by
  classical
  let N := Finset.univ.filter (fun v => G.degree v ≠ 1)
  have hN : N.card ≤ 2 := five_leaf_nonleaf_card_le_two G hG hL hE
  have hsub : branches G ⊆ N := by
    intro v hv
    have hh := (mem_branches G v).mp hv
    simp only [N,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  have hc : (branches G).card ≤ 2 := (Finset.card_le_card hsub).trans hN
  have he := leaf_excess_identity G hG
  rw [sum_excess_eq_sum_branches G,hL] at he
  have hc' : (branches G).card = 0 ∨ (branches G).card = 1 ∨ (branches G).card = 2 := by omega
  rcases hc' with hz | ho | ht
  · have hh := Finset.card_eq_zero.mp hz
    simp [hh] at he
  · left
    obtain ⟨c,hc⟩ := Finset.card_eq_one.mp ho
    simp only [hc,Finset.sum_singleton] at he
    refine ⟨c,by omega,?_⟩
    intro v hv
    have hd : ¬ 3 ≤ G.degree v := by rw [← mem_branches G v,hc]; simpa using hv
    omega
  · right
    obtain ⟨a,b,hab,hb⟩ := Finset.card_eq_two.mp ht
    have hN' : N = branches G := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have haD : 3 ≤ G.degree a := by rw [← mem_branches G a,hb]; simp
    have hbD : 3 ≤ G.degree b := by rw [← mem_branches G b,hb]; simp
    simp only [hb,Finset.sum_pair hab] at he
    have hrest : ∀ v, v ≠ a → v ≠ b → G.degree v = 1 := by
      intro v hva hvb
      have hh : v ∉ N := by rw [hN',hb]; simp [hva,hvb]
      simpa [N] using hh
    have hd : (G.degree a = 3 ∧ G.degree b = 4) ∨
        (G.degree a = 4 ∧ G.degree b = 3) := by omega
    rcases hd with ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact ⟨a,b,hab,ha',hb',hrest⟩
    · exact ⟨b,a,hab.symm,hb',ha',fun v hvb hva => hrest v hva hvb⟩

end ExactPath.TreeBranchPattern
