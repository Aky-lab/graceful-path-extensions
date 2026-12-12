import ExactPath.PacketContractionDegree
import ExactPath.TreeBranchPatternLeaves

/-! # Actual packet leaf-to-junction separation

Every walk from a degree-one leaf to a vertex of degree at least three has
length at least five when all packet groups have at least six vertices.
The proof uses only the defining adjacency relation, not a tree premise,
a target graph, or an assumed metric bound.
-/

namespace ExactPath.PacketContraction.Skeleton

variable (S : Skeleton) (n : S.Group → ℕ)

 theorem leaf_at_endpoint {a : Σ e, Fin (n e)}
    (ha : TreeBranchPattern.IsLeaf (S.graph n) a) :
    a.2.val = 0 ∨ a.2.val + 1 = n a.1 := by
  by_contra h
  push Not at h
  let l : Σ e, Fin (n e) := ⟨a.1, ⟨a.2.val-1, by omega⟩⟩
  let r : Σ e, Fin (n e) := ⟨a.1, ⟨a.2.val+1, by omega⟩⟩
  have hl : (S.graph n).Adj a l := Or.inl ⟨rfl, Or.inr (by dsimp [l]; omega)⟩
  have hr : (S.graph n).Adj a r := Or.inl ⟨rfl, Or.inl rfl⟩
  obtain ⟨w, hw, hu⟩ := ha
  have he := (hu l hl).trans (hu r hr).symm
  have hv := congrArg (fun x : Σ e, Fin (n e) => x.2.val) he
  dsimp [l,r] at hv
  omega

 theorem leaf_neighbor_same_group (hn : ∀ e, 2 ≤ n e) {a y : Σ e, Fin (n e)}
    (ha : TreeBranchPattern.IsLeaf (S.graph n) a) (hy : (S.graph n).Adj a y) :
    y.1 = a.1 := by
  obtain h | h := S.leaf_at_endpoint n ha
  · let z : Σ e, Fin (n e) := ⟨a.1, ⟨1, by have := hn a.1; omega⟩⟩
    have hz : (S.graph n).Adj a z := Or.inl ⟨rfl, Or.inl (by simp [z,h])⟩
    obtain ⟨w,hw,hu⟩ := ha
    have he : y = z := (hu y hy).trans (hu z hz).symm
    change y.1 = z.1
    exact congrArg (fun v : Σ e, Fin (n e) => v.1) he
  · let z : Σ e, Fin (n e) := ⟨a.1, ⟨a.2.val-1, by omega⟩⟩
    have hz : (S.graph n).Adj a z := Or.inl ⟨rfl, Or.inr (by have := hn a.1; dsimp [z]; omega)⟩
    obtain ⟨w,hw,hu⟩ := ha
    have he : y = z := (hu y hy).trans (hu z hz).symm
    change y.1 = z.1
    exact congrArg (fun v : Σ e, Fin (n e) => v.1) he

private theorem vertex_eq {x y : Σ e, Fin (n e)} (hg : x.1=y.1)
    (hv : x.2.val=y.2.val) : x=y := by
  obtain ⟨e,i⟩ := x
  obtain ⟨f,j⟩ := y
  dsimp at hg
  subst f
  exact congrArg (Sigma.mk e) (Fin.ext hv)

 theorem junction_at_endpoint [Fintype S.Group] [DecidableRel (S.graph n).Adj]
    {a : Σ e, Fin (n e)} (ha : 3 ≤ (S.graph n).degree a) :
    a.2.val = 0 ∨ a.2.val + 1 = n a.1 := by
  classical
  by_contra h
  push Not at h
  have hadj {y : Σ e, Fin (n e)} (hy : (S.graph n).Adj a y) :
      y.1 = a.1 ∧ (a.2.val+1=y.2.val ∨ y.2.val+1=a.2.val) := by
    rcases hy with ⟨he,hh⟩ | ⟨b,_,hb,_⟩ | ⟨_,_,_,hz⟩
    · exact ⟨he.symm,hh⟩
    · cases b <;> simp [atEnd] at hb <;> omega
    · omega
  let f : (S.graph n).neighborSet a → Bool := fun y => decide (y.val.2.val < a.2.val)
  have hi : Function.Injective f := by
    intro x y hh
    have hx := hadj x.property
    have hy := hadj y.property
    apply Subtype.ext
    apply vertex_eq S n (hx.1.trans hy.1.symm)
    simp only [f, decide_eq_decide] at hh
    omega
  have hc := Fintype.card_le_of_injective f hi
  rw [SimpleGraph.card_neighborSet_eq_degree, Fintype.card_bool] at hc
  omega

/-- Distance along the leaf's own group, extended constantly outside that group.
The constant is its opposite endpoint coordinate. -/
noncomputable def leafPotential (a x : Σ e, Fin (n e)) : ℕ := by
  classical
  exact if x.1 = a.1 then
    if a.2.val = 0 then x.2.val else n a.1 - 1 - x.2.val
  else n a.1 - 1

 theorem leafPotential_cross (hn : ∀ e, 2 ≤ n e) {a x y : Σ e, Fin (n e)}
    (ha : TreeBranchPattern.IsLeaf (S.graph n) a)
    (hx : x.1=a.1) (hy : y.1≠a.1) (hxy : (S.graph n).Adj x y) :
    leafPotential S n a x = n a.1 - 1 := by
  classical
  have hxe : x.2.val=0 ∨ x.2.val+1=n a.1 := by
    have hh := S.neighbor_positions n hxy.symm
    have hne : y.1 ≠ x.1 := by simpa [hx] using hy
    simpa [hy,hx] using hh
  have hxa : x ≠ a := by
    intro he
    subst x
    exact hy (S.leaf_neighbor_same_group n hn ha hxy)
  have hv : x.2.val ≠ a.2.val := fun h => hxa (vertex_eq S n hx h)
  have hae := S.leaf_at_endpoint n ha
  simp only [leafPotential,hx,if_true]
  split_ifs <;> omega

 theorem leafPotential_step (hn : ∀ e, 2 ≤ n e) {a x y : Σ e, Fin (n e)}
    (ha : TreeBranchPattern.IsLeaf (S.graph n) a) (hxy : (S.graph n).Adj x y) :
    leafPotential S n a y ≤ leafPotential S n a x + 1 := by
  classical
  by_cases hx : x.1=a.1
  · by_cases hy : y.1=a.1
    · have hsame : x.1=y.1 := hx.trans hy.symm
      have hh := S.neighbor_positions n hxy
      simp only [hsame,if_true] at hh
      simp only [leafPotential,hx,hy,if_true]
      split_ifs <;> omega
    · rw [S.leafPotential_cross n hn ha hx hy hxy]
      simp [leafPotential,hy]
  · by_cases hy : y.1=a.1
    · rw [S.leafPotential_cross n hn ha hy hx hxy.symm]
      simp [leafPotential,hx]
    · simp [leafPotential,hx,hy]

 theorem leafPotential_walk (hn : ∀ e, 2 ≤ n e) {a x y : Σ e, Fin (n e)}
    (ha : TreeBranchPattern.IsLeaf (S.graph n) a) (p : (S.graph n).Walk x y) :
    leafPotential S n a y ≤ leafPotential S n a x + p.length := by
  induction p with
  | nil => simp
  | @cons x z y h p ih =>
      have hh := S.leafPotential_step n hn ha h
      simp only [SimpleGraph.Walk.length_cons]
      omega

/-- Genuine leaf-to-junction separation for the actual packet graph. This holds
for all walks and requires neither path simplicity nor a tree assumption. -/
 theorem leaf_junction_walk_length_ge_five [Fintype S.Group]
    [DecidableRel (S.graph n).Adj] (hn : ∀ e, 6 ≤ n e)
    {a b : Σ e, Fin (n e)} (p : (S.graph n).Walk a b)
    (ha : TreeBranchPattern.IsLeaf (S.graph n) a) (hb : 3 ≤ (S.graph n).degree b) :
    5 ≤ p.length := by
  classical
  have htwo : ∀ e, 2 ≤ n e := fun e => by have := hn e; omega
  have hh := S.leafPotential_walk n htwo ha p
  have hae := S.leaf_at_endpoint n ha
  have hbe := S.junction_at_endpoint n hb
  have hab : b ≠ a := by
    intro he
    subst b
    have hd := (TreeBranchPattern.isLeaf_iff_degree (S.graph n) a).mp ha
    omega
  have hpa : leafPotential S n a a = 0 := by
    simp only [leafPotential,if_true]
    split_ifs <;> omega
  rw [hpa, Nat.zero_add] at hh
  have hpb : leafPotential S n a b = n a.1 - 1 := by
    by_cases hg : b.1=a.1
    · have hv : b.2.val ≠ a.2.val := fun h => hab (vertex_eq S n hg h)
      have hnEq : n b.1 = n a.1 := congrArg n hg
      simp only [leafPotential,hg,if_true]
      split_ifs <;> omega
    · simp [leafPotential,hg]
  rw [hpb] at hh
  have := hn a.1
  omega

end ExactPath.PacketContraction.Skeleton
