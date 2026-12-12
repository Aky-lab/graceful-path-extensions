import ExactPath.TreeBranchPatternLeaves
import ExactPath.PacketContraction

/-! # Exact leaf preservation under actual positive edge subdivisions -/
namespace ExactPath.OrderedBranchPacketData
open TreeBranchPattern

/-- Reciprocal parent links are absent in every actual rooted tree encoding. -/
def ParentAsymmetric (D : OrderedBranchPacketData) : Prop :=
  ∀ e f, D.parent e=some f → D.parent f≠some e

/-- The preceding actual vertex of an oriented edge path. -/
noncomputable def previous (D : OrderedBranchPacketData) (e : D.E) (i : Fin (D.length e)) :
    D.Vertex :=
  if h : i.val=0 then D.tip (D.parent e)
  else some ⟨e,⟨i.val-1,by have := i.isLt; omega⟩⟩

 theorem previous_adj (D : OrderedBranchPacketData) (e : D.E) (i : Fin (D.length e)) :
    D.graph.Adj (some ⟨e,i⟩) (D.previous e i) := by
  classical
  by_cases hi : i.val=0
  · rw [previous,dif_pos hi]
    cases hp : D.parent e with
    | none => simp [tip,graph,hp,hi]
    | some f =>
      simp only [tip,graph]
      right; right
      exact ⟨hp,by have := D.positive f; simp only [pathLast]; omega,hi⟩
  · rw [previous,dif_neg hi]
    apply Or.inl
    exact ⟨rfl,Or.inr (by dsimp; omega)⟩

 theorem previous_ne_next (D : OrderedBranchPacketData) (e : D.E) (i : Fin (D.length e))
    (hi : i.val+1<D.length e) :
    D.previous e i ≠ some ⟨e,⟨i.val+1,hi⟩⟩ := by
  classical
  intro h
  by_cases hz : i.val=0
  · rw [previous,dif_pos hz] at h
    cases hp : D.parent e with
    | none => simp [hp,tip] at h
    | some f =>
      have hef : f=e := by simpa [hp,tip] using congrArg (Option.map Sigma.fst) h
      subst f
      exact D.parent_ne e hp
  · rw [previous,dif_neg hz] at h
    have hh := (Sigma.mk.inj_iff.mp (Option.some.inj h)).2
    have hv := congrArg Fin.val (eq_of_heq hh)
    dsimp at hv
    omega

 theorem previous_ne_child (D : OrderedBranchPacketData) (ha : D.ParentAsymmetric)
    (e : D.E) (i : Fin (D.length e)) (f : D.E) (hf : D.parent f=some e) :
    D.previous e i ≠ some ⟨f,pathFirst (D.positive f)⟩ := by
  classical
  intro h
  by_cases hz : i.val=0
  · rw [previous,dif_pos hz] at h
    cases hp : D.parent e with
    | none => simp [hp,tip] at h
    | some p =>
      have he : p=f := by simpa [hp,tip] using congrArg (Option.map Sigma.fst) h
      subst p
      exact ha e f hp hf
  · rw [previous,dif_neg hz] at h
    have he : e=f := by simpa using congrArg (Option.map Sigma.fst) h
    subst f
    exact D.parent_ne e hf

/-- Every inserted nonterminal vertex has two distinct actual neighbors. -/
theorem internal_not_leaf (D : OrderedBranchPacketData) (e : D.E) (i : Fin (D.length e))
    (hi : i.val+1<D.length e) : ¬ IsLeaf D.graph (some ⟨e,i⟩) := by
  rintro ⟨w,hw,hu⟩
  have hp := hu (D.previous e i) (D.previous_adj e i)
  have hn := hu (some ⟨e,⟨i.val+1,hi⟩⟩) (Or.inl ⟨rfl,Or.inl rfl⟩)
  exact D.previous_ne_next e i hi (hp.trans hn.symm)

 theorem leaf_is_original (D : OrderedBranchPacketData) {v : D.Vertex}
    (hv : IsLeaf D.graph v) : ∃ x : Option D.E, D.tip x=v := by
  cases v with
  | none => exact ⟨none,rfl⟩
  | some v =>
    rcases v with ⟨e,i⟩
    have hi : i.val+1=D.length e := by
      have := i.isLt
      by_contra h
      exact D.internal_not_leaf e i (by omega) hv
    refine ⟨some e,?_⟩
    change some (⟨e,pathLast (D.positive e)⟩ : Σ e,Fin (D.length e))=some ⟨e,i⟩
    congr 2
    apply Fin.ext
    dsimp [pathLast]
    omega

/-- At a distal original endpoint with no children, the preceding path vertex
is its only neighbor. -/
theorem tip_neighbor_of_no_children (D : OrderedBranchPacketData) (e : D.E)
    (he : ∀ f,D.parent f≠some e) (y : D.Vertex)
    (hy : D.graph.Adj (D.tip (some e)) y) :
    y=D.previous e (pathLast (D.positive e)) := by
  classical
  let i := pathLast (D.positive e)
  have hil : i.val+1=D.length e := by dsimp [i,pathLast]; have := D.positive e; omega
  change D.graph.Adj (some ⟨e,i⟩) y at hy
  change y=D.previous e i
  cases y with
  | none =>
    have hz := hy.2
    rw [previous,dif_pos hz,hy.1]
    rfl
  | some y =>
    rcases y with ⟨f,j⟩
    rcases hy with ⟨hef,hij⟩ | ⟨hfe,_,_⟩ | ⟨hef,hjl,hiz⟩
    · subst f
      have hij' : j.val+1=i.val := by have := j.isLt; rcases hij with h|h <;> omega
      have hiz : i.val≠0 := by omega
      rw [previous,dif_neg hiz]
      congr 2
      apply Fin.ext
      dsimp
      omega
    · exact (he f hfe).elim
    · rw [previous,dif_pos hiz,hef]
      change some (⟨f,j⟩ : Σ e,Fin (D.length e))=some ⟨f,pathLast (D.positive f)⟩
      congr 2
      apply Fin.ext
      dsimp [pathLast]
      omega

 theorem tip_leaf_iff_no_children (D : OrderedBranchPacketData) (ha : D.ParentAsymmetric)
    (e : D.E) : IsLeaf D.graph (D.tip (some e)) ↔ ∀ f,D.parent f≠some e := by
  constructor
  · rintro ⟨w,hw,hu⟩ f hf
    have hp := hu (D.previous e (pathLast (D.positive e))) (D.previous_adj e _)
    have hc := hu (some ⟨f,pathFirst (D.positive f)⟩) (Or.inr (Or.inl
      ⟨hf,by have := D.positive e; simp only [pathLast]; omega,rfl⟩))
    exact D.previous_ne_child ha e _ f hf (hp.trans hc.symm)
  · intro h
    exact ⟨D.previous e (pathLast (D.positive e)),D.previous_adj e _,D.tip_neighbor_of_no_children e h⟩

 theorem root_leaf_iff_unique_child (D : OrderedBranchPacketData) :
    IsLeaf D.graph none ↔ ∃! e,D.parent e=none := by
  constructor
  · rintro ⟨w,hw,hu⟩
    cases w with
    | none => exact hw.elim
    | some w =>
      rcases w with ⟨e,i⟩
      refine ⟨e,hw.1,?_⟩
      intro f hf
      have hh := hu (some ⟨f,pathFirst (D.positive f)⟩) ⟨hf,rfl⟩
      simpa using congrArg (Option.map Sigma.fst) hh
  · rintro ⟨e,he,hu⟩
    refine ⟨some ⟨e,pathFirst (D.positive e)⟩,⟨he,rfl⟩,?_⟩
    intro w hw
    cases w with
    | none => exact hw.elim
    | some w =>
      rcases w with ⟨f,i⟩
      have hf := hu f hw.1
      subst f
      congr 2
      exact Fin.ext hw.2

/-- Leaf status of an original vertex depends only on the parent relation. -/
def LeafName (D : OrderedBranchPacketData) : Option D.E → Prop
  | none => ∃! e,D.parent e=none
  | some e => ∀ f,D.parent f≠some e

 theorem tip_leaf_iff (D : OrderedBranchPacketData) (ha : D.ParentAsymmetric) (v : Option D.E) :
    IsLeaf D.graph (D.tip v) ↔ D.LeafName v := by
  cases v with
  | none => exact D.root_leaf_iff_unique_child
  | some e => exact D.tip_leaf_iff_no_children ha e

/-- Actual leaves are in bijection with the original length-independent names. -/
noncomputable def leafNameEquiv (D : OrderedBranchPacketData) (ha : D.ParentAsymmetric) :
    {v : Option D.E // D.LeafName v} ≃ Leaves D.graph :=
  Equiv.ofBijective (fun v=>⟨D.tip v.val,(D.tip_leaf_iff ha v.val).mpr v.property⟩) ⟨by
    intro x y h
    apply Subtype.ext
    exact D.originalVertex.injective (congrArg Subtype.val h),by
    intro v
    obtain ⟨x,hx⟩ := D.leaf_is_original v.property
    refine ⟨⟨x,(D.tip_leaf_iff ha x).mp (hx.symm ▸ v.property)⟩,?_⟩
    exact Subtype.ext hx⟩

end ExactPath.OrderedBranchPacketData

namespace ExactPath
open TreeBranchPattern

 theorem orderedBranch_parent_asymmetric {V : Type} {G : SimpleGraph V} {r : V}
    (R : RootedEdgeEncoding G r) (length : {v : V // v≠r} → ℕ)
    (positive : ∀ e,0<length e) :
    (OrderedBranchPacketData.ofRooted R length positive).ParentAsymmetric := by
  classical
  intro e f hef hfe
  have hp (x y : {v : V // v≠r})
      (hxy : (OrderedBranchPacketData.ofRooted R length positive).parent x=some y) :
      R.rank y.val<R.rank x.val := by
    have h := R.parent_lt x.val x.property
    simp only [OrderedBranchPacketData.ofRooted] at hxy
    split_ifs at hxy with he
    have hv := congrArg (fun z : Option {v : V // v≠r} => z.map Subtype.val) hxy
    simp only [Option.map_some,Option.some.injEq] at hv
    simpa only [hv] using h
  have h₁ := hp e f hef
  have h₂ := hp f e hfe
  omega

/-- Actual original leaves and subdivision leaves are equivalent, with internal
vertices excluded by the explicit predecessor/successor proof. -/
noncomputable def orderedBranchSubdivisionLeavesEquiv {V : Type} {G : SimpleGraph V} {r : V}
    (R : RootedEdgeEncoding G r) (length : {v : V // v≠r} → ℕ)
    (positive : ∀ e,0<length e) :
    Leaves (OrderedBranchPacketData.ofRooted R length positive).graph ≃ Leaves G := by
  let D := OrderedBranchPacketData.ofRooted R length positive
  let U := OrderedBranchPacketData.ofRooted R (fun _=>1) (fun _=>Nat.zero_lt_one)
  let N : {v : Option D.E // D.LeafName v} ≃ {v : Option U.E // U.LeafName v} :=
    (Equiv.refl _).subtypeEquiv (fun x=>by cases x <;> rfl)
  let E := (D.leafNameEquiv (orderedBranch_parent_asymmetric R length positive)).symm.trans
    (N.trans (U.leafNameEquiv (orderedBranch_parent_asymmetric R (fun _=>1) (fun _=>Nat.zero_lt_one))))
  exact E.trans (isoLeaves U.graph (orderedBranchUnitGraphIso R))

 theorem orderedBranchSubdivision_card_leaves {V : Type} {G : SimpleGraph V} {r : V}
    (R : RootedEdgeEncoding G r) (length : {v : V // v≠r} → ℕ)
    (positive : ∀ e,0<length e) :
    Nat.card (Leaves (OrderedBranchPacketData.ofRooted R length positive).graph) =
      Nat.card (Leaves G) :=
  Nat.card_congr (orderedBranchSubdivisionLeavesEquiv R length positive)

/-- The leaf correspondence uses the already established original-vertex map. -/
theorem orderedBranchOriginalEmbedding_isLeaf {V : Type} {G : SimpleGraph V} {r : V}
    (R : RootedEdgeEncoding G r) (length : {v : V // v≠r} → ℕ)
    (positive : ∀ e,0<length e) (v : V) :
    IsLeaf (OrderedBranchPacketData.ofRooted R length positive).graph
      (orderedBranchOriginalEmbedding R length positive v) ↔ IsLeaf G v := by
  classical
  let D := OrderedBranchPacketData.ofRooted R length positive
  let U := OrderedBranchPacketData.ofRooted R (fun _=>1) (fun _=>Nat.zero_lt_one)
  let x := orderedBranchRootedNames r v
  have hD := D.tip_leaf_iff (orderedBranch_parent_asymmetric R length positive) x
  have hU := U.tip_leaf_iff (orderedBranch_parent_asymmetric R (fun _=>1) (fun _=>Nat.zero_lt_one)) x
  have hnames : D.LeafName x = U.LeafName x := by cases x <;> rfl
  have he : orderedBranchUnitGraphIso R (U.tip x)=v := by
    by_cases hv : v=r
    · subst v
      simp [U,x,orderedBranchRootedNames,OrderedBranchPacketData.tip,
        orderedBranchUnitGraphIso,orderedBranchUnitVertexEquiv,Equiv.coe_fn_mk] <;> rfl
    · simp [U,x,orderedBranchRootedNames,hv,OrderedBranchPacketData.tip,
        orderedBranchUnitGraphIso,orderedBranchUnitVertexEquiv,Equiv.coe_fn_mk] <;> rfl
  have hi := isLeaf_iso_iff U.graph (orderedBranchUnitGraphIso R) (U.tip x)
  rw [he] at hi
  change IsLeaf D.graph (D.tip x) ↔ IsLeaf G v
  exact hD.trans ((Iff.of_eq hnames).trans (hU.symm.trans hi))

end ExactPath
