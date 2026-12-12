import ExactPath.TipGapSeparationGeometry

namespace ExactPath.TipGap.Finite
open RegularGap
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
universe u

/-- A joint insertion from one fixed initial graceful order, with the literal
old-vertex and new-vertex ranks specified. No intermediate order is required. -/
def JointAt {V : Type u} {G : SimpleGraph V} {n : ℕ}
    (f : GracefulLabeling G n) (r : V) (x y : Fin (n+3)) : Prop :=
  ∃ H : GracefulLabeling (TwoLeaves G r) (n+2),
    ∀ v, (H.label v).val=sumRanks (sumRanks (fun w => openTwo x y (f.label w)) x) y v

def graphLengthSum {V : Type u} [Fintype V] (G : SimpleGraph V) (f : V → ℕ) : ℕ :=
  ∑ e : G.edgeSet, edgeLength f e.val

theorem graceful_length_sum {V : Type u} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (f : GracefulLabeling G n) :
    graphLengthSum G (fun v => (f.label v).val)=∑ i : Fin n, (i.val+1) := by
  simp only [graphLengthSum,f.edge_length]
  exact f.colors.sum_comp (fun i => i.val+1)

theorem leaf_length_sum {V : Type u} [Fintype V] (G : SimpleGraph V) (r : V)
    (f : V ⊕ Fin 1 → ℕ) :
    graphLengthSum (Leaf G r) f=graphLengthSum G (fun v => f (.inl v))+
      Nat.dist (f (.inl r)) (f (.inr 0)) := by
  let H : SimpleGraph (Fin 1) := ⊥
  haveI : IsEmpty H.edgeSet := ⟨fun e => by simpa [H] using e.property⟩
  unfold graphLengthSum
  rw [← (bridgeEdgeEquiv G H r 0).sum_comp (fun e => edgeLength f e.val)]
  rw [Fintype.sum_sum_type,Fintype.sum_option]
  simp [bridgeEdge,edgeLength_map,Function.comp_def]

theorem joint_length_sum {V : Type u} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (f : GracefulLabeling G n) (r : V) (x y : Fin (n+3)) (h : JointAt f r x y) :
    graphLengthSum G (fun v => openTwo x y (f.label v))+
      Nat.dist (openTwo x y (f.label r)) x+Nat.dist x.val y.val =
      ∑ i : Fin (n+2), (i.val+1) := by
  obtain ⟨H,hH⟩ := h
  have hs := graceful_length_sum H
  rw [leaf_length_sum,leaf_length_sum] at hs
  simpa only [hH,sumRanks,Sum.elim_inl,Sum.elim_inr] using hs

/-- Once the two final slots are fixed, every successful parent uses the same
bridge length. This follows from the actual complete graceful palette. -/
theorem joint_bridge_length_unique {V : Type u} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (f : GracefulLabeling G n) (r q : V) (x y : Fin (n+3))
    (hr : JointAt f r x y) (hq : JointAt f q x y) :
    Nat.dist (openTwo x y (f.label r)) x=Nat.dist (openTwo x y (f.label q)) x := by
  have h1 := joint_length_sum f r x y hr
  have h2 := joint_length_sum f q x y hq
  omega

theorem openTwo_comm (x y v : ℕ) : openTwo x y v=openTwo y x v := by
  simp only [openTwo,min_comm,max_comm]

/-- Reversing which new vertex occupies the two slots does not change the
unique bridge length, although it changes the bridge's new endpoint. -/
theorem joint_bridge_length_unique_swap {V : Type u} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (f : GracefulLabeling G n)
    (r q : V) (x y : Fin (n+3)) (hr : JointAt f r x y) (hq : JointAt f q y x) :
    Nat.dist (openTwo x y (f.label r)) x=Nat.dist (openTwo x y (f.label q)) y := by
  have h1 := joint_length_sum f r x y hr
  have h2 := joint_length_sum f q y x hq
  simp only [openTwo_comm y x,Nat.dist_comm y.val x.val] at h2
  omega

/-- The old edge of a prospective tip length must change its length, or it
would collide with the new tip edge. -/
theorem joint_old_tip_collision {V : Type u} {G : SimpleGraph V} {n : ℕ}
    (f : GracefulLabeling G n) (r : V) (x y : Fin (n+3)) (h : JointAt f r x y)
    (e : G.edgeSet) :
    edgeLength (fun v => openTwo x y (f.label v)) e.val≠Nat.dist x.val y.val := by
  obtain ⟨H,hH⟩ := h
  let a := bridgeEdgeEquiv G (⊥ : SimpleGraph (Fin 1)) r 0
  let b := bridgeEdgeEquiv (Leaf G r) (⊥ : SimpleGraph (Fin 1)) (.inr 0) 0
  let old := b (.inl (a (.inl e)))
  let tip := b (.inr none)
  have hOld := H.edge_length old
  have hTip := H.edge_length tip
  have hOld' : edgeLength (fun v => openTwo x y (f.label v)) e.val=(H.colors old).val+1 := by
    simpa [old,a,b,bridgeEdge,edgeLength_map,Function.comp_def,hH,sumRanks] using hOld
  have hTip' : Nat.dist x.val y.val=(H.colors tip).val+1 := by
    simpa [tip,b,bridgeEdge,hH,sumRanks] using hTip
  intro heq
  have hc : H.colors old=H.colors tip := Fin.ext (by omega)
  have he : old=tip := H.colors.injective hc
  have hh := b.injective he
  cases hh

end
end ExactPath.TipGap.Finite
