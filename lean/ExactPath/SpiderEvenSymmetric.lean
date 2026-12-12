import ExactPath.SixArmShortCone

/-! # Rooted graceful labeling for three equal even legs

A singleton hub and three even path packets use the three missing lengths
in the order `6*t, 2*t, 4*t`. All path endpoint ranks are constructed.
-/
namespace ExactPath.SpiderEvenSymmetric
open NestedPacket
open scoped BigOperators

def order (t : ℕ) : Fin 4 → ℕ := Fin.cases 1 (fun _ => 2*t)
def low (t : ℕ) : Fin 4 → ℕ := Fin.cases 1 (fun _ => t)
def high (t : ℕ) : Fin 4 → ℕ := Fin.cases 0 (fun _ => t)
abbrev Vertex (t : ℕ) (i : Fin 4) := Fin (order t i)
def pieces (t : ℕ) (i : Fin 4) : SimpleGraph (Vertex t i) :=
  SimpleGraph.pathGraph (order t i)
def endpointHigh : Fin 3 → Bool := ![true,false,true]
def endpointIndex (t : ℕ) : Fin 3 → ℕ := ![0,t-1,0]
def ports (t : ℕ) (ht : 0<t) (i : Fin 3) : Vertex t i.succ :=
  SixArmShortCone.port t ht (endpointHigh i)
def roots (t : ℕ) : Fin 3 → Vertex t 0 := fun _ => ⟨0,by simp [order]⟩
noncomputable def assignment : Fin 3 ≃ Fin 3 :=
  Equiv.ofBijective (fun i => (![0,2,1] : Fin 3 → Fin 3) i) (by decide)

def graph (t : ℕ) (ht : 0<t) :=
  packetGraph (Vertex t) (pieces t) (roots t) (ports t ht)
def hub (t : ℕ) : Σ i, Vertex t i := ⟨0,⟨0,by simp [order]⟩⟩

theorem endpoint_bound (t : ℕ) (ht : 0<t) (i : Fin 3) : endpointIndex t i<t := by
  fin_cases i <;> simp [endpointIndex] <;> omega

noncomputable def indexing (t : ℕ) (ht : 0<t) (i : Fin 4) :
    AlphaIndexing (pieces t i) (low t i) (high t i) :=
  Fin.cases
    ((IsAlphaPathOrder.walecki (a:=1) (b:=0) (Or.inr rfl)).toAlphaIndexing (by decide))
    (fun j => (SixArmShortCone.endpoint_indexing t (endpointIndex t j)
      (endpoint_bound t ht j) (endpointHigh j)).choose) i

 theorem root_rank (t : ℕ) (ht : 0<t) :
    (vertexRank (indexing t ht) (hub t)).val=0 := by
  have hv : (indexing t ht 0).vertex (⟨0,by simp [order]⟩ : Vertex t 0)=
      Sum.inl (0 : Fin 1) := by
    let x : Fin 1 ⊕ Fin 0 := (indexing t ht 0).vertex ⟨0,by simp [order]⟩
    change x=Sum.inl 0
    cases x with
    | inl j => congr 1; exact Subsingleton.elim _ _
    | inr j => exact j.elim0
  unfold vertexRank
  simp only [Equiv.trans_apply,Equiv.sigmaCongrRight_apply]
  change (rank (low t) (high t) ⟨0,(indexing t ht 0).vertex ⟨0,by simp [order]⟩⟩).val=0
  rw [hv]
  have h := rank_low (low t) (high t) (0 : Fin 4) (⟨0,by simp [low]⟩ : Fin (low t 0))
  exact h.trans (by simp [blockPrefix])

 theorem endpoint_rank (t : ℕ) (ht : 0<t) (i : Fin 3) :
    (indexing t ht i.succ).vertex (ports t ht i)=
      if endpointHigh i then Sum.inr ⟨endpointIndex t i,endpoint_bound t ht i⟩
      else Sum.inl ⟨endpointIndex t i,endpoint_bound t ht i⟩ :=
  (SixArmShortCone.endpoint_indexing t (endpointIndex t i)
    (endpoint_bound t ht i) (endpointHigh i)).choose_spec

 theorem bridge_distance (t : ℕ) (ht : 0<t) (i : Fin 3) :
    Nat.dist (vertexRank (indexing t ht) ⟨0,roots t i⟩).val
      (vertexRank (indexing t ht) ⟨i.succ,ports t ht i⟩).val =
      innerOrder (fun j => low t j+high t j) (assignment i).castSucc := by
  change Nat.dist (vertexRank (indexing t ht) (hub t)).val _=_
  rw [root_rank,Nat.dist_zero_left]
  change (rank (low t) (high t) ⟨i.succ,(indexing t ht i.succ).vertex (ports t ht i)⟩).val=_
  rw [endpoint_rank]
  fin_cases i <;> dsimp [endpointHigh] <;> first | rw [rank_high] | rw [rank_low]
  all_goals
    rw [prefix_eq_filter]
    simp [assignment,innerOrder,Finset.sum_filter,low,high,endpointIndex,Fin.sum_univ_succ]
    omega

 theorem graceful_zero (t : ℕ) (ht : 0<t) :
    ∃ f : GracefulLabeling (graph t ht) (6*t), (f.label (hub t)).val=0 := by
  have h : ∃ f : GracefulLabeling (graph t ht)
      ((∑ i, (low t i+high t i))-1), (f.label (hub t)).val=0 := by
    refine ⟨gracefulPacking (indexing t ht) (roots t) (ports t ht)
      assignment (bridge_distance t ht),?_⟩
    exact root_rank t ht
  have hn : (∑ i, (low t i+high t i))-1=6*t := by
    simp [low,high,Fin.sum_univ_succ]; omega
  rw [hn] at h
  exact h

 theorem isTree (t : ℕ) (ht : 0<t) : (graph t ht).IsTree := by
  apply packing_isTree (indexing t ht)
  intro i
  apply pathGraph_isTree
  induction i using Fin.cases <;> simp [order] <;> omega

end ExactPath.SpiderEvenSymmetric
