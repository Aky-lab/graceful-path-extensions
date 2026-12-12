import ExactPath.PathOrdersGraph
import ExactPath.NestedPacketPacking

/-! # Actual six-arm packet construction in the strict short cone

For sorted positive widths `u`, with `u 5 < u 0 + u 1`, this constructs
an actual graceful graph with hub zero and legs
`2*u 0-1, 2*u 1, 2*u 4, 2*u 3, 2*u 5, 2*u 2`.
No graph-labeling provider is assumed: all six path indexings are constructed.
-/
namespace ExactPath.SixArmShortCone
open scoped BigOperators
open NestedPacket

def widths (u : Fin 6 → ℕ) : Fin 6 → ℕ := ![u 0,u 1,u 4,u 3,u 5,u 2]
def high : Fin 6 → Bool := ![false,true,false,true,false,true]
def indices (u : Fin 6 → ℕ) : Fin 6 → ℕ :=
  ![0, u 0-1, 2*u 2-(u 0+u 1), u 0+u 1-u 4-1,
    2*(u 5+u 2)-(u 0+u 1+u 4+u 3), u 0+u 1+u 4-u 3-u 5-1]

def port (b : ℕ) (hb : 0<b) (hi : Bool) : Fin (2*b) :=
  if hi then pathLast (by omega) else pathFirst (by omega)

theorem endpoint_indexing (b e : ℕ) (he : e<b) (hi : Bool) :
    ∃ f : AlphaIndexing (SimpleGraph.pathGraph (2*b)) b b,
      f.vertex (port b (by omega) hi) =
        if hi then Sum.inr ⟨e,he⟩ else Sum.inl ⟨e,he⟩ := by
  let d := if hi then b-1-e else e
  have hd : d<b := by dsimp [d]; split <;> omega
  obtain ⟨f,hf,hf0,hfl⟩ := exists_even_alpha_path_order b d hd
  have main : ∀ hp : 0<b+b,
      ∃ I : AlphaIndexing (SimpleGraph.pathGraph (b+b)) b b,
        I.vertex (if hi then pathLast hp else pathFirst hp)=
          if hi then Sum.inr ⟨e,he⟩ else Sum.inl ⟨e,he⟩ := by
    intro hp
    let I := hf.toAlphaIndexing hp
    refine ⟨I,?_⟩
    have hidx := hf.toAlphaIndexing_index hp
    have hside := hf.toAlphaIndexing_isLeft hp
    cases hi <;> simp only [Bool.false_eq_true,if_false,if_true]
    · have h0 := hidx (pathFirst hp)
      have hs := hside (pathFirst hp)
      cases h : I.vertex (pathFirst hp) with
      | inl j =>
        apply congrArg Sum.inl; apply Fin.ext
        change classIndex (I.vertex (pathFirst hp))=f 0 at h0
        simpa [h,classIndex,hf0,d] using h0
      | inr j =>
        change (I.vertex (pathFirst hp)).isLeft=decide (0%2=0) at hs
        simp [h] at hs
    · have hl := hidx (pathLast hp)
      have hs := hside (pathLast hp)
      cases h : I.vertex (pathLast hp) with
      | inl j =>
        change (I.vertex (pathLast hp)).isLeft=decide ((b+b-1)%2=0) at hs
        simp only [h,Sum.isLeft_inl] at hs
        have : (b+b-1)%2=1 := by omega
        simp [this] at hs
      | inr j =>
        apply congrArg Sum.inr; apply Fin.ext
        change classIndex (I.vertex (pathLast hp))=f (b+b-1) at hl
        rw [show b+b-1=2*b-1 by omega,hfl] at hl
        have hj : j.val=b-1-(b-1-e) := by simpa [h,classIndex,d] using hl
        change j.val=e
        omega
  rw [show b+b=2*b by omega] at main
  exact main (by omega)

theorem index_bounds (u : Fin 6 → ℕ) (hs : Monotone u) (hp : 0<u 0)
    (hc : u 5<u 0+u 1) (i : Fin 6) : indices u i < widths u i := by
  have h01 := hs (show (0:Fin 6)≤1 by decide)
  have h12 := hs (show (1:Fin 6)≤2 by decide)
  have h23 := hs (show (2:Fin 6)≤3 by decide)
  have h34 := hs (show (3:Fin 6)≤4 by decide)
  have h45 := hs (show (4:Fin 6)≤5 by decide)
  fin_cases i <;> simp [indices,widths] <;> omega

theorem widths_pos (u : Fin 6 → ℕ) (hs : Monotone u) (hp : 0<u 0)
    (i : Fin 6) : 0<widths u i := by
  have h j : 0<u j := lt_of_lt_of_le hp (hs (Fin.zero_le j))
  fin_cases i <;> simp [widths,h]

/-- Bijection assigning all five missing lengths, in the physical packet order. -/
noncomputable def assignment : Fin 5 ≃ Fin 5 :=
  Equiv.ofBijective (fun i => (![0,4,1,3,2] : Fin 5 → Fin 5) i) (by decide)

abbrev Vertex (u : Fin 6 → ℕ) (i : Fin 6) := Fin (2*widths u i)
def pieces (u : Fin 6 → ℕ) (i : Fin 6) : SimpleGraph (Vertex u i) :=
  SimpleGraph.pathGraph (2*widths u i)

def roots (u : Fin 6 → ℕ) (hp : 0<u 0) : Fin 5 → Vertex u 0 :=
  fun _ => pathFirst (by simp [widths]; omega)
def ports (u : Fin 6 → ℕ) (hs : Monotone u) (hp : 0<u 0) (i : Fin 5) :
    Vertex u i.succ := port _ (widths_pos u hs hp i.succ) (high i.succ)
def graph (u : Fin 6 → ℕ) (hs : Monotone u) (hp : 0<u 0) :=
  packetGraph (Vertex u) (pieces u) (roots u hp) (ports u hs hp)
def hub (u : Fin 6 → ℕ) (hp : 0<u 0) : Σ i, Vertex u i :=
  ⟨0,pathFirst (by simp [widths]; omega)⟩

noncomputable def indexing (u : Fin 6 → ℕ) (hs : Monotone u) (hp : 0<u 0)
    (hc : u 5<u 0+u 1) (i : Fin 6) :
    AlphaIndexing (pieces u i) (widths u i) (widths u i) :=
  (endpoint_indexing (widths u i) (indices u i) (index_bounds u hs hp hc i) (high i)).choose

theorem indexing_port (u : Fin 6 → ℕ) (hs : Monotone u) (hp : 0<u 0)
    (hc : u 5<u 0+u 1) (i : Fin 6) :
    (indexing u hs hp hc i).vertex (port _ (widths_pos u hs hp i) (high i)) =
      if high i then Sum.inr ⟨indices u i,index_bounds u hs hp hc i⟩
      else Sum.inl ⟨indices u i,index_bounds u hs hp hc i⟩ :=
  (endpoint_indexing (widths u i) (indices u i) (index_bounds u hs hp hc i) (high i)).choose_spec

theorem root_rank (u : Fin 6 → ℕ) (hs : Monotone u) (hp : 0<u 0)
    (hc : u 5<u 0+u 1) :
    (vertexRank (indexing u hs hp hc) (hub u hp)).val=0 := by
  have he := indexing_port u hs hp hc 0
  simp only [high,Matrix.cons_val_zero,Bool.false_eq_true,if_false,port] at he
  change (rank (widths u) (widths u) ⟨0,(indexing u hs hp hc 0).vertex _⟩).val=0
  change (rank (widths u) (widths u) ⟨0,(indexing u hs hp hc 0).vertex (pathFirst _)⟩).val=0
  rw [he,rank_low]
  simp [blockPrefix,indices]

 theorem bridge_distance (u : Fin 6 → ℕ) (hs : Monotone u) (hp : 0<u 0)
    (hc : u 5<u 0+u 1) (i : Fin 5) :
    Nat.dist (vertexRank (indexing u hs hp hc) ⟨0,roots u hp i⟩).val
      (vertexRank (indexing u hs hp hc) ⟨i.succ,ports u hs hp i⟩).val =
      innerOrder (fun j => widths u j+widths u j) (assignment i).castSucc := by
  have hr := root_rank u hs hp hc
  change Nat.dist (vertexRank (indexing u hs hp hc) (hub u hp)).val _=_
  rw [hr]
  simp only [Nat.dist_zero_left]
  change (rank (widths u) (widths u)
    ⟨i.succ,(indexing u hs hp hc i.succ).vertex (ports u hs hp i)⟩).val=_
  unfold ports
  rw [indexing_port]
  have h01 := hs (show (0:Fin 6)≤1 by decide)
  have h12 := hs (show (1:Fin 6)≤2 by decide)
  have h23 := hs (show (2:Fin 6)≤3 by decide)
  have h34 := hs (show (3:Fin 6)≤4 by decide)
  have h45 := hs (show (4:Fin 6)≤5 by decide)
  fin_cases i <;> dsimp [high] <;>
    first | rw [rank_high] | rw [rank_low]
  all_goals
    rw [prefix_eq_filter]
    simp [assignment,innerOrder,Finset.sum_filter,
      widths,indices,Fin.sum_univ_succ]
    omega


/-- The full strict-cone six-arm actual graph, with all endpoint and missing
length conditions discharged, has a graceful labeling with hub zero. -/
theorem graceful_zero (u : Fin 6 → ℕ) (hs : Monotone u) (hp : 0<u 0)
    (hc : u 5<u 0+u 1) :
    ∃ f : GracefulLabeling (graph u hs hp)
        ((∑ i, (widths u i+widths u i))-1),
      (f.label (hub u hp)).val=0 := by
  refine ⟨gracefulPacking (indexing u hs hp hc) (roots u hp) (ports u hs hp)
    assignment (bridge_distance u hs hp hc),?_⟩
  exact root_rank u hs hp hc

 theorem isTree (u : Fin 6 → ℕ) (hs : Monotone u) (hp : 0<u 0)
    (hc : u 5<u 0+u 1) : (graph u hs hp).IsTree := by
  apply packing_isTree (indexing u hs hp hc)
  intro i
  exact pathGraph_isTree _ (by have := widths_pos u hs hp i; omega)

/-- Permuting the path widths preserves the total prescribed arm size. -/
theorem total_order (u : Fin 6 → ℕ) :
    (∑ i, (widths u i+widths u i))=2*∑ i,u i := by
  simp [widths,Fin.sum_univ_succ]
  omega

/-- Standard edge-count version of the strict-cone conclusion. -/
theorem graceful_zero_standard (u : Fin 6 → ℕ) (hs : Monotone u) (hp : 0<u 0)
    (hc : u 5<u 0+u 1) :
    ∃ f : GracefulLabeling (graph u hs hp) (2*(∑ i,u i)-1),
      (f.label (hub u hp)).val=0 := by
  have h := graceful_zero u hs hp hc
  rw [total_order] at h
  exact h

/-- No acyclicity or target-labeling premise remains in this actual graph theorem. -/
theorem graceful_tree (u : Fin 6 → ℕ) (hs : Monotone u) (hp : 0<u 0)
    (hc : u 5<u 0+u 1) : (graph u hs hp).IsTree ∧ Graceful (graph u hs hp) := by
  obtain ⟨f,_⟩ := graceful_zero_standard u hs hp hc
  exact ⟨isTree u hs hp hc,_,⟨f⟩⟩

end ExactPath.SixArmShortCone
