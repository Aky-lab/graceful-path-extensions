import ExactPath.BlockJoin
import ExactPath.EdgeExchange
import ExactPath.PathOrdersGraph

/-! A literal leaf-plus-tail construction. A specially labeled odd path supplies
one leaf and an even path; a single equal-length edge exchange joins the latter
to the prescribed second vertex of the old graph. -/
namespace ExactPath

universe u
variable {V : Type u} {G : SimpleGraph V} {n p : ℕ}

/-- The initial vertex of the odd auxiliary path. -/
def leafTailZero (p : ℕ) : Fin (2*p+1) := ⟨0, by omega⟩

/-- The first vertex of the surviving tail. -/
def leafTailOne (p : ℕ) (hp : 0<p) : Fin (2*p+1) := ⟨1, by omega⟩

/-- The endpoint attached to the old tail tip. -/
def leafTailLast (p : ℕ) : Fin (2*p+1) := ⟨2*p, by omega⟩

/-- Keep the entire old graph, attach vertex zero as a leaf at `u`, and attach
the path on vertices `1,...,2*p` at `r` by its last vertex. -/
def leafTailGraph (G : SimpleGraph V) (u r : V) (p : ℕ) (hp : 0<p) :
    SimpleGraph (V ⊕ Fin (2*p+1)) :=
  exchangeEdge (bridgeGraph G (SimpleGraph.pathGraph (2*p+1)) u (leafTailZero p))
    s(Sum.inr (leafTailZero p), Sum.inr (leafTailOne p hp))
    (Sum.inl r) (Sum.inr (leafTailLast p))

@[simp] theorem leafTailGraph_adj_inl (G : SimpleGraph V) (u r : V)
    (p : ℕ) (hp : 0<p) (a b : V) :
    (leafTailGraph G u r p hp).Adj (.inl a) (.inl b) ↔ G.Adj a b := by
  simp [leafTailGraph, exchangeEdge, SimpleGraph.edge_adj]

@[simp] theorem leafTailGraph_adj_cross (G : SimpleGraph V) (u r : V)
    (p : ℕ) (hp : 0<p) (a : V) (j : Fin (2*p+1)) :
    (leafTailGraph G u r p hp).Adj (.inl a) (.inr j) ↔
      (a=u ∧ j=leafTailZero p) ∨ (a=r ∧ j=leafTailLast p) := by
  simp [leafTailGraph, exchangeEdge, SimpleGraph.edge_adj, eq_comm]

@[simp] theorem leafTailGraph_adj_cross_rev (G : SimpleGraph V) (u r : V)
    (p : ℕ) (hp : 0<p) (j : Fin (2*p+1)) (a : V) :
    (leafTailGraph G u r p hp).Adj (.inr j) (.inl a) ↔
      (a=u ∧ j=leafTailZero p) ∨ (a=r ∧ j=leafTailLast p) := by
  rw [SimpleGraph.adj_comm, leafTailGraph_adj_cross]

@[simp] theorem leafTailGraph_adj_inr (G : SimpleGraph V) (u r : V)
    (p : ℕ) (hp : 0<p) (i j : Fin (2*p+1)) :
    (leafTailGraph G u r p hp).Adj (.inr i) (.inr j) ↔
      (SimpleGraph.pathGraph (2*p+1)).Adj i j ∧ i.val≠0 ∧ j.val≠0 := by
  simp only [leafTailGraph, exchangeEdge, SimpleGraph.sup_adj,
    SimpleGraph.deleteEdges_adj, bridgeGraph_adj_inr, Set.mem_singleton_iff,
    SimpleGraph.edge_adj, Sum.inr.injEq, Sum.inr_ne_inl,
    false_and, and_false, or_false]
  simp only [Sym2.eq_iff, Sum.inr.injEq, Fin.ext_iff,
    leafTailZero, leafTailOne, SimpleGraph.pathGraph_adj]
  omega

/-- The surviving path embeds by shifting every position by one. -/
def leafTailPathHom (G : SimpleGraph V) (u r : V) (p : ℕ) (hp : 0<p) :
    SimpleGraph.pathGraph (2*p) →g leafTailGraph G u r p hp where
  toFun i := .inr ⟨i.val+1, by have := i.isLt; omega⟩
  map_rel' h := by
    rw [leafTailGraph_adj_inr]
    refine ⟨?_, by dsimp; omega, by dsimp; omega⟩
    rcases SimpleGraph.pathGraph_adj.mp h with h | h
    · exact SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp; omega))
    · exact SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp; omega))

/-- Every old vertex embeds without changing any old adjacency. -/
def leafTailOldHom (G : SimpleGraph V) (u r : V) (p : ℕ) (hp : 0<p) :
    G →g leafTailGraph G u r p hp where
  toFun := Sum.inl
  map_rel' h := (leafTailGraph_adj_inl G u r p hp _ _).mpr h

/-- The construction keeps a connected core connected. -/
theorem leafTailGraph_connected (G : SimpleGraph V) (u r : V)
    (p : ℕ) (hp : 0<p) (hG : G.Connected) :
    (leafTailGraph G u r p hp).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl u, ?_⟩
  intro v
  cases v with
  | inl v => exact (hG u v).map (leafTailOldHom G u r p hp)
  | inr i =>
    by_cases hi : i.val=0
    · have he : i=leafTailZero p := Fin.ext hi
      subst i
      exact ((leafTailGraph_adj_cross G u r p hp u (leafTailZero p)).mpr
        (Or.inl ⟨rfl, rfl⟩)).reachable
    · let j : Fin (2*p) := ⟨i.val-1, by have := i.isLt; omega⟩
      let last : Fin (2*p) := ⟨2*p-1, by omega⟩
      have hc : (SimpleGraph.pathGraph (2*p)).Connected :=
        (pathGraph_isTree (2*p) (by omega)).connected
      have hpath := (hc last j).map (leafTailPathHom G u r p hp)
      have he1 : leafTailPathHom G u r p hp last = Sum.inr (leafTailLast p) := by
        apply congrArg Sum.inr
        apply Fin.ext
        dsimp [leafTailPathHom, leafTailLast, last]
        omega
      have he2 : leafTailPathHom G u r p hp j = Sum.inr i := by
        apply congrArg Sum.inr
        apply Fin.ext
        dsimp [leafTailPathHom, j]
        omega
      rw [he1, he2] at hpath
      have hjoin := ((leafTailGraph_adj_cross G u r p hp r (leafTailLast p)).mpr
        (Or.inr ⟨rfl,rfl⟩)).reachable
      exact ((hG u r).map (leafTailOldHom G u r p hp)).trans (hjoin.trans hpath)

/-- A finite tree remains a tree after adding the leaf and tail. -/
theorem leafTailGraph_isTree [Finite V] (G : SimpleGraph V) (u r : V)
    (p : ℕ) (hp : 0<p) (hG : G.IsTree) :
    (leafTailGraph G u r p hp).IsTree := by
  let old : (bridgeGraph G (SimpleGraph.pathGraph (2*p+1)) u
      (leafTailZero p)).edgeSet :=
    ⟨s(Sum.inr (leafTailZero p), Sum.inr (leafTailOne p hp)), by
      simp [leafTailZero, leafTailOne, SimpleGraph.mem_edgeSet,
        SimpleGraph.pathGraph_adj]⟩
  apply exchangeEdge_isTree_of_connected old (Sum.inl r) (Sum.inr (leafTailLast p))
    (by simp)
  · simp only [bridgeGraph_adj_cross]
    rintro ⟨_, he⟩
    have := congrArg Fin.val he
    simp [leafTailLast, leafTailZero] at this
    omega
  · exact bridgeGraph_isTree G _ u _ hG (pathGraph_isTree (2*p+1) (by omega))
  · exact leafTailGraph_connected G u r p hp hG.connected

/-- A supplied special odd-path labeling produces an actual alpha labeling of
the leaf-plus-tail graph. The path hypothesis is finite and explicit; existence
is established separately by the two-point path construction. -/
noncomputable def AlphaLabeling.leafTail (f : AlphaLabeling G n)
    (g : AlphaLabeling (SimpleGraph.pathGraph (2*p+1)) (2*p))
    (u r : V) (x y : ℕ) (hp : p=2*x+y+1)
    (hxu : (f.label u).val=x) (hyr : (f.label r).val=y)
    (hulow : x<f.cut) (hrlow : y<f.cut)
    (hcut : g.cut=p)
    (hzero : (g.label (leafTailZero p)).val=p+x)
    (hone : (g.label (leafTailOne p (by omega))).val=p-1)
    (hlast : (g.label (leafTailLast p)).val=2*p-x) :
    AlphaLabeling (leafTailGraph G u r p (by omega)) (n+2*p+1) := by
  have hppos : 0<p := by omega
  have hmark : (g.label (leafTailZero p)).val = g.cut+(f.label u).val := by omega
  let F := f.blockJoin g u (leafTailZero p) hmark (by omega)
  let old : (bridgeGraph G (SimpleGraph.pathGraph (2*p+1)) u
      (leafTailZero p)).edgeSet :=
    ⟨s(Sum.inr (leafTailZero p), Sum.inr (leafTailOne p hppos)), by
      simp [leafTailZero, leafTailOne, SimpleGraph.mem_edgeSet,
        SimpleGraph.pathGraph_adj]⟩
  have hnew : ¬ (bridgeGraph G (SimpleGraph.pathGraph (2*p+1)) u
      (leafTailZero p)).Adj (Sum.inl r) (Sum.inr (leafTailLast p)) := by
    simp only [bridgeGraph_adj_cross]
    rintro ⟨_, he⟩
    have := congrArg Fin.val he
    simp [leafTailLast, leafTailZero] at this
    omega
  have hlen : edgeLength (fun v => (F.label v).val)
      s(Sum.inl r, Sum.inr (leafTailLast p)) =
      edgeLength (fun v => (F.label v).val) old.val := by
    change Nat.dist (g.cut+(f.label r).val)
      (if (g.label (leafTailLast p)).val<g.cut then (g.label (leafTailLast p)).val
       else (g.label (leafTailLast p)).val+(n+1)) =
      Nat.dist (if (g.label (leafTailZero p)).val<g.cut then (g.label (leafTailZero p)).val
       else (g.label (leafTailZero p)).val+(n+1))
       (if (g.label (leafTailOne p hppos)).val<g.cut then (g.label (leafTailOne p hppos)).val
       else (g.label (leafTailOne p hppos)).val+(n+1))
    rw [hcut, hzero, hone, hlast, hyr]
    simp only [Nat.dist]
    split_ifs <;> omega
  have hcross : ((F.label (Sum.inl r)).val<F.cut ∧
      F.cut≤(F.label (Sum.inr (leafTailLast p))).val) ∨
      ((F.label (Sum.inr (leafTailLast p))).val<F.cut ∧
      F.cut≤(F.label (Sum.inl r)).val) := by
    left
    change g.cut+(f.label r).val<g.cut+f.cut ∧
      g.cut+f.cut ≤ (if (g.label (leafTailLast p)).val<g.cut
        then (g.label (leafTailLast p)).val
        else (g.label (leafTailLast p)).val+(n+1))
    rw [hcut, hyr, hlast]
    have hc := f.cut_le
    split_ifs <;> omega
  exact F.exchange old (Sum.inl r) (Sum.inr (leafTailLast p))
    (by simp) hnew hlen hcross

section LabelValues

variable (f : AlphaLabeling G n)
    (g : AlphaLabeling (SimpleGraph.pathGraph (2*p+1)) (2*p))
    (u r : V) (x y : ℕ) (hp : p=2*x+y+1)
    (hxu : (f.label u).val=x) (hyr : (f.label r).val=y)
    (hulow : x<f.cut) (hrlow : y<f.cut)
    (hcut : g.cut=p)
    (hzero : (g.label (leafTailZero p)).val=p+x)
    (hone : (g.label (leafTailOne p (by omega))).val=p-1)
    (hlast : (g.label (leafTailLast p)).val=2*p-x)

@[simp] theorem AlphaLabeling.leafTail_label :
    (f.leafTail g u r x y hp hxu hyr hulow hrlow hcut hzero hone hlast).label =
      blockLabel f.toGracefulLabeling g := rfl

@[simp] theorem AlphaLabeling.leafTail_cut :
    (f.leafTail g u r x y hp hxu hyr hulow hrlow hcut hzero hone hlast).cut =
      p+f.cut := by change g.cut+f.cut=p+f.cut; rw [hcut]

@[simp] theorem AlphaLabeling.leafTail_label_old (v : V) :
    ((f.leafTail g u r x y hp hxu hyr hulow hrlow hcut hzero hone hlast).label
      (.inl v)).val = p+(f.label v).val := by
  rw [AlphaLabeling.leafTail_label, blockLabel_inl, hcut]

@[simp] theorem AlphaLabeling.leafTail_label_tip :
    ((f.leafTail g u r x y hp hxu hyr hulow hrlow hcut hzero hone hlast).label
      (.inr (leafTailOne p (by omega)))).val = p-1 := by
  rw [AlphaLabeling.leafTail_label, blockLabel_inr, hcut, hone]
  simp only [show p-1<p by omega, if_true]

end LabelValues

end ExactPath
