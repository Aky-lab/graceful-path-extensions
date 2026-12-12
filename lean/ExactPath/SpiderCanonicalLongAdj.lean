import ExactPath.SpiderCanonical
import ExactPath.SpiderAmalgamationAdj

namespace ExactPath
universe u

theorem packetGraph_adj_peripheral {h : ℕ} (V : Fin (h+1) → Type u)
    (G : ∀ i, SimpleGraph (V i)) (r : Fin h → V 0) (w : ∀ i : Fin h, V i.succ)
    (i j : Fin h) (hij : i≠j) (x : V i.succ) (y : V j.succ) :
    ¬(packetGraph V G r w).Adj ⟨i.succ,x⟩ ⟨j.succ,y⟩ := by
  intro hadj
  change s(⟨i.succ,x⟩,⟨j.succ,y⟩) ∈ (packetGraph V G r w).edgeSet at hadj
  rw [packetGraph_edgeSet] at hadj
  obtain ⟨a,ha⟩ := hadj
  have hh := congrArg (Sym2.map Sigma.fst) ha
  cases a with
  | inl a =>
    rcases a with ⟨k,e,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [packetEndpoints,Sym2.map_mk,Function.comp_apply,Sym2.eq_iff] at hh
      rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact hij (Fin.succ_injective _ (h1.symm.trans h2))
      · exact hij (Fin.succ_injective _ (h2.symm.trans h1))
  | inr k =>
    simp only [packetEndpoints,Sym2.map_mk,Sym2.eq_iff] at hh
    rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Fin.succ_ne_zero i h1.symm
    · exact Fin.succ_ne_zero j h1.symm

namespace SpiderAmalgamation
@[simp] theorem adj_cross_rev {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (w : W) (x : {y:W // y≠w}) (y : V) :
    (graph G H r w).Adj (.inr x) (.inl y) ↔ y=r ∧ H.Adj w x.val := by
  rw [SimpleGraph.adj_comm,adj_cross]
end SpiderAmalgamation

namespace SpiderCanonicalLong

theorem adj_iff {h : ℕ} (n : Fin (h+1) → ℕ) (hp : ∀ i,0<n i)
    (i j : Fin (h+1)) (x : Fin (n i)) (y : Fin (n j)) :
    (SpiderCanonical.graph n hp).Adj ⟨i,x⟩ ⟨j,y⟩ ↔
      (i=j ∧ (x.val+1=y.val ∨ y.val+1=x.val)) ∨
      (i=0 ∧ j≠0 ∧ x.val=0 ∧ y.val=0) ∨
      (j=0 ∧ i≠0 ∧ x.val=0 ∧ y.val=0) := by
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [SpiderCanonical.graph,SpiderCanonical.pieces,SimpleGraph.pathGraph_adj]
    | succ j =>
      simp [SpiderCanonical.graph,SpiderCanonical.roots,SpiderCanonical.ports,
        pathFirst,Fin.ext_iff]
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      rw [SimpleGraph.adj_comm]
      simp [SpiderCanonical.graph,SpiderCanonical.roots,SpiderCanonical.ports,
        pathFirst,Fin.ext_iff,and_comm]
    | succ j =>
      by_cases hij : i=j
      · subst j
        simp [SpiderCanonical.graph,SpiderCanonical.pieces,SimpleGraph.pathGraph_adj]
      · have hn := packetGraph_adj_peripheral (SpiderCanonical.Vertex n)
          (SpiderCanonical.pieces n) (SpiderCanonical.roots n hp)
          (SpiderCanonical.ports n hp) i j hij x y
        simp [SpiderCanonical.graph,hn,hij]

end SpiderCanonicalLong
end ExactPath
