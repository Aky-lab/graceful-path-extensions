import ExactPath.SpiderFive

/-! Canonical centered all-even triples, for literal connector applications. -/
namespace ExactPath.SpiderFive.EvenTripleCanonical
open scoped BigOperators
set_option linter.unusedSimpArgs false

def order (u : Fin 3 → ℕ) : Fin 4 → ℕ := Fin.cases 1 (fun i => 2*u i)
@[simp] theorem order_zero (u : Fin 3 → ℕ) : order u 0=1 := rfl
@[simp] theorem order_one (u : Fin 3 → ℕ) : order u 1=2*u 0 := rfl
@[simp] theorem order_two (u : Fin 3 → ℕ) : order u 2=2*u 1 := rfl
@[simp] theorem order_three (u : Fin 3 → ℕ) : order u 3=2*u 2 := rfl
theorem order_pos (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) : ∀ i,0<order u i := by
  intro i
  induction i using Fin.cases with
  | zero => simp [order]
  | succ i => change 0<2*u i; have := hp i; omega
abbrev Vertex (u : Fin 3 → ℕ) := Σ i : Fin 4,Fin (order u i)
def graph (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) :=
  SpiderCanonical.graph (order u) (order_pos u hp)
def hub (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) : Vertex u :=
  SpiderCanonical.hub (order u) (order_pos u hp)

def tripleMap (u : Fin 3 → ℕ) (_hp : ∀ i,0<u i) :
    Vertex u → Fin (2*u 2) ⊕ Fin (2*(u 0+u 1)+1)
  | ⟨⟨0,_⟩,_⟩ => .inr ⟨2*u 0,by omega⟩
  | ⟨⟨1,_⟩,x⟩ => .inr ⟨2*u 0-1-x.val,by omega⟩
  | ⟨⟨2,_⟩,x⟩ => .inr ⟨2*u 0+1+x.val,by
      have hx : x.val<2*u 1 := x.isLt; omega⟩
  | ⟨⟨3,_⟩,x⟩ => .inl x

theorem tripleMap_injective (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) :
    Function.Injective (tripleMap u hp) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have hx := x.isLt
  have hy := y.isLt
  have h0 := hp 0
  fin_cases i <;> fin_cases j <;>
    simp only [tripleMap,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
      Sum.inr_ne_inl,Fin.ext_iff] at he
  all_goals dsimp at hx hy
  all_goals first | omega | (congr 1 <;> (apply Fin.ext; omega))

theorem tripleMap_surjective (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) :
    Function.Surjective (tripleMap u hp) := by
  have h0 := hp 0
  intro z
  cases z with
  | inl x => exact ⟨⟨3,x⟩,rfl⟩
  | inr x =>
    have hx := x.isLt
    by_cases he : x.val=2*u 0
    · refine ⟨⟨0,⟨0,by simp [order]⟩⟩,?_⟩
      simp only [tripleMap,Sum.inr.injEq,Fin.ext_iff]
      exact he.symm
    · by_cases h : x.val<2*u 0
      · refine ⟨⟨1,⟨2*u 0-1-x.val,by change _<2*u 0; omega⟩⟩,?_⟩
        simp only [tripleMap,Sum.inr.injEq,Fin.ext_iff]
        omega
      · refine ⟨⟨2,⟨x.val-(2*u 0+1),by change _<2*u 1; omega⟩⟩,?_⟩
        simp only [tripleMap,Sum.inr.injEq,Fin.ext_iff]
        omega

theorem tripleMap_adj (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) (x y : Vertex u) :
    (SpiderEvenTriple.graph (u 0) (u 1) (u 2) (hp 2)).Adj
        (tripleMap u hp x) (tripleMap u hp y) ↔ (graph u hp).Adj x y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  change _ ↔ (SpiderCanonical.graph _ _).Adj _ _
  rw [SpiderCanonicalLong.adj_iff]
  have hx := x.isLt
  have hy := y.isLt
  have h0 := hp 0
  have h1 := hp 1
  fin_cases i <;> fin_cases j
  all_goals simp only [tripleMap,SpiderEvenTriple.graph,
    bridgeGraph_adj_inl,bridgeGraph_adj_inr,bridgeGraph_adj_cross,bridgeGraph_adj_cross',
    SimpleGraph.pathGraph_adj,Fin.ext_iff,pathFirst]
  all_goals dsimp at hx hy ⊢
  all_goals norm_num at *
  all_goals try simp only [Fin.ext_iff,Fin.val_mk] at *
  all_goals norm_num at *
  all_goals try omega
  all_goals constructor
  all_goals first
    | (intro he; exact congrArg Fin.val he)
    | (intro he; exact Fin.ext he)

noncomputable def nonsymmetricIso (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) :
    graph u hp ≃g SpiderEvenTriple.graph (u 0) (u 1) (u 2) (hp 2) where
  toEquiv := Equiv.ofBijective (tripleMap u hp)
    ⟨tripleMap_injective u hp,tripleMap_surjective u hp⟩
  map_rel_iff' := by intro x y; exact tripleMap_adj u hp x y

@[simp] theorem nonsymmetricIso_hub (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) :
    nonsymmetricIso u hp (hub u hp)=SpiderEvenTriple.hub (u 0) (u 1) (u 2) := rfl

end ExactPath.SpiderFive.EvenTripleCanonical
