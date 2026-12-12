import ExactPath.SpiderAlphaSmall
import ExactPath.SpiderCanonicalLongAdj

/-! # Literal canonical four-spider alpha labelings -/
namespace ExactPath.SpiderAlphaSmall
open scoped BigOperators

abbrev FourVertex (u : Fin 4 → ℕ) := Σ i : Fin 4, Fin (2*u i)
abbrev FourPairVertex (u : Fin 4 → ℕ) := SpiderAmalgamation.Vertex
  (Fin (2*(u 0+u 1))) (Fin (2*(u 2+u 3)+1))
  (⟨2*u 2,by omega⟩ : Fin (2*(u 2+u 3)+1))

/-- Split the two paths at their identified junction, retaining every vertex. -/
def fourMap (u : Fin 4 → ℕ) (hp : ∀ i,0<u i) : FourVertex u → FourPairVertex u
  | ⟨⟨0,_⟩,x⟩ => .inl ⟨2*u 0-1-x.val,by have := hp 1; omega⟩
  | ⟨⟨1,_⟩,x⟩ => .inl ⟨2*u 0+x.val,by have hx : x.val<2*u 1 := x.isLt; omega⟩
  | ⟨⟨2,_⟩,x⟩ => .inr ⟨⟨2*u 2-1-x.val,by omega⟩,by
      intro he
      have hv := congrArg Fin.val he
      change 2*u 2-1-x.val=2*u 2 at hv
      have := hp 2; omega⟩
  | ⟨⟨3,_⟩,x⟩ => .inr ⟨⟨2*u 2+1+x.val,by have hx : x.val<2*u 3 := x.isLt; omega⟩,by
      intro he
      have hv := congrArg Fin.val he
      change 2*u 2+1+x.val=2*u 2 at hv
      omega⟩

 theorem fourMap_injective (u : Fin 4 → ℕ) (hp : ∀ i,0<u i) :
    Function.Injective (fourMap u hp) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have hx := x.isLt
  have hy := y.isLt
  have h0 := hp 0
  have h2 := hp 2
  fin_cases i <;> fin_cases j <;>
    simp only [fourMap,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
      Sum.inr_ne_inl,Subtype.mk.injEq,Fin.ext_iff] at he
  all_goals dsimp at hx hy
  all_goals first | omega | (congr 1; apply Fin.ext; omega)

 theorem fourMap_surjective (u : Fin 4 → ℕ) (hp : ∀ i,0<u i) :
    Function.Surjective (fourMap u hp) := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  intro z
  cases z with
  | inl x =>
    have hx := x.isLt
    by_cases h : x.val<2*u 0
    · refine ⟨⟨0,⟨2*u 0-1-x.val,by omega⟩⟩,?_⟩
      simp only [fourMap,Sum.inl.injEq,Fin.ext_iff]
      omega
    · refine ⟨⟨1,⟨x.val-2*u 0,by omega⟩⟩,?_⟩
      simp only [fourMap,Sum.inl.injEq,Fin.ext_iff]
      omega
  | inr z =>
    rcases z with ⟨x,hz⟩
    have hx := x.isLt
    have hn : x.val≠2*u 2 := by simpa [Fin.ext_iff] using hz
    by_cases h : x.val<2*u 2
    · refine ⟨⟨2,⟨2*u 2-1-x.val,by omega⟩⟩,?_⟩
      simp only [fourMap,Sum.inr.injEq,Subtype.mk.injEq,Fin.ext_iff]
      omega
    · refine ⟨⟨3,⟨x.val-(2*u 2+1),by omega⟩⟩,?_⟩
      simp only [fourMap,Sum.inr.injEq,Subtype.mk.injEq,Fin.ext_iff]
      omega

 theorem fourMap_adj (u : Fin 4 → ℕ) (hp : ∀ i,0<u i)
    (x y : FourVertex u) :
    (fourGraph (u 0) (u 1) (u 2) (u 3) (hp 0)).Adj
        (fourMap u hp x) (fourMap u hp y) ↔
      (SpiderCanonical.graph (fun i => 2*u i)
        (fun i => by change 0<2*u i; have := hp i; omega)).Adj x y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  rw [SpiderCanonicalLong.adj_iff]
  have hx := x.isLt
  have hy := y.isLt
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  fin_cases i <;> fin_cases j
  all_goals simp only [fourGraph,fourMap,SpiderAmalgamation.adj_left,
    SpiderAmalgamation.adj_cross,SpiderAmalgamation.adj_right,
    SpiderAmalgamation.adj_cross_rev,SimpleGraph.pathGraph_adj,Fin.ext_iff]
  all_goals dsimp at hx hy ⊢
  all_goals norm_num at *
  all_goals omega

/-- Actual isomorphism from the canonical star packet to its two marked paths. -/
noncomputable def fourIso (u : Fin 4 → ℕ) (hp : ∀ i,0<u i) :
    SpiderCanonical.graph (fun i => 2*u i) (fun i => by change 0<2*u i; have := hp i; omega) ≃g
      fourGraph (u 0) (u 1) (u 2) (u 3) (hp 0) where
  toEquiv := Equiv.ofBijective (fourMap u hp)
    ⟨fourMap_injective u hp,fourMap_surjective u hp⟩
  map_rel_iff' := by intro x y; exact fourMap_adj u hp x y

/-- Every four-leg parity spider with half-widths at least two has an actual
midpoint alpha labeling. No sortedness or relative-length condition is used. -/
theorem four_canonical_alpha (u : Fin 4 → ℕ) (hp : ∀ i,2≤u i) :
    ∃ f : AlphaLabeling
      (SpiderCanonical.graph (fun i => 2*u i) (fun i => by change 0<2*u i; have := hp i; omega))
      (2*(∑ i,u i)-1), f.cut=∑ i,u i := by
  have hp' : ∀ i,0<u i := fun i => by have := hp i; omega
  obtain ⟨f,hf⟩ := four_alpha (u 0) (u 1) (u 2) (u 3) (hp' 0) (hp 2) (hp 3)
  have H : ∃ f : AlphaLabeling
      (SpiderCanonical.graph (fun i => 2*u i) (fun i => by change 0<2*u i; have := hp i; omega))
      (2*(u 0+u 1+u 2+u 3)-1), f.cut=u 0+u 1+u 2+u 3 :=
    ⟨f.pullback (fourIso u hp'),hf⟩
  have hs : (∑ i,u i)=u 0+u 1+u 2+u 3 := by simp [Fin.sum_univ_succ]; omega
  rwa [hs]

/-- The constructed cut is exactly half the vertex palette. -/
theorem four_canonical_balanced (u : Fin 4 → ℕ) (hp : ∀ i,2≤u i) :
    ∃ f : AlphaLabeling
      (SpiderCanonical.graph (fun i => 2*u i)
        (fun i => by change 0<2*u i; have := hp i; omega))
      (2*(∑ i,u i)-1), 2*f.cut=(2*(∑ i,u i)-1)+1 := by
  obtain ⟨f,hf⟩ := four_canonical_alpha u hp
  have hs : 0<∑ i,u i := by
    have h0 := hp 0
    have hh := Finset.single_le_sum (f:=u) (fun i _ => Nat.zero_le (u i))
      (Finset.mem_univ (0 : Fin 4))
    omega
  exact ⟨f,by omega⟩

/-- The canonical spider is an actual tree and is alpha, with no provider input. -/
theorem four_canonical_alpha_tree (u : Fin 4 → ℕ) (hp : ∀ i,2≤u i) :
    (SpiderCanonical.graph (fun i => 2*u i)
      (fun i => by change 0<2*u i; have := hp i; omega)).IsTree ∧
    Alpha (SpiderCanonical.graph (fun i => 2*u i)
      (fun i => by change 0<2*u i; have := hp i; omega)) := by
  obtain ⟨f,_⟩ := four_canonical_alpha u hp
  exact ⟨canonical_isTree _ _,_,⟨f⟩⟩

end ExactPath.SpiderAlphaSmall
