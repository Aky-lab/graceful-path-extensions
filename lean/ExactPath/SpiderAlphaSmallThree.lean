import ExactPath.SpiderAlphaSmall
import ExactPath.SpiderCanonicalLongAdj

/-! # Literal canonical three-spider alpha labelings -/
namespace ExactPath.SpiderAlphaSmall
open scoped BigOperators

/-- The first two arms make one path; the final even arm is rooted at an endpoint. -/
noncomputable def threeGraph (a b c : ℕ) (ha : 0<a) :=
  SpiderAmalgamation.graph
    (SimpleGraph.pathGraph (2*(a+b))) (SimpleGraph.pathGraph (2*c+1))
    (⟨2*a-1,by omega⟩ : Fin (2*(a+b))) (pathFirst (by omega))

/-- The three-leg parity construction needs only positive half-widths. -/
theorem three_alpha (a b c : ℕ) (ha : 0<a) :
    ∃ f : AlphaLabeling (threeGraph a b c ha) (2*(a+b+c)-1), f.cut=a+b+c := by
  obtain ⟨g,hg,hg0⟩ := PathZero.even (a+b) ⟨2*a-1,by omega⟩
  have he : AllowedPathEndpoint (2*c+1) 0 := by unfold AllowedPathEndpoint; omega
  obtain ⟨f,hf,hf0,_⟩ := exists_alpha_labeling_path (2*c+1) 0 he
  have h : ∃ F : AlphaLabeling (threeGraph a b c ha)
      ((2*(a+b)-1)+(2*c+1-1)), F.cut=a+b+c := by
    refine ⟨SpiderAmalgamation.zeroAlphaLabeling g f _ _ hg0 hf0
      (by omega) (by omega),?_⟩
    change g.cut+f.cut-1=a+b+c
    omega
  rwa [show (2*(a+b)-1)+(2*c+1-1)=2*(a+b+c)-1 by omega] at h

abbrev ThreeVertex (u : Fin 3 → ℕ) := Σ i : Fin 3, Fin (2*u i)
abbrev ThreePairVertex (u : Fin 3 → ℕ) := SpiderAmalgamation.Vertex
  (Fin (2*(u 0+u 1))) (Fin (2*u 2+1)) (pathFirst (by omega))

/-- Literal split of the through-path and the endpoint-rooted arm. -/
def threeMap (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) : ThreeVertex u → ThreePairVertex u
  | ⟨⟨0,_⟩,x⟩ => .inl ⟨2*u 0-1-x.val,by have := hp 1; omega⟩
  | ⟨⟨1,_⟩,x⟩ => .inl ⟨2*u 0+x.val,by have hx : x.val<2*u 1 := x.isLt; omega⟩
  | ⟨⟨2,_⟩,x⟩ => .inr ⟨⟨x.val+1,by have hx : x.val<2*u 2 := x.isLt; omega⟩,by
      intro he
      have hv := congrArg Fin.val he
      change x.val+1=0 at hv
      omega⟩

 theorem threeMap_injective (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) :
    Function.Injective (threeMap u hp) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have hx := x.isLt
  have hy := y.isLt
  have h0 := hp 0
  fin_cases i <;> fin_cases j <;>
    simp only [threeMap,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
      Sum.inr_ne_inl,Subtype.mk.injEq,Fin.ext_iff] at he
  all_goals dsimp at hx hy
  all_goals first | omega | (congr 1; apply Fin.ext; omega)

 theorem threeMap_surjective (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) :
    Function.Surjective (threeMap u hp) := by
  have h0 := hp 0
  have h1 := hp 1
  intro z
  cases z with
  | inl x =>
    have hx := x.isLt
    by_cases h : x.val<2*u 0
    · refine ⟨⟨0,⟨2*u 0-1-x.val,by omega⟩⟩,?_⟩
      simp only [threeMap,Sum.inl.injEq,Fin.ext_iff]
      omega
    · refine ⟨⟨1,⟨x.val-2*u 0,by omega⟩⟩,?_⟩
      simp only [threeMap,Sum.inl.injEq,Fin.ext_iff]
      omega
  | inr z =>
    rcases z with ⟨x,hz⟩
    have hx := x.isLt
    have hn : x.val≠0 := by
      intro he
      apply hz
      exact Fin.ext he
    refine ⟨⟨2,⟨x.val-1,by omega⟩⟩,?_⟩
    simp only [threeMap,Sum.inr.injEq,Subtype.mk.injEq,Fin.ext_iff]
    omega

 theorem threeMap_adj (u : Fin 3 → ℕ) (hp : ∀ i,0<u i)
    (x y : ThreeVertex u) :
    (threeGraph (u 0) (u 1) (u 2) (hp 0)).Adj
        (threeMap u hp x) (threeMap u hp y) ↔
      (SpiderCanonical.graph (fun i => 2*u i)
        (fun i => by change 0<2*u i; have := hp i; omega)).Adj x y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  rw [SpiderCanonicalLong.adj_iff]
  have hx := x.isLt
  have hy := y.isLt
  have h0 := hp 0
  have h1 := hp 1
  fin_cases i <;> fin_cases j
  all_goals simp only [threeGraph,threeMap,SpiderAmalgamation.adj_left,
    SpiderAmalgamation.adj_cross,SpiderAmalgamation.adj_right,
    SpiderAmalgamation.adj_cross_rev,SimpleGraph.pathGraph_adj,Fin.ext_iff,pathFirst]
  all_goals dsimp at hx hy ⊢
  all_goals norm_num at *
  all_goals omega

noncomputable def threeIso (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) :
    SpiderCanonical.graph (fun i => 2*u i) (fun i => by change 0<2*u i; have := hp i; omega) ≃g
      threeGraph (u 0) (u 1) (u 2) (hp 0) where
  toEquiv := Equiv.ofBijective (threeMap u hp)
    ⟨threeMap_injective u hp,threeMap_surjective u hp⟩
  map_rel_iff' := by intro x y; exact threeMap_adj u hp x y

/-- Actual balanced alpha labeling on every positive three-leg parity tuple. -/
theorem three_canonical_alpha (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) :
    ∃ f : AlphaLabeling
      (SpiderCanonical.graph (fun i => 2*u i) (fun i => by change 0<2*u i; have := hp i; omega))
      (2*(∑ i,u i)-1), f.cut=∑ i,u i := by
  obtain ⟨f,hf⟩ := three_alpha (u 0) (u 1) (u 2) (hp 0)
  have H : ∃ f : AlphaLabeling
      (SpiderCanonical.graph (fun i => 2*u i) (fun i => by change 0<2*u i; have := hp i; omega))
      (2*(u 0+u 1+u 2)-1), f.cut=u 0+u 1+u 2 :=
    ⟨f.pullback (threeIso u hp),hf⟩
  have hs : (∑ i,u i)=u 0+u 1+u 2 := by simp [Fin.sum_univ_succ]; omega
  rwa [hs]

/-- The constructed cut is exactly half the vertex palette. -/
theorem three_canonical_balanced (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) :
    ∃ f : AlphaLabeling
      (SpiderCanonical.graph (fun i => 2*u i)
        (fun i => by change 0<2*u i; have := hp i; omega))
      (2*(∑ i,u i)-1), 2*f.cut=(2*(∑ i,u i)-1)+1 := by
  obtain ⟨f,hf⟩ := three_canonical_alpha u hp
  have hs : 0<∑ i,u i := by
    have h0 := hp 0
    have hh := Finset.single_le_sum (f:=u) (fun i _ => Nat.zero_le (u i))
      (Finset.mem_univ (0 : Fin 3))
    omega
  exact ⟨f,by omega⟩

/-- The canonical spider is an actual tree and is alpha, with no provider input. -/
theorem three_canonical_alpha_tree (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) :
    (SpiderCanonical.graph (fun i => 2*u i)
      (fun i => by change 0<2*u i; have := hp i; omega)).IsTree ∧
    Alpha (SpiderCanonical.graph (fun i => 2*u i)
      (fun i => by change 0<2*u i; have := hp i; omega)) := by
  obtain ⟨f,_⟩ := three_canonical_alpha u hp
  exact ⟨canonical_isTree _ _,_,⟨f⟩⟩

end ExactPath.SpiderAlphaSmall
