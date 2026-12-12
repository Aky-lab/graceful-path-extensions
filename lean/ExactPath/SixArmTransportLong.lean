import ExactPath.SpiderCanonicalLongAdj
import ExactPath.SixArmLongCone

/-! Literal transport of the two long-cone constructions to the canonical
six-arm graph. The maps below are defined on the actual path vertices. -/
set_option linter.unusedSimpArgs false

namespace ExactPath.SixArmTransport

abbrev CanonicalVertex (u : Fin 6 → ℕ) := Σ i : Fin 6, Fin (2*u i)
abbrev LongLeftVertex (u : Fin 6 → ℕ) := Fin (2*u 5) ⊕ Fin (2*(u 0+u 1))
abbrev LongRightVertex (u : Fin 6 → ℕ) := Fin (2*u 4) ⊕ Fin (2*(u 2+u 3)+1)
abbrev LongVertex (u : Fin 6 → ℕ) :=
  SpiderAmalgamation.Vertex (LongLeftVertex u) (LongRightVertex u)
    (SpiderEvenTriple.hub (u 2) (u 3) (u 4))

/-- Split the two through-paths at their junctions and retain the two bridged arms. -/
def longMap (u : Fin 6 → ℕ) (hp : ∀ i,0<u i) : CanonicalVertex u → LongVertex u
  | ⟨⟨0,_⟩,x⟩ => .inl (.inr ⟨2*u 0-1-x.val,by have := hp 1; omega⟩)
  | ⟨⟨1,_⟩,x⟩ => .inl (.inr ⟨2*u 0+x.val,by have hx : x.val<2*u 1 := x.isLt; omega⟩)
  | ⟨⟨2,_⟩,x⟩ => .inr ⟨.inr ⟨2*u 2-1-x.val,by omega⟩,by
      intro he
      have hv := congrArg Fin.val (Sum.inr.inj he)
      change 2*u 2-1-x.val=2*u 2 at hv
      have := hp 2; omega⟩
  | ⟨⟨3,_⟩,x⟩ => .inr ⟨.inr ⟨2*u 2+1+x.val,by have hx : x.val<2*u 3 := x.isLt; omega⟩,by
      intro he
      have hv := congrArg Fin.val (Sum.inr.inj he)
      change 2*u 2+1+x.val=2*u 2 at hv
      omega⟩
  | ⟨⟨4,_⟩,x⟩ => .inr ⟨.inl x,by simp [SpiderEvenTriple.hub]⟩
  | ⟨⟨5,_⟩,x⟩ => .inl (.inl x)

 theorem longMap_injective (u : Fin 6 → ℕ) (hp : ∀ i,0<u i) :
    Function.Injective (longMap u hp) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have hx := x.isLt
  have hy := y.isLt
  have h0 := hp 0
  have h2 := hp 2
  fin_cases i <;> fin_cases j <;>
    simp only [longMap,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
      Sum.inr_ne_inl,Subtype.mk.injEq,Fin.ext_iff] at he
  all_goals dsimp at hx hy
  all_goals first | omega | (congr 1 <;> (apply Fin.ext; omega))

 theorem longMap_surjective (u : Fin 6 → ℕ) (hp : ∀ i,0<u i) :
    Function.Surjective (longMap u hp) := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  intro z
  cases z with
  | inl z =>
    cases z with
    | inl x => exact ⟨⟨5,x⟩,rfl⟩
    | inr x =>
      have hx := x.isLt
      by_cases h : x.val<2*u 0
      · refine ⟨⟨0,⟨2*u 0-1-x.val,by omega⟩⟩,?_⟩
        simp only [longMap,Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]
        omega
      · refine ⟨⟨1,⟨x.val-2*u 0,by omega⟩⟩,?_⟩
        simp only [longMap,Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]
        omega
  | inr z =>
    rcases z with ⟨z,hz⟩
    cases z with
    | inl x => exact ⟨⟨4,x⟩,rfl⟩
    | inr x =>
      have hx := x.isLt
      have hn : x.val≠2*u 2 := by simpa [SpiderEvenTriple.hub,Fin.ext_iff] using hz
      by_cases h : x.val<2*u 2
      · refine ⟨⟨2,⟨2*u 2-1-x.val,by omega⟩⟩,?_⟩
        simp only [longMap,Sum.inr.injEq,Subtype.mk.injEq,Fin.ext_iff]
        omega
      · refine ⟨⟨3,⟨x.val-(2*u 2+1),by omega⟩⟩,?_⟩
        simp only [longMap,Sum.inr.injEq,Subtype.mk.injEq,Fin.ext_iff]
        omega

 theorem longMap_adj (u : Fin 6 → ℕ) (hp : ∀ i,0<u i)
    (x y : CanonicalVertex u) :
    (SixArmLongCone.nonsymmetricGraph u hp).Adj (longMap u hp x) (longMap u hp y) ↔
      (SpiderCanonical.sixGraph u hp).Adj x y := by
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
  all_goals simp only [SixArmLongCone.nonsymmetricGraph,longMap]

  all_goals simp only [SpiderAmalgamation.adj_left,SpiderAmalgamation.adj_cross,
    SpiderAmalgamation.adj_right,SpiderAmalgamation.adj_cross_rev,SixArm.longComponent,SixArm.longHub,
    SpiderEvenTriple.graph,SpiderEvenTriple.hub,bridgeGraph_adj_inl,
    bridgeGraph_adj_inr,bridgeGraph_adj_cross,bridgeGraph_adj_cross',
    SimpleGraph.pathGraph_adj,Sum.inl.injEq,Sum.inr.injEq,
    Sum.inl_ne_inr,Sum.inr_ne_inl,Fin.ext_iff,pathFirst]
  all_goals dsimp at hx hy ⊢
  all_goals try simp only [Fin.ext_iff,Fin.val_mk]
  all_goals norm_num at *
  all_goals try simp only [Fin.ext_iff,Fin.val_mk]
  all_goals try omega
  all_goals constructor <;> rintro ⟨ha,hb⟩
  all_goals first
    | (have ha' := congrArg Fin.val ha; constructor <;> omega)
    | (have hb' := congrArg Fin.val hb; constructor <;> omega)
    | (constructor <;> first | omega | (apply Fin.ext; dsimp; omega))

/-- Explicit canonical-to-constructed isomorphism for every positive six-arm tuple. -/
noncomputable def nonsymmetricIso (u : Fin 6 → ℕ) (hp : ∀ i,0<u i) :
    SpiderCanonical.sixGraph u hp ≃g SixArmLongCone.nonsymmetricGraph u hp where
  toEquiv := Equiv.ofBijective (longMap u hp)
    ⟨longMap_injective u hp,longMap_surjective u hp⟩
  map_rel_iff' := by intro x y; exact longMap_adj u hp x y

/-- The literal junction is exactly the canonical hub under transport. -/
@[simp] theorem nonsymmetricIso_hub (u : Fin 6 → ℕ) (hp : ∀ i,0<u i) :
    nonsymmetricIso u hp (SpiderCanonical.sixHub u hp) =
      Sum.inl (SixArm.longHub (u 0) (u 1) (u 5) (hp 0) (hp 1)) := rfl

/-- Constructed-to-canonical direction of the explicit isomorphism. -/
noncomputable def nonsymmetricToCanonicalIso (u : Fin 6 → ℕ) (hp : ∀ i,0<u i) :
    SixArmLongCone.nonsymmetricGraph u hp ≃g SpiderCanonical.sixGraph u hp :=
  (nonsymmetricIso u hp).symm

end ExactPath.SixArmTransport
