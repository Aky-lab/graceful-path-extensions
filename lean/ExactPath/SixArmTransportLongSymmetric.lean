import ExactPath.SixArmTransportLong

namespace ExactPath.SixArmTransport
set_option linter.unusedSimpArgs false

abbrev LongSymVertex (u : Fin 6 → ℕ) :=
  SpiderAmalgamation.Vertex (LongLeftVertex u)
    (Σ i,SpiderEvenSymmetric.Vertex (u 2) i) (SpiderEvenSymmetric.hub (u 2))

/-- The three equal even legs retain the orientations of the graceful packet. -/
def symMap (u : Fin 6 → ℕ) (hp : ∀ i,0<u i)
    (h23 : u 2=u 3) (h24 : u 2=u 4) : CanonicalVertex u → LongSymVertex u
  | ⟨⟨0,_⟩,x⟩ => .inl (.inr ⟨2*u 0-1-x.val,by have := hp 1; omega⟩)
  | ⟨⟨1,_⟩,x⟩ => .inl (.inr ⟨2*u 0+x.val,by have hx : x.val<2*u 1 := x.isLt; omega⟩)
  | ⟨⟨2,_⟩,x⟩ => .inr ⟨⟨1,⟨2*u 2-1-x.val,by
      change _<2*u 2; have := hp 2; omega⟩⟩,by
      intro he; have h := congrArg (fun z => z.1.val) he
      change (1:ℕ)=0 at h; omega⟩
  | ⟨⟨3,_⟩,x⟩ => .inr ⟨⟨2,⟨x.val,by
      change _<2*u 2; have hx : x.val<2*u 3 := x.isLt; omega⟩⟩,by
      intro he; have h := congrArg (fun z => z.1.val) he
      change (2:ℕ)=0 at h; omega⟩
  | ⟨⟨4,_⟩,x⟩ => .inr ⟨⟨3,⟨2*u 2-1-x.val,by
      change _<2*u 2; have := hp 2; omega⟩⟩,by
      intro he; have h := congrArg (fun z => z.1.val) he
      change (3:ℕ)=0 at h; omega⟩
  | ⟨⟨5,_⟩,x⟩ => .inl (.inl x)

 theorem symMap_injective (u : Fin 6 → ℕ) (hp : ∀ i,0<u i)
    (h23 : u 2=u 3) (h24 : u 2=u 4) :
    Function.Injective (symMap u hp h23 h24) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have hx := x.isLt
  have hy := y.isLt
  have h0 := hp 0
  have h2 := hp 2
  fin_cases i <;> fin_cases j <;>
    simp only [symMap,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
      Sum.inr_ne_inl,Subtype.mk.injEq,Sigma.mk.inj_iff,heq_iff_eq,Fin.ext_iff] at he
  all_goals dsimp at hx hy
  all_goals norm_num at he
  all_goals first | omega | (congr 1 <;> (apply Fin.ext; omega))

 theorem symMap_surjective (u : Fin 6 → ℕ) (hp : ∀ i,0<u i)
    (h23 : u 2=u 3) (h24 : u 2=u 4) :
    Function.Surjective (symMap u hp h23 h24) := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  intro z
  cases z with
  | inl z =>
    cases z with
    | inl x => exact ⟨⟨5,x⟩,rfl⟩
    | inr x =>
      have hx := x.isLt
      by_cases h : x.val<2*u 0
      · refine ⟨⟨0,⟨2*u 0-1-x.val,by omega⟩⟩,?_⟩
        simp only [symMap,Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]
        omega
      · refine ⟨⟨1,⟨x.val-2*u 0,by omega⟩⟩,?_⟩
        simp only [symMap,Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]
        omega
  | inr z =>
    rcases z with ⟨⟨i,x⟩,hz⟩
    have hx := x.isLt
    fin_cases i
    · exfalso
      apply hz
      change (⟨0,x⟩ : Σ i,SpiderEvenSymmetric.Vertex (u 2) i)=⟨0,⟨0,_⟩⟩
      exact congrArg (Sigma.mk (0:Fin 4)) (Fin.ext (by
        have hx' : x.val<1 := hx
        change x.val=0
        omega))
    · have hx' : x.val<2*u 2 := hx
      refine ⟨⟨2,⟨2*u 2-1-x.val,by omega⟩⟩,?_⟩
      apply congrArg Sum.inr
      apply Subtype.ext
      exact congrArg (Sigma.mk (1:Fin 4)) (Fin.ext (by
        change 2*u 2-1-(2*u 2-1-x.val)=x.val
        omega))
    · have hx' : x.val<2*u 2 := hx
      refine ⟨⟨3,⟨x.val,by omega⟩⟩,?_⟩
      rfl
    · have hx' : x.val<2*u 2 := hx
      refine ⟨⟨4,⟨2*u 2-1-x.val,by omega⟩⟩,?_⟩
      apply congrArg Sum.inr
      apply Subtype.ext
      exact congrArg (Sigma.mk (3:Fin 4)) (Fin.ext (by
        change 2*u 2-1-(2*u 2-1-x.val)=x.val
        omega))

 theorem symMap_adj (u : Fin 6 → ℕ) (hp : ∀ i,0<u i)
    (h23 : u 2=u 3) (h24 : u 2=u 4) (x y : CanonicalVertex u) :
    (SixArmLongCone.symmetricGraph u hp).Adj (symMap u hp h23 h24 x) (symMap u hp h23 h24 y) ↔
      (SpiderCanonical.sixGraph u hp).Adj x y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  rw [SpiderCanonicalLong.adj_iff]
  have hx := x.isLt
  have hy := y.isLt
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have q01 (a : SpiderEvenSymmetric.Vertex (u 2) 0)
      (b : SpiderEvenSymmetric.Vertex (u 2) 1) :
      (SpiderEvenSymmetric.graph (u 2) (hp 2)).Adj ⟨0,a⟩ ⟨1,b⟩ ↔
        a=SpiderEvenSymmetric.roots (u 2) (0:Fin 3) ∧
        b=SpiderEvenSymmetric.ports (u 2) (hp 2) (0:Fin 3) :=
    packetGraph_adj_center (SpiderEvenSymmetric.Vertex (u 2))
      (SpiderEvenSymmetric.pieces (u 2)) (SpiderEvenSymmetric.roots (u 2))
      (SpiderEvenSymmetric.ports (u 2) (hp 2)) (0:Fin 3) a b
  have q02 (a : SpiderEvenSymmetric.Vertex (u 2) 0)
      (b : SpiderEvenSymmetric.Vertex (u 2) 2) :
      (SpiderEvenSymmetric.graph (u 2) (hp 2)).Adj ⟨0,a⟩ ⟨2,b⟩ ↔
        a=SpiderEvenSymmetric.roots (u 2) (1:Fin 3) ∧
        b=SpiderEvenSymmetric.ports (u 2) (hp 2) (1:Fin 3) :=
    packetGraph_adj_center (SpiderEvenSymmetric.Vertex (u 2))
      (SpiderEvenSymmetric.pieces (u 2)) (SpiderEvenSymmetric.roots (u 2))
      (SpiderEvenSymmetric.ports (u 2) (hp 2)) (1:Fin 3) a b
  have q03 (a : SpiderEvenSymmetric.Vertex (u 2) 0)
      (b : SpiderEvenSymmetric.Vertex (u 2) 3) :
      (SpiderEvenSymmetric.graph (u 2) (hp 2)).Adj ⟨0,a⟩ ⟨3,b⟩ ↔
        a=SpiderEvenSymmetric.roots (u 2) (2:Fin 3) ∧
        b=SpiderEvenSymmetric.ports (u 2) (hp 2) (2:Fin 3) :=
    packetGraph_adj_center (SpiderEvenSymmetric.Vertex (u 2))
      (SpiderEvenSymmetric.pieces (u 2)) (SpiderEvenSymmetric.roots (u 2))
      (SpiderEvenSymmetric.ports (u 2) (hp 2)) (2:Fin 3) a b
  have q12 := packetGraph_adj_peripheral (SpiderEvenSymmetric.Vertex (u 2))
    (SpiderEvenSymmetric.pieces (u 2)) (SpiderEvenSymmetric.roots (u 2))
    (SpiderEvenSymmetric.ports (u 2) (hp 2)) (0:Fin 3) (1:Fin 3) (by decide)
  have q13 := packetGraph_adj_peripheral (SpiderEvenSymmetric.Vertex (u 2))
    (SpiderEvenSymmetric.pieces (u 2)) (SpiderEvenSymmetric.roots (u 2))
    (SpiderEvenSymmetric.ports (u 2) (hp 2)) (0:Fin 3) (2:Fin 3) (by decide)
  have q21 := packetGraph_adj_peripheral (SpiderEvenSymmetric.Vertex (u 2))
    (SpiderEvenSymmetric.pieces (u 2)) (SpiderEvenSymmetric.roots (u 2))
    (SpiderEvenSymmetric.ports (u 2) (hp 2)) (1:Fin 3) (0:Fin 3) (by decide)
  have q23 := packetGraph_adj_peripheral (SpiderEvenSymmetric.Vertex (u 2))
    (SpiderEvenSymmetric.pieces (u 2)) (SpiderEvenSymmetric.roots (u 2))
    (SpiderEvenSymmetric.ports (u 2) (hp 2)) (1:Fin 3) (2:Fin 3) (by decide)
  have q31 := packetGraph_adj_peripheral (SpiderEvenSymmetric.Vertex (u 2))
    (SpiderEvenSymmetric.pieces (u 2)) (SpiderEvenSymmetric.roots (u 2))
    (SpiderEvenSymmetric.ports (u 2) (hp 2)) (2:Fin 3) (0:Fin 3) (by decide)
  have q32 := packetGraph_adj_peripheral (SpiderEvenSymmetric.Vertex (u 2))
    (SpiderEvenSymmetric.pieces (u 2)) (SpiderEvenSymmetric.roots (u 2))
    (SpiderEvenSymmetric.ports (u 2) (hp 2)) (2:Fin 3) (1:Fin 3) (by decide)
  fin_cases i <;> fin_cases j
  all_goals simp only [SixArmLongCone.symmetricGraph,symMap,
    SpiderAmalgamation.adj_left,SpiderAmalgamation.adj_cross,
    SpiderAmalgamation.adj_right,SpiderAmalgamation.adj_cross_rev,
    SixArm.longComponent,SixArm.longHub,SpiderEvenSymmetric.hub,
    bridgeGraph_adj_inl,bridgeGraph_adj_inr,bridgeGraph_adj_cross,bridgeGraph_adj_cross']
  all_goals try simp only [q01,q02,q03]
  all_goals try simp only [SpiderEvenSymmetric.graph,packetGraph_adj_same,
    q12,q13,q21,q23,q31,q32]
  all_goals simp only [SpiderEvenSymmetric.pieces,SpiderEvenSymmetric.roots,
    SpiderEvenSymmetric.ports,SpiderEvenSymmetric.endpointHigh,SixArmShortCone.port,
    SimpleGraph.pathGraph_adj,Sum.inl.injEq,Sum.inr.injEq,
    Sum.inl_ne_inr,Sum.inr_ne_inl,Fin.ext_iff,pathFirst,pathLast]
  all_goals dsimp at hx hy ⊢
  all_goals simp only [Fin.ext_iff,Fin.val_mk]
  all_goals norm_num
  all_goals try omega
  all_goals try (first | exact q12 _ _ | exact q13 _ _ | exact q21 _ _ | exact q23 _ _ | exact q31 _ _ | exact q32 _ _)
  all_goals try (constructor <;> rintro ⟨ha,hb⟩)
  all_goals first
    | (have ha' := congrArg Fin.val ha; constructor <;> omega)
    | (have hb' := congrArg Fin.val hb; constructor <;> omega)
    | (constructor <;> first | omega | (apply Fin.ext; dsimp; omega))

noncomputable def symmetricIso (u : Fin 6 → ℕ) (hp : ∀ i,0<u i)
    (h23 : u 2=u 3) (h24 : u 2=u 4) :
    SpiderCanonical.sixGraph u hp ≃g SixArmLongCone.symmetricGraph u hp where
  toEquiv := Equiv.ofBijective (symMap u hp h23 h24)
    ⟨symMap_injective u hp h23 h24,symMap_surjective u hp h23 h24⟩
  map_rel_iff' := by intro x y; exact symMap_adj u hp h23 h24 x y

@[simp] theorem symmetricIso_hub (u : Fin 6 → ℕ) (hp : ∀ i,0<u i)
    (h23 : u 2=u 3) (h24 : u 2=u 4) :
    symmetricIso u hp h23 h24 (SpiderCanonical.sixHub u hp) =
      Sum.inl (SixArm.longHub (u 0) (u 1) (u 5) (hp 0) (hp 1)) := rfl

noncomputable def symmetricToCanonicalIso (u : Fin 6 → ℕ) (hp : ∀ i,0<u i)
    (h23 : u 2=u 3) (h24 : u 2=u 4) :
    SixArmLongCone.symmetricGraph u hp ≃g SpiderCanonical.sixGraph u hp :=
  (symmetricIso u hp h23 h24).symm

end ExactPath.SixArmTransport
