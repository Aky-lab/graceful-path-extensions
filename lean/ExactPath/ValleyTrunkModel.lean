import ExactPath.ValleyTrunkPlant
import ExactPath.ConnectorGraph

/-! Computed flat models for the literal prescribed-trunk construction. -/
namespace ExactPath.ValleyPattern

/-- Finite arm data, with its actual occupied sites. This is numerical data,
not an assumed representation of any source graph. -/
structure TrunkFlatData where
  A : Type
  total : ℕ
  site : A → ℕ
  side : A → ℕ
  bound : ∀ a, site a ≤ total
  distinct : Function.Injective site
  specs : List (ℕ × ℕ)
  specs_iff : ∀ p, p ∈ specs ↔ ∃ a, site a=p.1 ∧ side a=p.2

namespace TrunkFlatData

def graph (D : TrunkFlatData) := flatSpineGraph D.total D.A D.site D.side

def tip (D : TrunkFlatData) : FlatSpineVertex D.total D.A D.side :=
  .inl ⟨D.total,by omega⟩

def append (D : TrunkFlatData) (k : ℕ) : TrunkFlatData where
  A := D.A
  total := D.total+k
  site := D.site
  side := D.side
  bound := fun a => (D.bound a).trans (Nat.le_add_right _ _)
  distinct := D.distinct
  specs := D.specs
  specs_iff := D.specs_iff

def plant (D : TrunkFlatData) (d : ℕ) : TrunkFlatData where
  A := Option D.A
  total := D.total+1
  site := plantSite D.site D.total
  side := plantSide D.side d
  bound := by
    intro a
    cases a with
    | none => exact le_rfl
    | some a => exact (D.bound a).trans (Nat.le_add_right _ _)
  distinct := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => have := D.bound b; dsimp [plantSite] at h; omega
    | some a =>
      cases b with
      | none => have := D.bound a; dsimp [plantSite] at h; omega
      | some b => exact congrArg some (D.distinct h)

  specs := (D.total+1,d)::D.specs
  specs_iff := by
    intro p
    rw [List.mem_cons,D.specs_iff]
    constructor
    · rintro (h | ⟨a,ha,hb⟩)
      · exact ⟨none,by simpa only [plantSite,Prod.mk.injEq] using (Prod.mk.inj h.symm)⟩
      · exact ⟨some a,ha,hb⟩
    · rintro ⟨a,ha,hb⟩
      cases a with
      | none => exact Or.inl (Prod.ext ha.symm hb.symm)
      | some a => exact Or.inr ⟨a,ha,hb⟩

def initial (left : ℕ) : TrunkFlatData where
  A := Empty
  total := left-1
  site := Empty.elim
  side := Empty.elim
  bound := fun a => Empty.elim a
  distinct := fun a => Empty.elim a
  specs := []
  specs_iff := by intro p; simp only [List.not_mem_nil, false_iff]; rintro ⟨a,_⟩; exact Empty.elim a

/-- Internal rooted isomorphism certificate, constructed recursively below. -/
structure RootIso (R : ChainRoot) (D : TrunkFlatData) where
  iso : R.graph ≃g D.graph
  root_eq : iso R.root = D.tip

noncomputable def RootIso.append {R : ChainRoot} {D : TrunkFlatData}
    (F : RootIso R D) (k : ℕ) (hk : 0 < k) :
    RootIso (attachExterior R k hk) (D.append k) := by
  let b := bridgeGraphCongr F.iso (SimpleGraph.Iso.refl (G := SimpleGraph.pathGraph k))
    R.root (pathFirst hk)
  let b' : (attachExterior R k hk).graph ≃g
      bridgeGraph D.graph (SimpleGraph.pathGraph k) D.tip (pathFirst hk) :=
    { toEquiv := b.toEquiv
      map_rel_iff' := by intro x y; simpa only [F.root_eq] using b.map_rel_iff }
  let f := b'.trans (appendSpineIso D.total D.site D.side D.bound k hk)
  refine ⟨f,?_⟩
  change appendSpineMap D.total D.side k (.inr (pathLast hk)) = (D.append k).tip
  apply congrArg Sum.inl
  apply Fin.ext
  dsimp [appendSpineMap,TrunkFlatData.append,tip,pathLast]
  omega

noncomputable def RootIso.plant {R : ChainRoot} {D : TrunkFlatData}
    (F : RootIso R D) (d : ℕ) : RootIso (plantJunction R d) (D.plant d) := by
  let b := bridgeGraphCongr F.iso (SimpleGraph.Iso.refl (G := SimpleGraph.pathGraph (d+1)))
    R.root (pathFirst (by omega))
  let b' : (plantJunction R d).graph ≃g
      bridgeGraph D.graph (SimpleGraph.pathGraph (d+1)) D.tip (pathFirst (by omega)) :=
    { toEquiv := b.toEquiv
      map_rel_iff' := by intro x y; simpa only [F.root_eq] using b.map_rel_iff }
  let f := b'.trans (plantSpineIso D.total D.site D.side D.bound d)
  refine ⟨f,?_⟩
  rfl

noncomputable def initialIso (left : ℕ) (hl : 0 < left) :
    RootIso (initialExterior left hl) (initial left) := by
  have he : left=left-1+1 := by omega
  let e : Fin left ≃ FlatSpineVertex (left-1) Empty Empty.elim :=
    Equiv.ofBijective (fun i => Sum.inl (Fin.cast he i)) (by
      constructor
      · intro i j h
        exact Fin.cast_injective he (Sum.inl.inj h)
      · intro x
        cases x with
        | inl i => exact ⟨Fin.cast he.symm i,by simp⟩
        | inr a => exact Empty.elim a.1)
  let f : (initialExterior left hl).graph ≃g (initial left).graph :=
    { toEquiv := e
      map_rel_iff' := by
        intro i j
        change (i.val+1=j.val ∨ j.val+1=i.val) ↔ (SimpleGraph.pathGraph left).Adj i j
        exact SimpleGraph.pathGraph_adj.symm }
  refine ⟨f,?_⟩
  rfl

end TrunkFlatData
end ExactPath.ValleyPattern
