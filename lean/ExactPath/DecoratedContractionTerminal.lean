import ExactPath.DecoratedContractionInflation

namespace ExactPath.DecoratedContraction
universe u

def firstFiber (V : Type u) (n : ℕ) : Fin (n+1) → Type u :=
  Fin.cases V (fun _ => PUnit)

def firstFiberGraph {V : Type u} (G : SimpleGraph V) (n : ℕ) :
    ∀ i,SimpleGraph (firstFiber V n i) := Fin.cases G (fun _ => ⊥)

def firstFiberPort {V : Type u} (r : V) (n : ℕ) :
    ∀ i j,(SimpleGraph.pathGraph (n+1)).Adj i j → firstFiber V n i :=
  Fin.cases (fun _ _ => r) (fun _ _ _ => PUnit.unit)

/-- All seed vertices remain themselves; subsequent singleton coordinates are
exactly the new pendant vertices. -/
def firstFiberEquiv (V : Type u) (n : ℕ) : (Σi,firstFiber V n i) ≃ V ⊕ Fin n where
  toFun x := Fin.cases (fun v => Sum.inl v) (fun j _ => Sum.inr j) x.1 x.2
  invFun := Sum.elim (fun v => ⟨0,v⟩) (fun j => ⟨j.succ,PUnit.unit⟩)
  left_inv := by
    rintro ⟨i,x⟩
    refine Fin.cases ?_ (fun j => ?_) i x
    · intro v
      rfl
    · intro v
      cases v
      rfl
  right_inv := by intro x; cases x <;> rfl

/-- A terminal seed replacing the first spine vertex is literally a seed
with its prescribed pendant path, not merely an order-matched graph. -/
def firstFiberIso {V : Type u} (G : SimpleGraph V) (r : V) (n : ℕ) :
    inflate (SimpleGraph.pathGraph (n+1)) (firstFiber V n) (firstFiberGraph G n) (firstFiberPort r n) ≃g
      pendantGraph G r n where
  toEquiv := firstFiberEquiv V n
  map_rel_iff' := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    revert x y
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro x y
      exact (inflate_same (SimpleGraph.pathGraph (n+1)) (firstFiber V n) (firstFiberGraph G n) (firstFiberPort r n) 0 x y).symm
    · intro x y
      change (x=r ∧ j.val=0) ↔ _
      constructor
      · rintro ⟨hx,hj⟩
        right
        refine ⟨?_,hx,?_⟩
        · simp [SimpleGraph.pathGraph_adj]; omega
        · cases y; rfl
      · rintro (⟨h,_⟩ | ⟨h,hx,_⟩)
        · exact (Fin.succ_ne_zero j h.symm).elim
        · exact ⟨hx,by simpa [SimpleGraph.pathGraph_adj] using h⟩
    · intro x y
      change (y=r ∧ i.val=0) ↔ _
      constructor
      · rintro ⟨hy,hi⟩
        right
        refine ⟨?_,?_,hy⟩
        · simp [SimpleGraph.pathGraph_adj]; omega
        · cases x; rfl
      · rintro (⟨h,_⟩ | ⟨h,_,hy⟩)
        · exact (Fin.succ_ne_zero i h).elim
        · exact ⟨hy,by simpa [SimpleGraph.pathGraph_adj] using h⟩
    · intro x y
      change (SimpleGraph.pathGraph n).Adj i j ↔ _
      constructor
      · intro h
        right
        refine ⟨?_,?_,?_⟩
        · simpa [SimpleGraph.pathGraph_adj] using h
        · cases x; rfl
        · cases y; rfl
      · rintro (⟨h,ha⟩ | ⟨h,_,_⟩)
        · exact ha.elim
        · simpa [SimpleGraph.pathGraph_adj] using h

/-- The child terminal uses the reversed coordinate order: the seed is last
and its incoming attachment is the far tip. -/
def lastFiberIso {V : Type u} (G : SimpleGraph V) (r : V) (n : ℕ) :
    inflate (SimpleGraph.pathGraph (n+1))
      (fun i => firstFiber V n (QuotientPacket.pathReversal (n+1) i))
      (fun i => firstFiberGraph G n (QuotientPacket.pathReversal (n+1) i))
      (fun i j h => firstFiberPort r n _ _ ((QuotientPacket.pathReversal (n+1)).map_adj_iff.mpr h)) ≃g
      pendantGraph G r n :=
  (inflateIso (QuotientPacket.pathReversal (n+1)) (firstFiber V n) (firstFiberGraph G n)
    (firstFiberPort r n)).trans (firstFiberIso G r n)

/-- Ordinary pieces contain exactly their coordinate path, with no artificial
old vertex left over from the singleton-fiber presentation. -/
def ordinaryFiberIso (n : ℕ) :
    inflate (SimpleGraph.pathGraph n) (fun _ => PUnit) (fun _ => ⊥)
      (fun _ _ _ => PUnit.unit) ≃g SimpleGraph.pathGraph n where
  toEquiv := {
    toFun := Sigma.fst
    invFun := fun i => ⟨i,PUnit.unit⟩
    left_inv := by rintro ⟨i,x⟩; cases x; rfl
    right_inv := by intro i; rfl }
  map_rel_iff' := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    constructor
    · intro h
      exact Or.inr ⟨h,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
    · rintro (⟨_,h⟩ | ⟨h,_,_⟩)
      · exact h.elim
      · exact h

end ExactPath.DecoratedContraction
