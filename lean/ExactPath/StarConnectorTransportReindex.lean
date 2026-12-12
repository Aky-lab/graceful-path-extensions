import ExactPath.StarConnectorTransport

namespace ExactPath
universe u

/-- Lift a permutation of arms, fixing the distinguished piece at index zero. -/
def packetIndexPerm {h : ℕ} (e : Equiv.Perm (Fin h)) : Equiv.Perm (Fin (h+1)) where
  toFun := Fin.cases 0 (fun i => (e i).succ)
  invFun := Fin.cases 0 (fun i => (e.symm i).succ)
  left_inv := by intro i; induction i using Fin.cases <;> simp
  right_inv := by intro i; induction i using Fin.cases <;> simp

@[simp] theorem packetIndexPerm_zero {h : ℕ} (e : Equiv.Perm (Fin h)) :
    packetIndexPerm e 0 = 0 := rfl
@[simp] theorem packetIndexPerm_succ {h : ℕ} (e : Equiv.Perm (Fin h)) (i : Fin h) :
    packetIndexPerm e i.succ = (e i).succ := rfl

/-- Reordering the nondistinguished pieces changes neither the graph nor any
bridge attachment: both port functions are permuted along with the pieces. -/
def packetReindexIso {h : ℕ} (V : Fin (h+1) → Type u)
    (G : ∀ i, SimpleGraph (V i)) (r : Fin h → V 0) (w : ∀ i : Fin h, V i.succ)
    (e : Equiv.Perm (Fin h)) :
    packetGraph (fun i => V (packetIndexPerm e i)) (fun i => G (packetIndexPerm e i))
      (fun i => r (e i)) (fun i => w (e i)) ≃g packetGraph V G r w where
  toEquiv := Equiv.sigmaCongrLeft (packetIndexPerm e)
  map_rel_iff' := by
    let E := Equiv.sigmaCongrLeft (β := V) (packetIndexPerm e)
    intro x y
    constructor
    · intro hh
      change s(E x,E y) ∈ (packetGraph V G r w).edgeSet at hh
      rw [packetGraph_edgeSet] at hh
      obtain ⟨a,ha⟩ := hh
      cases a with
      | inl a =>
        rcases a with ⟨j,a,hae⟩
        obtain ⟨i,rfl⟩ := (packetIndexPerm e).surjective j
        induction a using Sym2.inductionOn with
        | _ a b =>
          have hab : s((⟨i,a⟩ : Σ i, V (packetIndexPerm e i)),⟨i,b⟩) = s(x,y) :=
            Sym2.map.injective E.injective ha
          simp only [Sym2.eq_iff] at hab
          rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact (packetInclusion _ _ _ _ i).map_rel hae
          · exact (packetInclusion _ _ _ _ i).map_rel hae.symm
      | inr j =>
        obtain ⟨i,rfl⟩ := e.surjective j
        have hab : s((⟨0,r (e i)⟩ : Σ i, V (packetIndexPerm e i)),⟨i.succ,w (e i)⟩) = s(x,y) :=
          Sym2.map.injective E.injective ha
        simp only [Sym2.eq_iff] at hab
        rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact packetGraph_bridge _ _ _ _ i
        · exact (packetGraph_bridge _ _ _ _ i).symm
    · intro hh
      change s(x,y) ∈ (packetGraph _ _ _ _).edgeSet at hh
      rw [packetGraph_edgeSet] at hh
      obtain ⟨a,ha⟩ := hh
      cases a with
      | inl a =>
        rcases a with ⟨i,a,hae⟩
        induction a using Sym2.inductionOn with
        | _ a b =>
          simp only [packetEndpoints, Sym2.map_mk, Sym2.eq_iff] at ha
          rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact (packetInclusion V G r w (packetIndexPerm e i)).map_rel hae
          · exact (packetInclusion V G r w (packetIndexPerm e i)).map_rel hae.symm
      | inr i =>
        simp only [packetEndpoints, Sym2.eq_iff] at ha
        rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact packetGraph_bridge V G r w (e i)
        · exact (packetGraph_bridge V G r w (e i)).symm

@[simp] theorem packetReindexIso_apply {h : ℕ} (V : Fin (h+1) → Type u)
    (G : ∀ i, SimpleGraph (V i)) (r : Fin h → V 0) (w : ∀ i : Fin h, V i.succ)
    (e : Equiv.Perm (Fin h)) (i : Fin (h+1)) (x : V (packetIndexPerm e i)) :
    packetReindexIso V G r w e ⟨i,x⟩ = ⟨packetIndexPerm e i,x⟩ := rfl

end ExactPath
