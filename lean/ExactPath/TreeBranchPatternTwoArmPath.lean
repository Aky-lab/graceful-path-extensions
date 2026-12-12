import ExactPath.TreeBranchPatternEvenTriple

/-! # A two-arm star is a path with an explicit marked hub coordinate -/
noncomputable section
namespace ExactPath.TreeBranchPattern

abbrev twoArmPathOrder (n : Fin 2 → ℕ) := n 0+n 1+1

def twoArmPathVertex (n : Fin 2 → ℕ) : Option (Σ i,Fin (n i)) → Fin (twoArmPathOrder n)
  | none => ⟨n 0,by dsimp [twoArmPathOrder]; omega⟩
  | some ⟨i,j⟩ => if hi : i=0 then
      ⟨n 0-1-j.val,by subst i; dsimp [twoArmPathOrder]; have := j.isLt; omega⟩
    else ⟨n 0+1+j.val,by
      have hi' : i=1 := by omega
      subst i
      dsimp [twoArmPathOrder]
      have := j.isLt
      omega⟩

 theorem twoArmPathVertex_injective (n : Fin 2 → ℕ) : Function.Injective (twoArmPathVertex n) := by
  rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩) h
  · rfl
  · have hh := congrArg Fin.val h
    fin_cases j <;> simp [twoArmPathVertex] at hh
    all_goals have := y.isLt; dsimp at *; omega
  · have hh := congrArg Fin.val h
    fin_cases i <;> simp [twoArmPathVertex] at hh
    all_goals have := x.isLt; dsimp at *; omega
  · have hh := congrArg Fin.val h
    fin_cases i <;> fin_cases j <;> simp [twoArmPathVertex] at hh
    all_goals have hx := x.isLt; have hy := y.isLt; dsimp at *
    · have he : x=y := Fin.ext (by omega)
      subst y
      rfl
    · omega
    · omega
    · have he : x=y := Fin.ext (by omega)
      subst y
      rfl

 theorem twoArmPathVertex_surjective (n : Fin 2 → ℕ) : Function.Surjective (twoArmPathVertex n) := by
  intro x
  by_cases hl : x.val<n 0
  · refine ⟨some ⟨0,⟨n 0-1-x.val,by omega⟩⟩,?_⟩
    apply Fin.ext
    simp [twoArmPathVertex]
    omega
  · by_cases he : x.val=n 0
    · exact ⟨none,Fin.ext he.symm⟩
    · have hx := x.isLt
      refine ⟨some ⟨1,⟨x.val-(n 0+1),by dsimp [twoArmPathOrder] at hx; omega⟩⟩,?_⟩
      apply Fin.ext
      simp [twoArmPathVertex]
      omega

/-- Arm zero runs backwards to the hub and arm one runs forwards from it. -/
def twoArmPathIso (n : Fin 2 → ℕ) : starPathGraph n ≃g SimpleGraph.pathGraph (twoArmPathOrder n) where
  toEquiv := Equiv.ofBijective (twoArmPathVertex n)
    ⟨twoArmPathVertex_injective n,twoArmPathVertex_surjective n⟩
  map_rel_iff' := by
    rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩)
    · simp [twoArmPathVertex,SimpleGraph.pathGraph_adj,starPathGraph]
    · change (SimpleGraph.pathGraph _).Adj (twoArmPathVertex n none)
        (twoArmPathVertex n (some ⟨j,y⟩)) ↔ y.val=0
      fin_cases j <;> simp [twoArmPathVertex,SimpleGraph.pathGraph_adj]
      all_goals have := y.isLt; dsimp at *; omega
    · rw [SimpleGraph.adj_comm]
      change (SimpleGraph.pathGraph _).Adj (twoArmPathVertex n none)
        (twoArmPathVertex n (some ⟨i,x⟩)) ↔ x.val=0
      fin_cases i <;> simp [twoArmPathVertex,SimpleGraph.pathGraph_adj]
      all_goals have := x.isLt; dsimp at *; omega
    · change (SimpleGraph.pathGraph _).Adj (twoArmPathVertex n (some ⟨i,x⟩))
        (twoArmPathVertex n (some ⟨j,y⟩)) ↔ (starPathGraph n).Adj (some ⟨i,x⟩) (some ⟨j,y⟩)
      fin_cases i <;> fin_cases j <;> simp [twoArmPathVertex,SimpleGraph.pathGraph_adj,starPathGraph]
      all_goals have hx := x.isLt; have hy := y.isLt; dsimp at *; omega

@[simp] theorem twoArmPathIso_hub (n : Fin 2 → ℕ) :
    twoArmPathIso n none=⟨n 0,by dsimp [twoArmPathOrder]; omega⟩ := rfl

/-- No parity is assumed on the left two arms. Their compatibility follows
from the actual perfect matching of the full connector. -/
theorem matched_double_star_graceful (l : Fin 2 → ℕ) (n : Fin 3 → ℕ) (k : ℕ)
    (hl : ∀ i,3≤l i) (hn : ∀ i,4≤n i) (heven : ∀ i,n i%2=0)
    (P : ValleyPerfectPairing (connectorGraph (starPathGraph l) (starPathGraph n) none none k)) :
    ∃ t, Nonempty (GracefulLabeling (connectorGraph (starPathGraph l) (starPathGraph n) none none k) t) := by
  let r : Fin (twoArmPathOrder l) := ⟨l 0,by dsimp [twoArmPathOrder]; omega⟩
  let E := connectorPullbackIso (twoArmPathIso l).symm (SimpleGraph.Iso.refl (G:=starPathGraph n))
    none none k
  obtain ⟨t,⟨F⟩⟩ := matched_three_four_graceful (twoArmPathOrder l) k r n (hl 0)
    (by dsimp [twoArmPathOrder,r]; have := hl 1; omega) hn heven
    (pairingPullback P E)
  exact ⟨t,⟨F.pullback E.symm⟩⟩

end ExactPath.TreeBranchPattern
