import ExactPath.PacketContractionTopology
import ExactPath.TreeBranchPatternStarIso
import ExactPath.ConnectorGraph

namespace ExactPath.ThreeFourPacketModel
open PacketContraction TreeBranchPattern

abbrev Group := Option (Fin 2 ⊕ Fin 3)

def skeleton : Skeleton where
  Group := Group
  parent
    | none => none
    | some (.inl _) => some (none,false)
    | some (.inr _) => some (none,true)
  parent_ne := by
    rintro ( _ | (i|i)) f b h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      simp
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      simp

def leftLengths (k : Group → ℕ) (i : Fin 2) : ℕ := k (some (.inl i))
def rightLengths (k : Group → ℕ) (i : Fin 3) : ℕ := k (some (.inr i))
abbrev LeftVertex (k : Group → ℕ) := Option (Σ i : Fin 2,Fin (leftLengths k i))
abbrev RightVertex (k : Group → ℕ) := Option (Σ i : Fin 3,Fin (rightLengths k i))
abbrev TargetVertex (k : Group → ℕ) := (LeftVertex k ⊕ RightVertex k) ⊕ Fin (k none-2)

/-- The central group's first/last vertices are the two original junctions. -/
def forward (k : Group → ℕ) (hk : 2≤k none) : (Σ e : Group,Fin (k e)) → TargetVertex k
  | ⟨none,i⟩ => if hz : i.val=0 then .inl (.inl none)
      else if hl : i.val+1=k none then .inl (.inr none)
      else .inr ⟨i.val-1,by have := i.isLt; omega⟩
  | ⟨some (.inl e),i⟩ => .inl (.inl (some ⟨e,i⟩))
  | ⟨some (.inr e),i⟩ => .inl (.inr (some ⟨e,i⟩))

def backward (k : Group → ℕ) (hk : 2≤k none) : TargetVertex k → (Σ e : Group,Fin (k e))
  | .inl (.inl none) => ⟨none,⟨0,by omega⟩⟩
  | .inl (.inr none) => ⟨none,⟨k none-1,by omega⟩⟩
  | .inl (.inl (some ⟨e,i⟩)) => ⟨some (.inl e),i⟩
  | .inl (.inr (some ⟨e,i⟩)) => ⟨some (.inr e),i⟩
  | .inr i => ⟨none,⟨i.val+1,by have := i.isLt; omega⟩⟩

def vertexEquiv (k : Group → ℕ) (hk : 2≤k none) :
    (Σ e : Group,Fin (k e)) ≃ TargetVertex k where
  toFun := forward k hk
  invFun := backward k hk
  left_inv := by
    rintro ⟨(_ | (e|e)),i⟩
    · dsimp only [forward]
      split_ifs with hz hl
      · simp only [backward,Sigma.mk.injEq,heq_eq_eq,true_and,Fin.ext_iff]
        exact hz.symm
      · simp only [backward,Sigma.mk.injEq,heq_eq_eq,true_and,Fin.ext_iff]
        omega
      · simp only [backward,Sigma.mk.injEq,heq_eq_eq,true_and,Fin.ext_iff]
        omega
    · rfl
    · rfl
  right_inv := by
    intro x
    rcases x with ((x | x) | i)
    · rcases x with (_ | ⟨e,i⟩)
      · simp [backward,forward]
      · rfl
    · rcases x with (_ | ⟨e,i⟩)
      · simp only [backward,forward]
        split_ifs <;> try rfl
        all_goals omega
      · rfl
    · have hi := i.isLt
      have hl : ¬i.val+1+1=k none := by omega
      simp [backward,forward,hl]

 theorem star_some_iff {I : Type*} (n : I → ℕ) (i j : I)
    (x : Fin (n i)) (y : Fin (n j)) :
    (starPathGraph n).Adj (some ⟨i,x⟩) (some ⟨j,y⟩) ↔
      i=j ∧ (x.val+1=y.val ∨ y.val+1=x.val) := by
  constructor
  · rintro ⟨h,hh⟩
    change i = j at h
    subst j
    exact ⟨rfl,by simpa only [SimpleGraph.pathGraph_adj] using hh⟩
  · rintro ⟨rfl,hh⟩
    exact ⟨rfl,by simpa only [SimpleGraph.pathGraph_adj] using hh⟩

/-- Literal six-group quotient to the two-junction graph. The five outer arm
lengths are exactly their group counts and the connector has k₀−2 interiors. -/
def graphIso (k : Group → ℕ) (hk : 2≤k none) :
    skeleton.graph k ≃g
      connectorGraph (starPathGraph (leftLengths k)) (starPathGraph (rightLengths k))
        none none (k none-2) where
  toEquiv := vertexEquiv k hk
  map_rel_iff' := by
    intro a b
    change (connectorGraph (starPathGraph (leftLengths k)) (starPathGraph (rightLengths k))
      none none (k none-2)).Adj (forward k hk a) (forward k hk b) ↔ _
    rcases a with ⟨(_ | (e|e)),i⟩ <;> rcases b with ⟨(_ | (f|f)),j⟩
    all_goals
      simp only [forward]
      try split_ifs
      all_goals simp only [connectorGraph,star_some_iff]
      all_goals simp [starPathGraph,Skeleton.graph,
        skeleton,Skeleton.atEnd,leftLengths,rightLengths,SimpleGraph.pathGraph_adj,
        Fin.ext_iff] <;> omega

@[simp] theorem graphIso_left (k : Group → ℕ) (hk : 2≤k none)
    (e : Fin 2) (i : Fin (k (some (.inl e)))) :
    graphIso k hk ⟨some (.inl e),i⟩ = .inl (.inl (some ⟨e,i⟩)) := rfl

@[simp] theorem graphIso_right (k : Group → ℕ) (hk : 2≤k none)
    (e : Fin 3) (i : Fin (k (some (.inr e)))) :
    graphIso k hk ⟨some (.inr e),i⟩ = .inl (.inr (some ⟨e,i⟩)) := rfl

@[simp] theorem graphIso_first (k : Group → ℕ) (hk : 2≤k none) :
    graphIso k hk ⟨none,⟨0,by omega⟩⟩ = .inl (.inl none) := by
  rfl

@[simp] theorem graphIso_last (k : Group → ℕ) (hk : 2≤k none) :
    graphIso k hk ⟨none,⟨k none-1,by omega⟩⟩ = .inl (.inr none) := by
  change forward k hk ⟨none,⟨k none-1,by omega⟩⟩ = .inl (.inr none)
  simp [forward,show k none-1≠0 by omega,show k none-1+1=k none by omega]

end ExactPath.ThreeFourPacketModel
