import ExactPath.TreeBranchPatternLongArms

/-! # Actual spider arm lengths from leaf-to-junction separation -/
namespace ExactPath.TreeBranchPattern
attribute [local instance] Classical.propDecidable

 theorem LeafJunctionSeparated.pullback {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {L : ℕ} (hL : LeafJunctionSeparated H L) (e : G ≃g H) : LeafJunctionSeparated G L := by
  intro a b p ha hb
  have ha' : IsLeaf H (e a) := (isLeaf_iso_iff G e a).mp ha
  have hb' : 3≤H.degree (e b) := by simpa only [e.degree_eq] using hb
  simpa only [SimpleGraph.Walk.length_map] using hL (p.map e.toHom) ha' hb'

/-- Include one whole arm together with its hub, preserving every coordinate. -/
def starArmPathEmbedding {I : Type} (n : I → ℕ) (i : I) :
    Fin (n i+1) ↪ Option (Σ j,Fin (n j)) where
  toFun := Fin.cases none (fun x=>some ⟨i,x⟩)
  inj' := by
    intro x y h
    induction x using Fin.cases with
    | zero =>
      induction y using Fin.cases with
      | zero => rfl
      | succ y => simp at h
    | succ x =>
      induction y using Fin.cases with
      | zero => simp at h
      | succ y =>
        have hh : x=y := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h)).2
        exact congrArg Fin.succ hh

 theorem starArmPath_isMarkedPath {I : Type} (n : I → ℕ) (i : I) :
    IsMarkedPath (G:=starPathGraph n) (starArmPathEmbedding n i) 0 := by
  constructor
  · intro x y
    induction x using Fin.cases with
    | zero =>
      induction y using Fin.cases with
      | zero => simp [starArmPathEmbedding,starPathGraph,SimpleGraph.pathGraph_adj]
      | succ y => simp [starArmPathEmbedding,starPathGraph,SimpleGraph.pathGraph_adj]
    | succ x =>
      induction y using Fin.cases with
      | zero => simp [starArmPathEmbedding,starPathGraph,SimpleGraph.pathGraph_adj]
      | succ y => simp [starArmPathEmbedding,starPathGraph,SimpleGraph.pathGraph_adj]
  · intro x hx y hxy
    induction x using Fin.cases with
    | zero => exact (hx rfl).elim
    | succ x =>
      cases y with
      | none => exact ⟨0,rfl⟩
      | some y =>
        rcases y with ⟨j,z⟩
        obtain ⟨hij,_⟩ := hxy
        change i=j at hij
        subst j
        exact ⟨z.succ,rfl⟩

/-- The endpoint-to-hub walk lives in exactly `n i+1` actual arm vertices. -/
theorem star_arm_length_bound {I : Type} [Fintype I] (n : I → ℕ)
    (hn : ∀ i,0<n i) {L : ℕ} (hL : LeafJunctionSeparated (starPathGraph n) L)
    (hb : 3≤(starPathGraph n).degree none) (i : I) : L≤n i := by
  let f := starArmPathEmbedding n i
  let r : Fin (n i+1) := 0
  have hf : IsMarkedPath (G:=starPathGraph n) f r := starArmPath_isMarkedPath n i
  have hh := marked_path_initial_bound hL
    ((PathZero.reversal (n i+1)).toEquiv.toEmbedding.trans f) (Fin.revPerm r)
    (hf.reverse f r) (by simpa [r] using hn i)
    (by
      have he : ((PathZero.reversal (n i+1)).toEquiv.toEmbedding.trans f) (Fin.revPerm r)=none := by
        simp [PathZero.reversal,f,starArmPathEmbedding,r]
      simpa only [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,he] using hb)
  simpa [r] using hh

end ExactPath.TreeBranchPattern
