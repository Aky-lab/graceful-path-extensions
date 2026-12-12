import ExactPath.TreeBranchPatternStarIso
import ExactPath.SpiderCanonicalLongAdj

/-! # Exact conversion between arm lengths and canonical spider packets -/
namespace ExactPath.TreeBranchPattern

/-- The distinguished packet includes the hub. All other packets exclude it. -/
def canonicalArmOrders {k : ℕ} (n : Fin (k+1) → ℕ) : Fin (k+1) → ℕ :=
  Fin.cases (n 0+1) (fun i => n i.succ)

 theorem canonicalArmOrders_pos {k : ℕ} (n : Fin (k+1) → ℕ) (hn : ∀ i, 0 < n i) :
    ∀ i, 0 < canonicalArmOrders n i := by
  intro i
  induction i using Fin.cases with
  | zero => dsimp [canonicalArmOrders]; omega
  | succ i => exact hn i.succ

 def starToCanonical {k : ℕ} (n : Fin (k+1) → ℕ) :
    Option (Σ i, Fin (n i)) → Σ i, Fin (canonicalArmOrders n i)
  | none => ⟨0,⟨0,by dsimp [canonicalArmOrders]; omega⟩⟩
  | some ⟨i,j⟩ => Fin.cases (fun j => ⟨0,j.succ⟩) (fun i j => ⟨i.succ,j⟩) i j

 def canonicalToStar {k : ℕ} (n : Fin (k+1) → ℕ) :
    (Σ i, Fin (canonicalArmOrders n i)) → Option (Σ i, Fin (n i))
  | ⟨i,j⟩ => Fin.cases
      (fun j => if h : j.val = 0 then none else some ⟨0,⟨j.val-1,by have := j.isLt; dsimp [canonicalArmOrders] at this; omega⟩⟩)
      (fun i j => some ⟨i.succ,j⟩) i j

 def starCanonicalEquiv {k : ℕ} (n : Fin (k+1) → ℕ) :
    Option (Σ i, Fin (n i)) ≃ Σ i, Fin (canonicalArmOrders n i) where
  toFun := starToCanonical n
  invFun := canonicalToStar n
  left_inv := by
    rintro (_ | ⟨i,j⟩)
    · rfl
    · induction i using Fin.cases with
      | zero => simp [starToCanonical,canonicalToStar]
      | succ i => rfl
  right_inv := by
    rintro ⟨i,j⟩
    induction i using Fin.cases with
    | zero =>
      dsimp [canonicalToStar]
      split
      · rename_i hj
        change (⟨0,⟨0,_⟩⟩ : Σ i, Fin (canonicalArmOrders n i)) = ⟨0,j⟩
        apply congrArg (fun z : Fin (canonicalArmOrders n 0) => (⟨0,z⟩ : Σ i, Fin (canonicalArmOrders n i)))
        exact Fin.ext hj.symm
      · rename_i hj
        change (⟨0,(⟨j.val-1,_⟩ : Fin (n 0)).succ⟩ : Σ i, Fin (canonicalArmOrders n i)) = ⟨0,j⟩
        apply congrArg (fun z : Fin (canonicalArmOrders n 0) => (⟨0,z⟩ : Σ i, Fin (canonicalArmOrders n i)))
        apply Fin.ext
        dsimp
        omega
    | succ i => rfl

/-- This conversion changes no arm length: the distinguished order is `n 0+1`,
while every other order is its exact arm length. It imposes no parity condition. -/
def starCanonicalIso {k : ℕ} (n : Fin (k+1) → ℕ) (hn : ∀ i, 0 < n i) :
    starPathGraph n ≃g SpiderCanonical.graph (canonicalArmOrders n) (canonicalArmOrders_pos n hn) where
  toEquiv := starCanonicalEquiv n
  map_rel_iff' := by
    intro a b
    change (SpiderCanonical.graph (canonicalArmOrders n) (canonicalArmOrders_pos n hn)).Adj
      (starToCanonical n a) (starToCanonical n b) ↔ (starPathGraph n).Adj a b
    rcases a with _ | ⟨i,x⟩ <;> rcases b with _ | ⟨j,y⟩
    · simp [starToCanonical,SpiderCanonical.graph,SpiderCanonical.pieces,
        starPathGraph]
    · induction j using Fin.cases with
      | zero =>
        simp [starToCanonical,SpiderCanonical.graph,SpiderCanonical.pieces,
          starPathGraph,SimpleGraph.pathGraph_adj,Fin.ext_iff]
      | succ j =>
        simp [starToCanonical,SpiderCanonical.graph,SpiderCanonical.roots,
          SpiderCanonical.ports,pathFirst,starPathGraph,Fin.ext_iff]
        exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    · rw [SimpleGraph.adj_comm]
      induction i using Fin.cases with
      | zero =>
        simp [starToCanonical,SpiderCanonical.graph,SpiderCanonical.pieces,
          starPathGraph,SimpleGraph.pathGraph_adj,Fin.ext_iff]
      | succ i =>
        simp [starToCanonical,SpiderCanonical.graph,SpiderCanonical.roots,
          SpiderCanonical.ports,pathFirst,starPathGraph,Fin.ext_iff]
        exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          simp [starToCanonical,SpiderCanonical.graph,SpiderCanonical.pieces,
            starPathGraph,SimpleGraph.pathGraph_adj,Fin.ext_iff]
        | succ j =>
          simp [starToCanonical,SpiderCanonical.graph,SpiderCanonical.roots,
            SpiderCanonical.ports,pathFirst,starPathGraph,Fin.ext_iff]
          intro h
          have hh := congrArg Fin.val h
          simp only [Fin.val_succ] at hh
          omega
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          rw [SimpleGraph.adj_comm]
          simp [starToCanonical,SpiderCanonical.graph,SpiderCanonical.roots,
            SpiderCanonical.ports,pathFirst,starPathGraph,Fin.ext_iff]
          intro h
          have hh := congrArg Fin.val h
          simp only [Fin.val_succ] at hh
          omega
        | succ j =>
          by_cases hij : i = j
          · subst j
            simp [starToCanonical,SpiderCanonical.graph,SpiderCanonical.pieces,
              starPathGraph]
            rfl
          · have hh := packetGraph_adj_peripheral (SpiderCanonical.Vertex (canonicalArmOrders n))
              (SpiderCanonical.pieces (canonicalArmOrders n))
              (SpiderCanonical.roots (canonicalArmOrders n) (canonicalArmOrders_pos n hn))
              (SpiderCanonical.ports (canonicalArmOrders n) (canonicalArmOrders_pos n hn)) i j hij x y
            simpa [starToCanonical,SpiderCanonical.graph,starPathGraph,hij] using hh


@[simp] theorem starCanonicalIso_hub {k : ℕ} (n : Fin (k+1) → ℕ)
    (hn : ∀ i, 0 < n i) :
    starCanonicalIso n hn none = SpiderCanonical.hub (canonicalArmOrders n)
      (canonicalArmOrders_pos n hn) := rfl

/-- Reindexing arms transports vertices and edges without changing lengths. -/
def starPathReindexIso {I J : Type*} (n : I → ℕ) (e : J ≃ I) :
    starPathGraph (n ∘ e) ≃g starPathGraph n where
  toEquiv := Equiv.optionCongr (Equiv.sigmaCongrLeft (β := fun i => Fin (n i)) e)
  map_rel_iff' := by
    rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩)
    · rfl
    · rfl
    · rfl
    · change (∃ h : e i = e j, (SimpleGraph.pathGraph (n (e i))).Adj x (h.symm ▸ y)) ↔
        ∃ h : i = j, (SimpleGraph.pathGraph (n (e i))).Adj x (h.symm ▸ y)
      constructor
      · rintro ⟨h,hxy⟩
        have hij := e.injective h
        subst j
        exact ⟨rfl,hxy⟩
      · rintro ⟨rfl,hxy⟩
        exact ⟨rfl,hxy⟩

/-- Every tree with a single possible junction has an actual canonical spider
presentation, with exact positive arm lengths and no parity premise. -/
theorem exists_canonical_single_junction_iso {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) (hG : G.IsTree)
    (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2) (k : ℕ) (hk : G.degree c = k+1) :
    ∃ (n : Fin (k+1) → ℕ) (hn : ∀ i, 0 < n i),
      Nonempty (SpiderCanonical.graph (canonicalArmOrders n)
        (canonicalArmOrders_pos n hn) ≃g G) := by
  classical
  have hcard : Fintype.card (Arm G c) = k+1 := by
    rw [← Nat.card_eq_fintype_card,card_arms_eq_degree G c hG,hk]
  let e : Fin (k+1) ≃ Arm G c := (Fintype.equivFinOfCardEq hcard).symm
  let n : Fin (k+1) → ℕ := armOrder G c hG hdeg ∘ e
  have hn : ∀ i, 0 < n i := fun i => (armCoordinates G c hG hdeg (e i)).positive
  exact ⟨n,hn,⟨(starCanonicalIso n hn).symm.trans
    ((starPathReindexIso (armOrder G c hG hdeg) e).trans
      (singleJunctionSpiderIso G c hG hdeg))⟩⟩

/-- The canonical spider isomorphism can preserve the original junction as its hub. -/
theorem exists_canonical_single_junction_hub_iso {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) (hG : G.IsTree)
    (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2) (k : ℕ) (hk : G.degree c = k+1) :
    ∃ (n : Fin (k+1) → ℕ) (hn : ∀ i, 0 < n i)
      (E : SpiderCanonical.graph (canonicalArmOrders n) (canonicalArmOrders_pos n hn) ≃g G),
      E (SpiderCanonical.hub (canonicalArmOrders n) (canonicalArmOrders_pos n hn)) = c := by
  classical
  have hcard : Fintype.card (Arm G c) = k+1 := by
    rw [← Nat.card_eq_fintype_card,card_arms_eq_degree G c hG,hk]
  let e : Fin (k+1) ≃ Arm G c := (Fintype.equivFinOfCardEq hcard).symm
  let n : Fin (k+1) → ℕ := armOrder G c hG hdeg ∘ e
  have hn : ∀ i, 0 < n i := fun i => (armCoordinates G c hG hdeg (e i)).positive
  let E := (starCanonicalIso n hn).symm.trans
    ((starPathReindexIso (armOrder G c hG hdeg) e).trans
      (singleJunctionSpiderIso G c hG hdeg))
  refine ⟨n,hn,E,?_⟩
  have hh : (starCanonicalIso n hn).symm (SpiderCanonical.hub (canonicalArmOrders n)
      (canonicalArmOrders_pos n hn)) = none := by
    rw [← starCanonicalIso_hub n hn]
    exact (starCanonicalIso n hn).symm_apply_apply none
  simp only [E, RelIso.trans_apply, hh]
  rfl

end ExactPath.TreeBranchPattern
