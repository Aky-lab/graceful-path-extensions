import ExactPath.TreeBranchPatternSortedSpider
import ExactPath.TreeBranchPatternMatchedConnector
import ExactPath.SpiderFiveEvenTriple

/-! # Actual all-even triple normalization with a zero-labeled hub -/
namespace ExactPath.TreeBranchPattern

 def starPathCastIso {I : Type} (n m : I → ℕ) (h : ∀ i,n i=m i) :
    starPathGraph n ≃g starPathGraph m := by
  have he := funext h
  subst m
  exact SimpleGraph.Iso.refl

@[simp] theorem starPathCastIso_hub {I : Type} (n m : I → ℕ) (h : ∀ i,n i=m i) :
    starPathCastIso n m h none=none := by
  have he := funext h
  subst m
  rfl

 def evenTripleReindexIso (u : Fin 3 → ℕ) (hu : ∀ i,0<u i) (e : Equiv.Perm (Fin 3)) :
    SpiderFive.EvenTripleCanonical.graph (u ∘ e) (fun i=>hu (e i)) ≃g
      SpiderFive.EvenTripleCanonical.graph u hu := by
  let C := canonicalPeripheralReindexIso (SpiderFive.EvenTripleCanonical.order u)
    (SpiderFive.EvenTripleCanonical.order_pos u hu) e
  let A := SpiderCanonical.castIso (SpiderFive.EvenTripleCanonical.order (u ∘ e))
    (SpiderFive.EvenTripleCanonical.order u ∘ packetIndexPerm e)
    (SpiderFive.EvenTripleCanonical.order_pos (u ∘ e) (fun i=>hu (e i)))
    (fun i=>SpiderFive.EvenTripleCanonical.order_pos u hu (packetIndexPerm e i))
    (by intro i; induction i using Fin.cases <;> rfl)
  exact A.trans C

@[simp] theorem evenTripleReindexIso_hub (u : Fin 3 → ℕ) (hu : ∀ i,0<u i)
    (e : Equiv.Perm (Fin 3)) :
    evenTripleReindexIso u hu e (SpiderFive.EvenTripleCanonical.hub (u ∘ e) (fun i=>hu (e i))) =
      SpiderFive.EvenTripleCanonical.hub u hu := by
  let A := SpiderCanonical.castIso (SpiderFive.EvenTripleCanonical.order (u ∘ e))
    (SpiderFive.EvenTripleCanonical.order u ∘ packetIndexPerm e)
    (SpiderFive.EvenTripleCanonical.order_pos (u ∘ e) (fun i=>hu (e i)))
    (fun i=>SpiderFive.EvenTripleCanonical.order_pos u hu (packetIndexPerm e i))
    (by intro i; induction i using Fin.cases <;> rfl)
  let C := canonicalPeripheralReindexIso (SpiderFive.EvenTripleCanonical.order u)
    (SpiderFive.EvenTripleCanonical.order_pos u hu) e
  change C (A (SpiderCanonical.hub _ _)) = SpiderCanonical.hub _ _
  rw [SpiderCanonical.castIso_hub,canonicalPeripheralReindexIso_hub]

 theorem even_triple_unsorted_graceful_zero (u : Fin 3 → ℕ) (hu : ∀ i,2≤u i) :
    ∃ t, ∃ F : GracefulLabeling
      (SpiderFive.EvenTripleCanonical.graph u (fun i=>by have := hu i; omega)) t,
      (F.label (SpiderFive.EvenTripleCanonical.hub u (fun i=>by have := hu i; omega))).val=0 := by
  have hp : ∀ i,0<u i := fun i=>by have := hu i; omega
  let e := Tuple.sort u
  obtain ⟨F,hF⟩ := SpiderFive.EvenTripleCanonical.graceful_zero (u ∘ e)
    (fun i=>hp (e i)) (Tuple.monotone_sort u) (hu (e 0))
  let E := evenTripleReindexIso u hp e
  refine ⟨_,F.pullback E.symm,?_⟩
  have he := evenTripleReindexIso_hub u hp e
  have hpre : E.symm (SpiderFive.EvenTripleCanonical.hub u hp) =
      SpiderFive.EvenTripleCanonical.hub (u ∘ e) (fun i=>hp (e i)) := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact he.symm
  change (F.label (E.symm (SpiderFive.EvenTripleCanonical.hub u hp))).val=0
  rw [hpre]
  exact hF

 def starEvenTripleMap (u : Fin 3 → ℕ) :
    Option (Σ i:Fin 3,Fin (2*u i)) → SpiderFive.EvenTripleCanonical.Vertex u
  | none => ⟨0,⟨0,by simp [SpiderFive.EvenTripleCanonical.order]⟩⟩
  | some ⟨i,x⟩ => ⟨i.succ,x⟩

 def starEvenTripleEquiv (u : Fin 3 → ℕ) :
    Option (Σ i:Fin 3,Fin (2*u i)) ≃ SpiderFive.EvenTripleCanonical.Vertex u where
  toFun := starEvenTripleMap u
  invFun x := Fin.cases (fun _=>none) (fun i x=>some ⟨i,x⟩) x.1 x.2
  left_inv := by rintro (_ | ⟨i,x⟩) <;> rfl
  right_inv := by
    rintro ⟨i,x⟩
    induction i using Fin.cases with
    | zero =>
      have hx : x=⟨0,by simp [SpiderFive.EvenTripleCanonical.order]⟩ := by
        apply Fin.ext
        change x.val=0
        have hh : x.val<1 := x.isLt
        omega
      subst x
      rfl
    | succ i => rfl

 def starEvenTripleIso (u : Fin 3 → ℕ) (hu : ∀ i,0<u i) :
    starPathGraph (fun i=>2*u i) ≃g SpiderFive.EvenTripleCanonical.graph u hu where
  toEquiv := starEvenTripleEquiv u
  map_rel_iff' := by
    rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩)
    · simp [starEvenTripleEquiv,starEvenTripleMap,starPathGraph]
    · change (SpiderFive.EvenTripleCanonical.graph u hu).Adj ⟨0,⟨0,by simp [SpiderFive.EvenTripleCanonical.order]⟩⟩ ⟨j.succ,y⟩ ↔ y.val=0
      simp [SpiderFive.EvenTripleCanonical.graph,SpiderCanonical.graph,SpiderCanonical.roots,
        SpiderCanonical.ports,pathFirst,Fin.ext_iff]
      exact ⟨fun h=>congrArg Fin.val h, fun h=>Fin.ext h⟩
    · rw [SimpleGraph.adj_comm]
      change (SpiderFive.EvenTripleCanonical.graph u hu).Adj ⟨0,⟨0,by simp [SpiderFive.EvenTripleCanonical.order]⟩⟩ ⟨i.succ,x⟩ ↔ x.val=0
      simp [SpiderFive.EvenTripleCanonical.graph,SpiderCanonical.graph,SpiderCanonical.roots,
        SpiderCanonical.ports,pathFirst,Fin.ext_iff]
      exact ⟨fun h=>congrArg Fin.val h, fun h=>Fin.ext h⟩
    · change (SpiderFive.EvenTripleCanonical.graph u hu).Adj ⟨i.succ,x⟩ ⟨j.succ,y⟩ ↔
        ∃ h:i=j,(SimpleGraph.pathGraph (2*u i)).Adj x (h.symm ▸ y)
      by_cases hij : i=j
      · subst j
        simp [SpiderFive.EvenTripleCanonical.graph,SpiderCanonical.graph,SpiderCanonical.pieces,
          SpiderFive.EvenTripleCanonical.order]
      · have hh := packetGraph_adj_peripheral
          (SpiderCanonical.Vertex (SpiderFive.EvenTripleCanonical.order u))
          (SpiderCanonical.pieces (SpiderFive.EvenTripleCanonical.order u))
          (SpiderCanonical.roots (SpiderFive.EvenTripleCanonical.order u)
            (SpiderFive.EvenTripleCanonical.order_pos u hu))
          (SpiderCanonical.ports (SpiderFive.EvenTripleCanonical.order u)
            (SpiderFive.EvenTripleCanonical.order_pos u hu)) i j hij x y
        simpa [SpiderFive.EvenTripleCanonical.graph,SpiderCanonical.graph,hij] using hh

@[simp] theorem starEvenTripleIso_hub (u : Fin 3 → ℕ) (hu : ∀ i,0<u i) :
    starEvenTripleIso u hu none = SpiderFive.EvenTripleCanonical.hub u hu := rfl

 theorem even_three_spider_graceful_zero (n : Fin 3 → ℕ)
    (hmin : ∀ i,4≤n i) (heven : ∀ i,n i%2=0) :
    ∃ t, ∃ F : GracefulLabeling (starPathGraph n) t, (F.label none).val=0 := by
  let u := fun i=>n i/2
  have hu : ∀ i,2≤u i := fun i=>by have := hmin i; dsimp [u]; omega
  have hp : ∀ i,0<u i := fun i=>by have := hu i; omega
  have he : ∀ i,n i=2*u i := fun i=>by have := heven i; dsimp [u]; omega
  let E := (starPathCastIso n (fun i=>2*u i) he).trans (starEvenTripleIso u hp)
  obtain ⟨t,F,hF⟩ := even_triple_unsorted_graceful_zero u hu
  refine ⟨t,F.pullback E,?_⟩
  change (F.label (E none)).val=0
  simpa [E] using hF

/-- The explicitly all-even degree-four outer component can be joined to an
actual matching-compatible marked path at every central connector length. -/
theorem matched_three_four_graceful (m k : ℕ) (r : Fin m) (n : Fin 3 → ℕ)
    (hl : 3≤r.val) (hr : 3≤m-1-r.val) (hmin : ∀ i,4≤n i)
    (heven : ∀ i,n i%2=0)
    (P : ValleyPerfectPairing (connectorGraph (SimpleGraph.pathGraph m) (starPathGraph n) r none k)) :
    ∃ t, Nonempty (GracefulLabeling
      (connectorGraph (SimpleGraph.pathGraph m) (starPathGraph n) r none k) t) := by
  obtain ⟨t,F,hcF,hF⟩ := matched_path_zero P
    (connectorLeftPathEmbedding m (Option (Σ i,Fin (n i))) k) r
    (isMarkedPath_connector_left (starPathGraph n) r none k) hl hr
  obtain ⟨u,H,hH⟩ := even_three_spider_graceful_zero n hmin heven
  obtain ⟨A⟩ := SmallLeafZeroConnector.graceful_connector H F none r hH hF hcF k
  exact ⟨_,⟨A.pullback (connectorSwapIso (SimpleGraph.pathGraph m) (starPathGraph n) r none k)⟩⟩

end ExactPath.TreeBranchPattern
