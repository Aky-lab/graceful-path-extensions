import ExactPath.TreeBranchPatternStar

/-! # A one-junction tree is explicitly a spider of paths -/
namespace ExactPath.TreeBranchPattern
universe u v

/-- A hub, and one positive path attached at its first vertex for each arm. -/
def starPathGraph {I : Type u} (n : I → ℕ) : SimpleGraph (Option (Σ i, Fin (n i))) where
  Adj
    | none, none => False
    | none, some y => y.2.val = 0
    | some x, none => x.2.val = 0
    | some x, some y => ∃ h : x.1 = y.1,
        (SimpleGraph.pathGraph (n x.1)).Adj x.2 (h.symm ▸ y.2)
  symm := by
    rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩) h
    · exact h
    · exact h
    · exact h
    · rcases h with ⟨hij,h⟩
      change i = j at hij
      subst j
      exact ⟨rfl,h.symm⟩
  loopless := by
    constructor
    rintro (_ | ⟨i,x⟩) h
    · exact h
    · rcases h with ⟨h,hx⟩
      have hx' : (SimpleGraph.pathGraph (n i)).Adj x x := hx
      exact hx'.ne rfl

variable {V : Type v} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
open ComponentQuotient

abbrev Arm (c : V) :=
  {d : Component G (junctionEdges G c) // d ≠ componentOf G (junctionEdges G c) c}

noncomputable def armPort (c : V) (hG : G.IsTree) (d : Arm G c) :
    Fiber G (junctionEdges G c) d.val :=
  Classical.choose (junction_component_unique_port G c hG d.val d.property)

 theorem armPort_adj (c : V) (hG : G.IsTree) (d : Arm G c) :
    G.Adj c (armPort G c hG d).val :=
  (Classical.choose_spec (junction_component_unique_port G c hG d.val d.property)).1

 theorem armPort_unique (c : V) (hG : G.IsTree) (d : Arm G c)
    (a : Fiber G (junctionEdges G c) d.val) (ha : G.Adj c a.val) :
    a = armPort G c hG d :=
  (Classical.choose_spec (junction_component_unique_port G c hG d.val d.property)).2 a ha

/-- Chosen coordinates on an actual arm, including its boundary port. -/
structure ArmCoordinates (c : V) (hG : G.IsTree) (d : Arm G c) where
  order : ℕ
  positive : 0 < order
  iso : SimpleGraph.pathGraph order ≃g componentGraph G (junctionEdges G c) d.val
  first : iso ⟨0,positive⟩ = armPort G c hG d

noncomputable def armCoordinates (c : V) (hG : G.IsTree)
    (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2) (d : Arm G c) : ArmCoordinates G c hG d :=
  Classical.choice (by
  obtain ⟨n,hn,E,hE⟩ := junction_component_rooted_path G c hG hdeg d.val d.property
    (armPort G c hG d) (armPort_adj G c hG d)
  exact ⟨⟨n,hn,E,hE⟩⟩)

noncomputable def armOrder (c : V) (hG : G.IsTree)
    (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2) (d : Arm G c) : ℕ :=
  (armCoordinates G c hG hdeg d).order

noncomputable def starVertex (c : V) (hG : G.IsTree)
    (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2) :
    Option (Σ d : Arm G c, Fin (armOrder G c hG hdeg d)) → V
  | none => c
  | some ⟨d,j⟩ => ((armCoordinates G c hG hdeg d).iso j).val

 theorem starVertex_component (c : V) (hG : G.IsTree)
    (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2)
    (d : Arm G c) (j : Fin (armOrder G c hG hdeg d)) :
    componentOf G (junctionEdges G c) (starVertex G c hG hdeg (some ⟨d,j⟩)) = d.val :=
  ((armCoordinates G c hG hdeg d).iso j).property

 theorem starVertex_ne_center (c : V) (hG : G.IsTree)
    (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2)
    (d : Arm G c) (j : Fin (armOrder G c hG hdeg d)) :
    starVertex G c hG hdeg (some ⟨d,j⟩) ≠ c := by
  intro h
  have hh := starVertex_component G c hG hdeg d j
  rw [h] at hh
  exact d.property hh.symm

 theorem starVertex_bijective (c : V) (hG : G.IsTree)
    (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2) :
    Function.Bijective (starVertex G c hG hdeg) := by
  classical
  constructor
  · rintro (_ | ⟨d,i⟩) (_ | ⟨e,j⟩) h
    · rfl
    · exact (starVertex_ne_center G c hG hdeg e j h.symm).elim
    · exact (starVertex_ne_center G c hG hdeg d i h).elim
    · have hd : d = e := Subtype.ext ((starVertex_component G c hG hdeg d i).symm.trans
        ((congrArg (componentOf G (junctionEdges G c)) h).trans
          (starVertex_component G c hG hdeg e j)))
      subst e
      have hij : i = j := (armCoordinates G c hG hdeg d).iso.injective (Subtype.ext h)
      subst j
      rfl
  · intro x
    by_cases hxc : x = c
    · exact ⟨none,hxc.symm⟩
    · let d : Arm G c := ⟨componentOf G (junctionEdges G c) x,
        fun h => hxc ((junction_component_eq_iff G c x).mp h)⟩
      let a : Fiber G (junctionEdges G c) d.val := ⟨x,rfl⟩
      refine ⟨some ⟨d,(armCoordinates G c hG hdeg d).iso.symm a⟩,?_⟩
      change ((armCoordinates G c hG hdeg d).iso
        ((armCoordinates G c hG hdeg d).iso.symm a)).val = x
      simp [a]

 theorem starVertex_hub_adj_iff (c : V) (hG : G.IsTree)
    (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2)
    (d : Arm G c) (j : Fin (armOrder G c hG hdeg d)) :
    G.Adj c (starVertex G c hG hdeg (some ⟨d,j⟩)) ↔ j.val = 0 := by
  constructor
  · intro h
    have hh := armPort_unique G c hG d ((armCoordinates G c hG hdeg d).iso j) h
    rw [← (armCoordinates G c hG hdeg d).first] at hh
    exact congrArg Fin.val ((armCoordinates G c hG hdeg d).iso.injective hh)
  · intro h
    have hj : j = ⟨0,(armCoordinates G c hG hdeg d).positive⟩ := Fin.ext h
    have hh : ((armCoordinates G c hG hdeg d).iso j).val = (armPort G c hG d).val :=
      congrArg Subtype.val ((congrArg (armCoordinates G c hG hdeg d).iso hj).trans
        (armCoordinates G c hG hdeg d).first)
    change G.Adj c ((armCoordinates G c hG hdeg d).iso j).val
    rw [hh]
    exact armPort_adj G c hG d

/-- A genuine graph isomorphism from the explicitly defined hub-and-paths
spider to the original tree. The hub maps to the specified original junction. -/
noncomputable def singleJunctionSpiderIso (c : V) (hG : G.IsTree)
    (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2) :
    starPathGraph (armOrder G c hG hdeg) ≃g G where
  toEquiv := Equiv.ofBijective _ (starVertex_bijective G c hG hdeg)
  map_rel_iff' := by
    rintro (_ | ⟨d,i⟩) (_ | ⟨e,j⟩)
    · change G.Adj c c ↔ False
      simp
    · exact starVertex_hub_adj_iff G c hG hdeg e j
    · change G.Adj (starVertex G c hG hdeg (some ⟨d,i⟩)) c ↔ i.val = 0
      rw [G.adj_comm]
      exact starVertex_hub_adj_iff G c hG hdeg d i
    · change G.Adj ((armCoordinates G c hG hdeg d).iso i).val
        ((armCoordinates G c hG hdeg e).iso j).val ↔
          ∃ h : d = e, (SimpleGraph.pathGraph (armOrder G c hG hdeg d)).Adj i (h.symm ▸ j)
      constructor
      · intro h
        have hsel : s(((armCoordinates G c hG hdeg d).iso i).val,
            ((armCoordinates G c hG hdeg e).iso j).val) ∉ junctionEdges G c := by
          rw [mem_junctionEdges]
          intro hh
          rcases hh.2 with hh | hh
          · exact starVertex_ne_center G c hG hdeg d i hh.symm
          · exact starVertex_ne_center G c hG hdeg e j hh.symm
        have hh := SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.deleteEdges_adj.mpr ⟨h,hsel⟩).reachable
        have hd : d = e := Subtype.ext ((starVertex_component G c hG hdeg d i).symm.trans
          (hh.trans (starVertex_component G c hG hdeg e j)))
        subst e
        exact ⟨rfl,(armCoordinates G c hG hdeg d).iso.map_adj_iff.mp h⟩
      · rintro ⟨rfl,h⟩
        exact (armCoordinates G c hG hdeg d).iso.map_adj_iff.mpr h

@[simp] theorem singleJunctionSpiderIso_hub (c : V) (hG : G.IsTree)
    (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2) :
    singleJunctionSpiderIso G c hG hdeg none = c := rfl

/-- Actual arms are in bijection with the original neighbors of the junction. -/
noncomputable def armNeighborEquiv (c : V) (hG : G.IsTree) : Arm G c ≃ G.neighborSet c :=
  Equiv.ofBijective (fun d => ⟨(armPort G c hG d).val,armPort_adj G c hG d⟩)
    ⟨by
      intro d e h
      apply Subtype.ext
      have hd : componentOf G (junctionEdges G c) (armPort G c hG d).val = d.val :=
        (armPort G c hG d).property
      have he : componentOf G (junctionEdges G c) (armPort G c hG e).val = e.val :=
        (armPort G c hG e).property
      exact hd.symm.trans ((congrArg (componentOf G (junctionEdges G c))
        (congrArg Subtype.val h)).trans he), by
      intro a
      let d : Arm G c := ⟨componentOf G (junctionEdges G c) a.val,
        fun h => a.property.ne ((junction_component_eq_iff G c a.val).mp h).symm⟩
      let x : Fiber G (junctionEdges G c) d.val := ⟨a.val,rfl⟩
      refine ⟨d,Subtype.ext ?_⟩
      have hh := armPort_unique G c hG d x a.property
      exact (congrArg Subtype.val hh).symm⟩

 theorem card_arms_eq_degree (c : V) (hG : G.IsTree) :
    Nat.card (Arm G c) = G.degree c := by
  rw [Nat.card_congr (armNeighborEquiv G c hG),Nat.card_eq_fintype_card,
    SimpleGraph.card_neighborSet_eq_degree]

/-- Complete one-junction spider classification: positive integer arm orders,
exactly degree-many arms, and an actual graph isomorphism preserving the hub. -/
theorem exists_single_junction_spider (c : V) (hG : G.IsTree)
    (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2) :
    ∃ (n : Arm G c → ℕ), (∀ i, 0 < n i) ∧
      Nat.card (Arm G c) = G.degree c ∧
      ∃ E : starPathGraph n ≃g G, E none = c := by
  refine ⟨armOrder G c hG hdeg,fun d => (armCoordinates G c hG hdeg d).positive,
    card_arms_eq_degree G c hG,singleJunctionSpiderIso G c hG hdeg,rfl⟩

end ExactPath.TreeBranchPattern
