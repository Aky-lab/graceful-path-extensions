import ExactPath.TreeBranchPatternPath

/-! # Actual arm components at a single junction -/
namespace ExactPath.TreeBranchPattern
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
open ComponentQuotient

/-- Original edges incident with the chosen junction. -/
def junctionEdges (c : V) : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ c ∈ e}

@[simp] theorem mem_junctionEdges (c x y : V) :
    s(x,y) ∈ junctionEdges G c ↔ G.Adj x y ∧ (c = x ∨ c = y) := by
  simp [junctionEdges,Sym2.mem_iff]

 theorem junctionEdges_subset (c : V) : junctionEdges G c ⊆ G.edgeSet := fun _ h => h.1

 theorem junction_component_eq_iff (c v : V) :
    componentOf G (junctionEdges G c) v = componentOf G (junctionEdges G c) c ↔ v = c := by
  constructor
  · intro h
    by_contra hvc
    obtain ⟨w,hw⟩ := (SimpleGraph.ConnectedComponent.exact h).nonempty_neighborSet_right hvc
    change (G.deleteEdges (junctionEdges G c)).Adj c w at hw
    rw [SimpleGraph.deleteEdges_adj] at hw
    exact hw.2 ((mem_junctionEdges G c c w).mpr ⟨hw.1,Or.inl rfl⟩)
  · rintro rfl; rfl

 theorem quotient_junction_adj (c : V) (hG : G.IsTree)
    {x y : Component G (junctionEdges G c)}
    (hxy : (quotient G (junctionEdges G c)).Adj x y) :
    x = componentOf G (junctionEdges G c) c ∨ y = componentOf G (junctionEdges G c) c := by
  have he : s(x,y) ∈ (quotient G (junctionEdges G c)).edgeSet := hxy
  rw [quotient_edgeSet G (junctionEdges G c) hG.isAcyclic (junctionEdges_subset G c)] at he
  obtain ⟨e,he,hef⟩ := he
  induction e using Sym2.inductionOn with
  | _ a b =>
    rcases (mem_junctionEdges G c a b).mp he with ⟨_,hca | hcb⟩
    · subst a
      simp only [Sym2.map_mk,Sym2.eq_iff] at hef
      rcases hef with ⟨hx,_⟩ | ⟨hy,_⟩
      · exact Or.inl hx.symm
      · exact Or.inr hy.symm
    · subst b
      simp only [Sym2.map_mk,Sym2.eq_iff] at hef
      rcases hef with ⟨_,hy⟩ | ⟨_,hx⟩
      · exact Or.inr hy.symm
      · exact Or.inl hx.symm

 theorem junction_noncentral_component_leaf (c : V) (hG : G.IsTree)
    (d : Component G (junctionEdges G c))
    (hd : d ≠ componentOf G (junctionEdges G c) c) :
    IsLeaf (quotient G (junctionEdges G c)) d := by
  obtain ⟨x,hx⟩ :=
    ((quotient_connected G (junctionEdges G c) hG (junctionEdges_subset G c)) d
      (componentOf G (junctionEdges G c) c)).nonempty_neighborSet_left hd
  have hx' := (quotient_junction_adj G c hG hx).resolve_left hd
  refine ⟨componentOf G (junctionEdges G c) c,hx' ▸ hx,?_⟩
  intro y hy
  exact (quotient_junction_adj G c hG hy).resolve_left hd

/-- Every noncentral component has exactly one original attachment neighbor of
the junction. The uniqueness retains the original unordered edge. -/
theorem junction_component_unique_port (c : V) (hG : G.IsTree)
    (d : Component G (junctionEdges G c))
    (hd : d ≠ componentOf G (junctionEdges G c) c) :
    ∃! a : Fiber G (junctionEdges G c) d, G.Adj c a.val := by
  have hl := junction_noncentral_component_leaf G c hG d hd
  obtain ⟨_,hadj,_⟩ := hl
  have hcAdj : (quotient G (junctionEdges G c)).Adj d
      (componentOf G (junctionEdges G c) c) := by
    have hh := quotient_junction_adj G c hG hadj
    exact hh.resolve_left hd ▸ hadj
  have he : s(d,componentOf G (junctionEdges G c) c) ∈
      (quotient G (junctionEdges G c)).edgeSet := hcAdj
  rw [quotient_edgeSet G (junctionEdges G c) hG.isAcyclic (junctionEdges_subset G c)] at he
  obtain ⟨e,he,hef⟩ := he
  have hport : ∃ a : Fiber G (junctionEdges G c) d, G.Adj c a.val := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab := (mem_junctionEdges G c a b).mp he
      simp only [Sym2.map_mk,Sym2.eq_iff] at hef
      rcases hef with ⟨ha,hb⟩ | ⟨hb,ha⟩
      · have hbc : b = c := (junction_component_eq_iff G c b).mp hb
        exact ⟨⟨a,ha⟩,hbc ▸ hab.1.symm⟩
      · have hbc : a = c := (junction_component_eq_iff G c a).mp hb
        exact ⟨⟨b,ha⟩,hbc ▸ hab.1⟩
  obtain ⟨a,ha⟩ := hport
  refine ⟨a,ha,?_⟩
  intro b hb
  have hea : s(c,a.val) ∈ junctionEdges G c := (mem_junctionEdges G c c a.val).mpr ⟨ha,Or.inl rfl⟩
  have heb : s(c,b.val) ∈ junctionEdges G c := (mem_junctionEdges G c c b.val).mpr ⟨hb,Or.inl rfl⟩
  have hm : (s(c,a.val)).map (componentOf G (junctionEdges G c)) =
      (s(c,b.val)).map (componentOf G (junctionEdges G c)) := by
    have hca : componentOf G (junctionEdges G c) a.val = d := a.property
    have hcb : componentOf G (junctionEdges G c) b.val = d := b.property
    simp only [Sym2.map_mk,hca,hcb]
  have hh := selected_edge_map_injective G (junctionEdges G c) hG.isAcyclic
    (junctionEdges_subset G c) hea heb hm
  apply Subtype.ext
  rcases Sym2.eq_iff.mp hh with ⟨_,h⟩ | ⟨h,_⟩
  · exact h.symm
  · exact (hb.ne h).elim

/-- Restricting an induced graph never increases a vertex degree. -/
theorem induced_degree_le (S : Set V) [Fintype S] (v : S) : (G.induce S).degree v ≤ G.degree v.val := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree,← SimpleGraph.card_neighborSet_eq_degree]
  apply Fintype.card_le_of_injective (fun w => (⟨w.val.val,w.property⟩ : G.neighborSet v.val))
  intro x y h
  apply Subtype.ext
  have hh : x.val.val = y.val.val := congrArg (fun z : G.neighborSet v.val => z.val) h
  exact Subtype.ext hh

/-- One neighbor outside the induced set contributes one additional degree. -/
theorem induced_degree_add_one_le (S : Set V) [Fintype S] (v : S) (c : V) (hc : c ∉ S)
    (hvc : G.Adj v.val c) : (G.induce S).degree v + 1 ≤ G.degree v.val := by
  classical
  let f : (G.induce S).neighborSet v ⊕ Fin 1 → G.neighborSet v.val :=
    Sum.elim (fun w => ⟨w.val.val,w.property⟩) (fun _ => ⟨c,hvc⟩)
  have hf : Function.Injective f := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hh : x.val.val = y.val.val := congrArg (fun z : G.neighborSet v.val => z.val) h
        exact congrArg Sum.inl (Subtype.ext (Subtype.ext hh))
      | inr y =>
        have hh : x.val.val = c := congrArg Subtype.val h
        exact (hc (hh ▸ x.val.property)).elim
    | inr x =>
      cases y with
      | inl y =>
        have hh : c = y.val.val := congrArg Subtype.val h
        exact (hc (hh.symm ▸ y.val.property)).elim
      | inr y => exact congrArg Sum.inr (Subsingleton.elim _ _)
  have hh := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_sum,Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree] using hh

/-- Every actual arm at a sole junction is a path rooted at its unique original
attachment vertex. No arm decomposition is supplied as input. -/
theorem junction_component_rooted_path (c : V) (hG : G.IsTree)
    (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2)
    (d : Component G (junctionEdges G c))
    (hd : d ≠ componentOf G (junctionEdges G c) c)
    (a : Fiber G (junctionEdges G c) d) (ha : G.Adj c a.val) :
    ∃ (n : ℕ) (hn : 0 < n)
      (E : SimpleGraph.pathGraph n ≃g componentGraph G (junctionEdges G c) d),
      E ⟨0,hn⟩ = a := by
  classical
  have hnot (v : Fiber G (junctionEdges G c) d) : v.val ≠ c := by
    intro h
    exact hd (v.property.symm.trans (congrArg (componentOf G (junctionEdges G c)) h))
  have hc : c ∉ d.supp := by intro hh; exact hd hh.symm
  have hD (v : Fiber G (junctionEdges G c) d) :
      (componentGraph G (junctionEdges G c) d).degree v ≤ 2 :=
    by simpa only [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, componentGraph] using (induced_degree_le G d.supp v).trans (hdeg v.val (hnot v))
  have hA : (componentGraph G (junctionEdges G c) d).degree a ≤ 1 := by
    have hh : (componentGraph G (junctionEdges G c) d).degree a + 1 ≤ G.degree a.val := by
      simpa only [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, componentGraph] using induced_degree_add_one_le G d.supp a c hc ha.symm
    have he := hdeg a.val (hnot a)
    omega
  exact exists_rooted_pathGraph_iso_of_degree_le_two _
    (componentGraph_isTree G (junctionEdges G c) hG.isAcyclic d) hD a hA

end ExactPath.TreeBranchPattern
