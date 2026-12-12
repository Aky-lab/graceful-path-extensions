import ExactPath.TreeBranchPatternSpine

/-! # Exact endpoint degrees after cutting a connector spine -/
namespace ExactPath.TreeBranchPattern
attribute [local instance] Classical.propDecidable
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
open ComponentQuotient

 theorem induced_degree_add_one_eq (S : Set V) [Fintype S] (v : S) (c : V) (hc : c ∉ S)
    (hvc : G.Adj v.val c) (hout : ∀ w, G.Adj v.val w → w ∉ S → w = c) :
    (G.induce S).degree v + 1 = G.degree v.val := by
  classical
  let f : (G.induce S).neighborSet v ⊕ Fin 1 → G.neighborSet v.val :=
    Sum.elim (fun w => ⟨w.val.val,w.property⟩) (fun _ => ⟨c,hvc⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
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
    · intro w
      by_cases hw : w.val ∈ S
      · exact ⟨.inl ⟨⟨w.val,hw⟩,w.property⟩,rfl⟩
      · exact ⟨.inr 0,Subtype.ext (hout w.val w.property hw).symm⟩
  have hh := Fintype.card_congr (Equiv.ofBijective f hf)
  simpa only [Fintype.card_sum,Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree] using hh

 theorem first_spine_component_root_degree (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b) :
    (componentGraph G (subtreeEdges G (spineSet G p))
      (componentOf G (subtreeEdges G (spineSet G p)) a)).degree ⟨a,rfl⟩ + 1 = G.degree a := by
  classical
  let F := subtreeEdges G (spineSet G p)
  let d := componentOf G F a
  let a' : Fiber G F d := ⟨a,rfl⟩
  have hlen : 0 < p.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp (p.not_nil_of_ne hab)
  have ht : p.getVert 1 ∉ d.supp := by
    intro hh
    have he := spine_component_injective G hG p hp (p.getVert_mem_support 1) p.start_mem_support hh
    have hi := (hp.getVert_eq_start_iff (by omega : 1 ≤ p.length)).mp he
    omega
  have hadj : G.Adj a (p.getVert 1) := by simpa using p.adj_getVert_succ (i := 0) hlen
  have hout : ∀ w, G.Adj a w → w ∉ d.supp → w = p.getVert 1 := by
    intro w haw hw
    have hcross : componentOf G F a ≠ componentOf G F w := fun h => hw h.symm
    have hm := (adj_cross_spine_components G hG p haw hcross).2
    exact hG.isAcyclic.eq_snd_of_adj_start hp haw hm
  have hh := induced_degree_add_one_eq G d.supp a' (p.getVert 1) ht hadj hout
  simpa only [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    componentGraph] using hh

 theorem last_spine_component_root_degree (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b) :
    (componentGraph G (subtreeEdges G (spineSet G p))
      (componentOf G (subtreeEdges G (spineSet G p)) b)).degree ⟨b,rfl⟩ + 1 = G.degree b := by
  have hh := first_spine_component_root_degree G hG p.reverse hp.reverse hab.symm
  rw [spineSet_reverse G p] at hh
  exact hh

 theorem first_spine_component_nonroot_degree (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b)
    (hdeg : ∀ v, v ≠ a → v ≠ b → G.degree v ≤ 2)
    (v : Fiber G (subtreeEdges G (spineSet G p))
      (componentOf G (subtreeEdges G (spineSet G p)) a)) (hv : v ≠ ⟨a,rfl⟩) :
    (componentGraph G (subtreeEdges G (spineSet G p))
      (componentOf G (subtreeEdges G (spineSet G p)) a)).degree v ≤ 2 := by
  classical
  have hva : v.val ≠ a := fun h => hv (Subtype.ext h)
  have hvb : v.val ≠ b := by
    intro h
    have hh : componentOf G (subtreeEdges G (spineSet G p)) v.val =
        componentOf G (subtreeEdges G (spineSet G p)) a := v.property
    rw [h] at hh
    exact hab (spine_component_injective G hG p hp p.end_mem_support p.start_mem_support hh).symm
  have hh := (induced_degree_le G _ v).trans (hdeg v.val hva hvb)
  simpa only [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    componentGraph] using hh

 theorem last_spine_component_nonroot_degree (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b)
    (hdeg : ∀ v, v ≠ a → v ≠ b → G.degree v ≤ 2)
    (v : Fiber G (subtreeEdges G (spineSet G p))
      (componentOf G (subtreeEdges G (spineSet G p)) b)) (hv : v ≠ ⟨b,rfl⟩) :
    (componentGraph G (subtreeEdges G (spineSet G p))
      (componentOf G (subtreeEdges G (spineSet G p)) b)).degree v ≤ 2 := by
  have hh := first_spine_component_nonroot_degree G hG p.reverse hp.reverse hab.symm
    (fun v hvb hva => hdeg v hva hvb)
  rw [spineSet_reverse G p] at hh
  exact hh v hv

end ExactPath.TreeBranchPattern
