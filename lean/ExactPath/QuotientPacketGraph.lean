import ExactPath.NestedPacketGraph

namespace ExactPath.QuotientPacket

universe u v
variable {I : Type u} (Q : SimpleGraph I) (V : I → Type v)
  (G : ∀ i, SimpleGraph (V i))

/-- Actual incident ports, with an arbitrary orientation of each quotient edge.
The endpoint equation prevents replacing the quotient by an abstract edge count. -/
structure Ports where
  left : Q.edgeSet → Σ i, V i
  right : Q.edgeSet → Σ i, V i
  endpoints : ∀ e, s((left e).1, (right e).1) = e.val

/-- Choose one port for each incidence of an actual quotient edge. Orientation
is selected only to represent the unordered edge and adds no input hypothesis. -/
noncomputable def Ports.ofIncidence
    (port : ∀ (e : Q.edgeSet) (i : I), i ∈ e.val → V i) : Ports Q V where
  left e := ⟨e.val.out.1, port e _ (Sym2.out_fst_mem _)⟩
  right e := ⟨e.val.out.2, port e _ (Sym2.out_snd_mem _)⟩
  endpoints e := e.val.out_eq

abbrev Edge := (Σ i, (G i).edgeSet) ⊕ Q.edgeSet

variable (p : Ports Q V)

def endpoints : Edge Q V G → Sym2 (Σ i, V i)
  | .inl ⟨i,e⟩ => e.val.map (Sigma.mk i)
  | .inr e => s(p.left e, p.right e)

def graph : SimpleGraph (Σ i, V i) :=
  SimpleGraph.fromEdgeSet (Set.range (endpoints Q V G p))

@[simp] theorem bridge_projection (e : Q.edgeSet) :
    (endpoints Q V G p (.inr e)).map Sigma.fst = e.val := p.endpoints e

 theorem left_ne_right (e : Q.edgeSet) : (p.left e).1 ≠ (p.right e).1 := by
  have he : Q.Adj (p.left e).1 (p.right e).1 := by
    change s((p.left e).1, (p.right e).1) ∈ Q.edgeSet
    rw [p.endpoints]; exact e.property
  exact Q.ne_of_adj he

 theorem endpoints_injective : Function.Injective (endpoints Q V G p) := by
  intro a b hab
  cases a with
  | inl a =>
    rcases a with ⟨i,e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      cases b with
      | inl b =>
        rcases b with ⟨j,e,he⟩
        induction e using Sym2.inductionOn with
        | _ z t =>
          have hi : i = j := by
            have hh := congrArg (Sym2.map Sigma.fst) hab
            simpa [endpoints] using hh
          subst j
          have hh : s(x,y) = s(z,t) :=
            Sym2.map.injective (show Function.Injective (Sigma.mk i : V i → Σ j, V j) from
              fun _ _ hh => eq_of_heq (Sigma.mk.inj hh).2) hab
          exact congrArg Sum.inl (congrArg (Sigma.mk i) (Subtype.ext hh))
      | inr e =>
        have hh := congrArg (Sym2.map Sigma.fst) hab
        simp only [endpoints, Sym2.map_mk] at hh
        have hd : (p.left e).1 = (p.right e).1 := by
          simp only [Sym2.eq_iff] at hh
          rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
          · exact h1.symm.trans h2
          · exact h2.symm.trans h1
        exact (left_ne_right Q V p e hd).elim
  | inr e =>
    cases b with
    | inl b =>
      rcases b with ⟨i,e',he⟩
      induction e' using Sym2.inductionOn with
      | _ x y =>
        have hh := congrArg (Sym2.map Sigma.fst) hab
        simp only [endpoints, Sym2.map_mk, Sym2.eq_iff] at hh
        rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · exact (left_ne_right Q V p e (h1.trans h2.symm)).elim
        · exact (left_ne_right Q V p e (h1.trans h2.symm)).elim
    | inr e' =>
      apply congrArg Sum.inr
      apply Subtype.ext
      simpa only [bridge_projection] using congrArg (Sym2.map Sigma.fst) hab

 theorem endpoints_not_isDiag (e : Edge Q V G) :
    ¬ (endpoints Q V G p e).IsDiag := by
  cases e with
  | inl e =>
    rcases e with ⟨i,e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y => simpa [endpoints] using (G i).ne_of_adj he
  | inr e =>
    simp only [endpoints, Sym2.mk_isDiag_iff]
    intro h
    exact left_ne_right Q V p e (congrArg Sigma.fst h)

 theorem graph_edgeSet : (graph Q V G p).edgeSet = Set.range (endpoints Q V G p) := by
  rw [graph, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact fun h => h.1
  · rintro ⟨a,rfl⟩
    exact ⟨⟨a,rfl⟩, endpoints_not_isDiag Q V G p a⟩

def edge (e : Edge Q V G) : (graph Q V G p).edgeSet :=
  ⟨endpoints Q V G p e, by rw [graph_edgeSet]; exact ⟨e,rfl⟩⟩

noncomputable def edgeEquiv : Edge Q V G ≃ (graph Q V G p).edgeSet :=
  Equiv.ofBijective (edge Q V G p) ⟨
    fun _ _ h => endpoints_injective Q V G p (congrArg Subtype.val h), by
    rintro ⟨e,he⟩
    rw [graph_edgeSet] at he
    obtain ⟨a,rfl⟩ := he
    exact ⟨a,rfl⟩⟩

@[simp] theorem edgeEquiv_val (e : Edge Q V G) :
    (edgeEquiv Q V G p e).val = endpoints Q V G p e := rfl

def inclusion (i : I) : G i →g graph Q V G p where
  toFun := Sigma.mk i
  map_rel' := by
    intro x y hxy
    exact (edge Q V G p (.inl ⟨i,⟨s(x,y),hxy⟩⟩)).property

/-- No extra edges appear inside any packet. -/
@[simp] theorem graph_adj_same (i : I) (x y : V i) :
    (graph Q V G p).Adj ⟨i,x⟩ ⟨i,y⟩ ↔ (G i).Adj x y := by
  constructor
  · intro hadj
    change s(⟨i,x⟩,⟨i,y⟩) ∈ (graph Q V G p).edgeSet at hadj
    rw [graph_edgeSet] at hadj
    obtain ⟨a,ha⟩ := hadj
    cases a with
    | inl a =>
      rcases a with ⟨j,e,he⟩
      induction e using Sym2.inductionOn with
      | _ z t =>
        have hij : j = i := by
          have hh := congrArg (Sym2.map Sigma.fst) ha
          simpa [endpoints] using hh
        subst j
        have hh : s(z,t) = s(x,y) :=
          Sym2.map.injective (show Function.Injective (Sigma.mk i : V i → Σ j, V j) from
            fun _ _ hh => eq_of_heq (Sigma.mk.inj hh).2) ha
        change s(x,y) ∈ (G i).edgeSet
        exact hh ▸ he
    | inr e =>
      have hh := congrArg (Sym2.map Sigma.fst) ha
      simp only [endpoints,Sym2.map_mk,Sym2.eq_iff] at hh
      rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact (left_ne_right Q V p e (h1.trans h2.symm)).elim
      · exact (left_ne_right Q V p e (h1.trans h2.symm)).elim
  · exact (inclusion Q V G p i).map_rel

 theorem bridge (e : Q.edgeSet) : (graph Q V G p).Adj (p.left e) (p.right e) :=
  (edge Q V G p (.inr e)).property

 theorem reachable_of_adj (hc : ∀ i, (G i).Connected) {i j : I}
    (hij : Q.Adj i j) (x : V i) (y : V j) :
    (graph Q V G p).Reachable ⟨i,x⟩ ⟨j,y⟩ := by
  let e : Q.edgeSet := ⟨s(i,j),hij⟩
  have H := p.endpoints e
  change s((p.left e).1,(p.right e).1) = s(i,j) at H
  rcases hp : p.left e with ⟨k,a⟩
  rcases hq : p.right e with ⟨l,b⟩
  simp only [hp,hq,Sym2.eq_iff] at H
  have hb := (bridge Q V G p e).reachable
  rw [hp,hq] at hb
  rcases H with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ((hc _ x a).map (inclusion Q V G p _)).trans
      (hb.trans ((hc _ b y).map (inclusion Q V G p _)))
  · exact ((hc _ x b).map (inclusion Q V G p _)).trans
      (hb.symm.trans ((hc _ a y).map (inclusion Q V G p _)))

 theorem reachable_of_walk (hc : ∀ i, (G i).Connected) {i j : I}
    (w : Q.Walk i j) (x : V i) (y : V j) :
    (graph Q V G p).Reachable ⟨i,x⟩ ⟨j,y⟩ := by
  induction w with
  | nil => exact (hc _ x y).map (inclusion Q V G p _)
  | @cons i j k hij w ih =>
    obtain ⟨z⟩ := (hc j).nonempty
    exact (reachable_of_adj Q V G p hc hij x z).trans (ih z y)

 theorem connected (hQ : Q.Connected) (hc : ∀ i, (G i).Connected) :
    (graph Q V G p).Connected := by
  obtain ⟨i⟩ := hQ.nonempty
  obtain ⟨x⟩ := (hc i).nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨i,x⟩, ?_⟩
  rintro ⟨j,y⟩
  obtain ⟨w⟩ := hQ i j
  exact reachable_of_walk Q V G p hc w x y

 theorem isTree [Fintype I] [∀ i, Finite (V i)] (hQ : Q.IsTree)
    (ht : ∀ i, (G i).IsTree) : (graph Q V G p).IsTree := by
  classical
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨connected Q V G p hQ.connected (fun i => (ht i).connected), ?_⟩
  have he := Nat.card_congr (edgeEquiv Q V G p)
  have hc : ∀ i, Nat.card (V i) = Nat.card (G i).edgeSet + 1 := fun i =>
    (SimpleGraph.isTree_iff_connected_and_card.mp (ht i)).2.symm
  have hq := (SimpleGraph.isTree_iff_connected_and_card.mp hQ).2
  rw [Nat.card_sum, Nat.card_sigma] at he
  rw [Nat.card_sigma]
  simp_rw [hc]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hI : Nat.card I = Fintype.card I := Nat.card_eq_fintype_card
  rw [hI] at hq
  omega

noncomputable def gracefulLabeling {n : ℕ}
    (rank : (Σ i, V i) ≃ Fin (n+1)) (palette : Edge Q V G ≃ Fin n)
    (internalLength : ∀ i (e : (G i).edgeSet),
      edgeLength (fun x : V i => (rank ⟨i,x⟩).val) e.val =
        (palette (.inl ⟨i,e⟩)).val + 1)
    (bridgeLength : ∀ e : Q.edgeSet,
      Nat.dist (rank (p.left e)).val (rank (p.right e)).val =
        (palette (.inr e)).val + 1) : GracefulLabeling (graph Q V G p) n where
  label := rank
  colors := (edgeEquiv Q V G p).symm.trans palette
  edge_length := by
    intro e
    obtain ⟨a,rfl⟩ := (edgeEquiv Q V G p).surjective e
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, edgeEquiv_val]
    cases a with
    | inl a =>
      rcases a with ⟨i,e,he⟩
      induction e using Sym2.inductionOn with
      | _ x y => exact internalLength i ⟨s(x,y),he⟩
    | inr e => exact bridgeLength e

end ExactPath.QuotientPacket
