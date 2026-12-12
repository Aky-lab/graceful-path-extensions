import ExactPath.PendantSiteZeroFaces

/-! One actual internal edge may be subdivided along with up to three named
pendant paths. Counts and attachment identities remain literal, including
zero-length pendant faces. -/
namespace ExactPath.PendantSites
attribute [local instance] Classical.propDecidable
open scoped BigOperators
variable {V I : Type} (G : SimpleGraph V) (parent : I → V)

noncomputable def markedCounts (e : G.edgeSet) (a : ℕ) (L : I → ℕ) :
    (host G parent).edgeSet → ℕ := by
  classical
  exact fun x => match (edgeEquiv G parent).symm x with
    | .inl f => if f=e then a else 0
    | .inr i => L i-1

@[simp] theorem markedCounts_edge (e : G.edgeSet) (a : ℕ) (L : I → ℕ)
    (x : Edge (I:=I) G) : markedCounts G parent e a L (edge G parent x) =
      match x with | .inl f => if f=e then a else 0 | .inr i => L i-1 := by
  classical
  change (match (edgeEquiv G parent).symm ((edgeEquiv G parent) x) with
    | .inl f => if f=e then a else 0 | .inr i => L i-1) = _
  rw [Equiv.symm_apply_apply]

noncomputable def markedPositiveGraph (e : G.edgeSet) (a : ℕ) (L : I → ℕ) :=
  ComponentSubdivision.graph (host G parent)
    (ComponentSubdivision.canonicalOrientation (host G parent)) (markedCounts G parent e a L)

def markedSites (e : G.edgeSet) : Set (host G parent).edgeSet :=
  insert (edge G parent (.inl e)) (sites G parent)

 theorem markedSites_card [Finite I] (e : G.edgeSet) :
    Nat.card (markedSites G parent e)≤Nat.card I+1 := by
  rw [Nat.card_coe_set_eq]
  exact (Set.ncard_insert_le _ _).trans_eq (by rw [← Nat.card_coe_set_eq,sites_card])

 theorem markedCounts_support (e : G.edgeSet) (a : ℕ) (L : I → ℕ) :
    ∀ x,x∉markedSites G parent e → markedCounts G parent e a L x=0 := by
  classical
  intro x hx
  obtain ⟨y,rfl⟩ := (edgeEquiv G parent).surjective x
  change edge G parent y ∉ markedSites G parent e at hx
  cases y with
  | inl f =>
    change markedCounts G parent e a L (edge G parent (.inl f))=0
    rw [markedCounts_edge]
    dsimp only
    split_ifs with hf
    · subst f; exact False.elim (hx (Set.mem_insert _ _))
    · rfl
  | inr i => exact False.elim (hx (Set.mem_insert_of_mem _ ⟨i,rfl⟩))

 theorem markedCounts_sum [Fintype I] [Fintype (host G parent).edgeSet]
    [Finite V] (e : G.edgeSet) (a : ℕ) (L : I → ℕ) :
    (∑ x,markedCounts G parent e a L x)=a+∑ i,(L i-1) := by
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  rw [← (edgeEquiv G parent).sum_comp]
  simp only [Fintype.sum_sum_type]
  have he (x : Edge (I:=I) G) :
      markedCounts G parent e a L ((edgeEquiv G parent) x)=
        match x with | .inl f => if f=e then a else 0 | .inr i => L i-1 :=
    markedCounts_edge G parent e a L x
  simp only [he]
  simp

 theorem marked_positive_threshold [Finite V] [Fintype I]
    (hG : G.IsTree) (hI : Nat.card I≤3) (e : G.edgeSet) :
    ∃ N : ℕ,∀ (a : ℕ) (L : I → ℕ),(∀ i,0<L i) → N≤a+∑ i,L i →
      Alpha (markedPositiveGraph G parent e a L) := by
  classical
  letI : Fintype (host G parent).edgeSet := Fintype.ofFinite _
  have hH := host_isTree G parent hG
  have hS : Nat.card (markedSites G parent e)≤4 := by
    have := markedSites_card G parent e;omega
  obtain ⟨N,hN⟩ := FourLeafPattern.total_length_threshold (host G parent)
    (markedSites G parent e) hH (FourLeafPattern.four_site_pattern_bound _ _ hH hS)
  refine ⟨N+Fintype.card I,?_⟩
  intro a L hL htotal
  apply hN (markedCounts G parent e a L) (markedCounts_support G parent e a L)
  rw [markedCounts_sum]
  have hs : (∑ i,L i)=(∑ i,(L i-1))+Fintype.card I := by
    have hi : L=fun i=>(L i-1)+1 := by funext i;have := hL i;omega
    conv_lhs => rw [hi]
    rw [Finset.sum_add_distrib]
    simp
  omega

noncomputable def markedGraph [Fintype I] (e : G.edgeSet) (a : ℕ) (L : I → ℕ) :=
  markedPositiveGraph G (fun i : active L=>parent i.val) e a (fun i=>L i.val)

 theorem marked_threshold [Finite V] [Fintype I]
    (hG : G.IsTree) (hI : Nat.card I≤3) (e : G.edgeSet) :
    ∃ N : ℕ,∀ (a : ℕ) (L : I → ℕ),N≤a+∑ i,L i → Alpha (markedGraph G parent e a L) := by
  classical
  have hex : ∀ S : Finset I,∃ N : ℕ,∀ (a : ℕ) (L : S → ℕ),
      (∀ i,0<L i) → N≤a+∑ i,L i →
        Alpha (markedPositiveGraph G (fun i:S=>parent i.val) e a L) := by
    intro S
    apply marked_positive_threshold _ _ hG _ e
    exact (Nat.card_le_card_of_injective (fun i:S=>i.val) Subtype.val_injective).trans hI
  choose N hN using hex
  refine ⟨Finset.univ.sup N,?_⟩
  intro a L hL
  apply hN (active L) a (fun i=>L i.val)
  · intro i;exact (mem_active L i.val).mp i.property
  · rw [active_sum]
    exact (Finset.le_sup (Finset.mem_univ (active L))).trans hL

/-- A literal internal-edge plus pendant-path target, with `a` new internal
vertices on the chosen old edge and `b` new vertices in the pendant arm. -/
noncomputable def mixedGraph (e : G.edgeSet) (p : V) (a b : ℕ) :=
  markedGraph G (fun _ : Unit=>p) e a (fun _=>b)

 theorem mixed_threshold [Finite V] (hG : G.IsTree) (e : G.edgeSet) (p : V) :
    ∃ N : ℕ,∀ a b : ℕ,N≤a+b → Alpha (mixedGraph G e p a b) := by
  obtain ⟨N,hN⟩ := marked_threshold G (fun _ : Unit=>p) hG (by simp) e
  refine ⟨N,?_⟩
  intro a b hab
  exact hN a (fun _=>b) (by simpa using hab)

end ExactPath.PendantSites
