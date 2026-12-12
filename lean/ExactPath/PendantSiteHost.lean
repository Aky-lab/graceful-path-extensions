import ExactPath.FourLeafPatternTheorem

/-! A literal fixed host obtained by attaching one distinct seed leaf at each
named site. Repeated attachment vertices are allowed; the new edge identities
remain distinct. This host supports the pendant corollaries of the site theorem. -/
namespace ExactPath.PendantSites
universe u v
variable {V : Type u} {I : Type v} (G : SimpleGraph V) (parent : I → V)

abbrev Edge := G.edgeSet ⊕ I

def endpoints : Edge (I:=I) G → Sym2 (V ⊕ I)
  | .inl e => e.val.map Sum.inl
  | .inr i => s(.inl (parent i),.inr i)

def host : SimpleGraph (V ⊕ I) :=
  SimpleGraph.fromEdgeSet (Set.range (endpoints G parent))

 theorem endpoints_injective : Function.Injective (endpoints G parent) := by
  intro a b h
  cases a with
  | inl a =>
    rcases a with ⟨a,ha⟩
    induction a using Sym2.inductionOn with
    | _ x y =>
      cases b with
      | inl b =>
        apply congrArg Sum.inl
        apply Subtype.ext
        exact Sym2.map.injective Sum.inl_injective h
      | inr j =>
        simp only [endpoints,Sym2.map_pair_eq,Sym2.eq_iff,Sum.inl.injEq,
          Sum.inl_ne_inr, false_and,and_false,or_self] at h
  | inr i =>
    cases b with
    | inl b =>
      rcases b with ⟨b,hb⟩
      induction b using Sym2.inductionOn with
      | _ x y =>
        simp only [endpoints,Sym2.map_pair_eq,Sym2.eq_iff,Sum.inl.injEq,
          Sum.inr_ne_inl,false_and,and_false,or_self] at h
    | inr j =>
      simp only [endpoints,Sym2.eq_iff,Sum.inl.injEq,Sum.inr.injEq,
        Sum.inl_ne_inr,Sum.inr_ne_inl,false_and,or_false] at h
      exact congrArg Sum.inr h.2

 theorem endpoints_not_diag (e : Edge (I:=I) G) : ¬(endpoints G parent e).IsDiag := by
  cases e with
  | inl e =>
    rcases e with ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y => simpa [endpoints] using G.ne_of_adj he
  | inr i => simp [endpoints]

 theorem host_edgeSet : (host G parent).edgeSet=Set.range (endpoints G parent) := by
  rw [host,SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact fun h=>h.1
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x,rfl⟩,endpoints_not_diag G parent x⟩

def edge (x : Edge (I:=I) G) : (host G parent).edgeSet :=
  ⟨endpoints G parent x,by rw [host_edgeSet];exact ⟨x,rfl⟩⟩

noncomputable def edgeEquiv : Edge (I:=I) G ≃ (host G parent).edgeSet :=
  Equiv.ofBijective (edge G parent) ⟨
    fun _ _ h=>endpoints_injective G parent (congrArg Subtype.val h),by
    rintro ⟨e,he⟩
    rw [host_edgeSet] at he
    obtain ⟨x,rfl⟩ := he
    exact ⟨x,rfl⟩⟩

def oldHom : G →g host G parent where
  toFun := Sum.inl
  map_rel' := by
    intro x y hxy
    exact (edge G parent (.inl ⟨s(x,y),hxy⟩)).property

 theorem leaf_adj (i : I) : (host G parent).Adj (.inl (parent i)) (.inr i) :=
  (edge G parent (.inr i)).property

 theorem host_connected (hG : G.Connected) : (host G parent).Connected := by
  obtain ⟨r⟩ := hG.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl r,?_⟩
  intro x
  cases x with
  | inl x => exact (hG r x).map (oldHom G parent)
  | inr i => exact ((hG r (parent i)).map (oldHom G parent)).trans (leaf_adj G parent i).reachable

 theorem host_isTree [Finite V] [Finite I] (hG : G.IsTree) : (host G parent).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨host_connected G parent hG.connected,?_⟩
  rw [← Nat.card_congr (edgeEquiv G parent),Nat.card_sum,Nat.card_sum]
  have h := (SimpleGraph.isTree_iff_connected_and_card.mp hG).2
  omega

end ExactPath.PendantSites
