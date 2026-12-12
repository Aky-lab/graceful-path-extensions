import ExactPath.QuotientPacketGraph
import ExactPath.QuotientPacketDepth
import ExactPath.NestedPacketPacking

namespace ExactPath.QuotientPacket

open scoped BigOperators
universe u v
variable {I : Type u} {Q : SimpleGraph I} {h : ℕ} (g : GracefulLabeling Q h)
  (V : I → Type v) (G : ∀ i, SimpleGraph (V i))
  {a b : Fin (h+1) → ℕ}
  (f : ∀ i, AlphaIndexing (G ((depth g).symm i)) (a i) (b i))

/-- All original vertices, ordered in nested blocks at the quotient-induced depth. -/
noncomputable def nestedRank : (Σ i, V i) ≃ Fin ((∑ i, (a i+b i))-1+1) :=
  (Equiv.sigmaCongrLeft (β := V) (depth g).symm).symm.trans
    (NestedPacket.labelingRank f)

@[simp] theorem nestedRank_at_depth (i : Fin (h+1)) (x : V ((depth g).symm i)) :
    (nestedRank g V G f ⟨(depth g).symm i,x⟩).val =
      (NestedPacket.vertexRank f ⟨i,x⟩).val := by
  change (NestedPacket.labelingRank f
    ((Equiv.sigmaCongrLeft (β := V) (depth g).symm).symm
      ((Equiv.sigmaCongrLeft (β := V) (depth g).symm) ⟨i,x⟩))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The edge palette is constructed from local alpha colors and the actual
quotient edge lengths. There is no independently supplied vacancy oracle. -/
noncomputable def nestedPalette : Edge Q V G ≃ Fin ((∑ i, (a i+b i))-1) :=
  (((Equiv.sigmaCongrLeft (β := fun i => (G i).edgeSet) (depth g).symm).symm.trans
    (Equiv.sigmaCongrRight fun i => (f i).toAlphaLabeling.colors)).sumCongr
      (vacancyAssignment g)).trans
    (NestedPacketPalette.paletteEquiv (fun i => a i+b i) (fun i => (f i).nonempty))

@[simp] theorem nestedPalette_internal (i : Fin (h+1))
    (e : (G ((depth g).symm i)).edgeSet) :
    (nestedPalette g V G f (.inl ⟨(depth g).symm i,e⟩)).val =
      NestedPacket.innerOrder (fun i => a i+b i) i +
        ((f i).toAlphaLabeling.colors e).val := by
  change (NestedPacketPalette.paletteEquiv (fun i => a i+b i) (fun i => (f i).nonempty) (.inl
    ((Equiv.sigmaCongrRight fun i => (f i).toAlphaLabeling.colors)
      ((Equiv.sigmaCongrLeft (β := fun i => (G i).edgeSet) (depth g).symm).symm
        ((Equiv.sigmaCongrLeft (β := fun i => (G i).edgeSet) (depth g).symm)
          ⟨i,e⟩))))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem nestedPalette_bridge (e : Q.edgeSet) :
    (nestedPalette g V G f (.inr e)).val =
      NestedPacket.innerOrder (fun i => a i+b i) (vacancyCut g e).castSucc - 1 := rfl

/-- The vacancy `P_d`: total order of the `d` innermost actual packets, where
`d` is the edge length in the given quotient graceful labeling. -/
def vacancy (e : Q.edgeSet) : ℕ :=
  NestedPacket.innerOrder (fun i => a i+b i) (vacancyCut g e).castSucc

include f in
 theorem vacancy_positive (e : Q.edgeSet) : 1 ≤ vacancy (a := a) (b := b) g e :=
  NestedPacketPalette.inner_positive _ (fun i => (f i).nonempty) (vacancyCut g e)

/-- General nested packet lift on the actual graph. The remaining inputs are
literal distances between chosen ports under the constructed vertex rank. -/
noncomputable def gracefulPacking (p : Ports Q V)
    (ports : ∀ e : Q.edgeSet,
      Nat.dist (nestedRank g V G f (p.left e)).val
        (nestedRank g V G f (p.right e)).val = vacancy (a := a) (b := b) g e) :
    GracefulLabeling (graph Q V G p) ((∑ i, (a i+b i))-1) :=
  gracefulLabeling Q V G p (nestedRank g V G f) (nestedPalette g V G f)
    (by
      intro i e
      obtain ⟨j,rfl⟩ := (depth g).symm.surjective i
      have he := NestedPacket.internal_length f j e
      have hr : (fun x : V ((depth g).symm j) =>
          (nestedRank g V G f ⟨(depth g).symm j,x⟩).val) =
          (fun x => (NestedPacket.vertexRank f ⟨j,x⟩).val) := by
        funext x
        exact nestedRank_at_depth g V G f j x
      rw [hr,nestedPalette_internal]
      exact he)
    (by
      intro e
      rw [nestedPalette_bridge, ports]
      exact (Nat.sub_add_cancel (vacancy_positive g V G f e)).symm)

 theorem graceful_tree_packing (p : Ports Q V)
    (ports : ∀ e : Q.edgeSet,
      Nat.dist (nestedRank g V G f (p.left e)).val
        (nestedRank g V G f (p.right e)).val = vacancy (a := a) (b := b) g e)
    (hQ : Q.IsTree) (ht : ∀ i, (G i).IsTree) :
    (graph Q V G p).IsTree ∧ Graceful (graph Q V G p) := by
  letI : Fintype I := Fintype.ofEquiv _ g.label.symm
  letI : ∀ i, Finite (V i) := fun i => by
    obtain ⟨j,rfl⟩ := (depth g).symm.surjective i
    exact Finite.of_equiv _ (f j).vertex.symm
  exact ⟨isTree Q V G p hQ ht, ⟨_,⟨gracefulPacking g V G f p ports⟩⟩⟩

end ExactPath.QuotientPacket
