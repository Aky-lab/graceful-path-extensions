import ExactPath.GeneralPacketCompoundWitness
import ExactPath.GeneralPacketBudgetPropagation

namespace ExactPath.QuotientPacket
open scoped BigOperators
universe u
section Layout
variable {h : ℕ} {V : Fin (h+1) → Type u} {G : ∀ i,SimpleGraph (V i)}
  {m : Fin (h+1) → ℕ} (seed : ∀ i,AlphaLabeling (G i) (m i)) (r : ∀ i,V i)
  (t : Fin (h+1) → ℕ) (bits : Fin (h+1) → Bool)
def sparseCompoundA (i : Fin (h+1)) := compoundCut (seed i) (r i) (t i) (lowForBit i (bits i))
def sparseCompoundB (i : Fin (h+1)) := m i+2*t i+1-sparseCompoundA seed r t bits i
def sparseCompoundBlock (i : Fin (h+1)) (p : CompoundPort (V i)) :=
  blockAt i (compoundBand (seed i) (r i) (lowForBit i (bits i)) p)
def sparseCompoundStart (i : Fin (h+1)) (p : CompoundPort (V i)) :=
  ((NestedPacket.physicalWidths (sparseCompoundA seed r t bits) (sparseCompoundB seed r t bits)).take
    (sparseCompoundBlock seed r bits i p)).sum
end Layout

/-- Actual compound pieces (seed plus a fixed even entry tail) lift on any
physically indexed graceful quotient. Each outgoing bridge uses its specified tip or named old
seed vertex. Local labelings and endpoint ranks are constructed from the budget. -/
theorem budgeted_compound_lift_indexed_witness {h : ℕ} {Q : SimpleGraph (Fin (h+1))}
    (g : GracefulLabeling Q h) (hdepth : ∀ i,depth g i=i)
    {root : Fin (h+1)} (E : RootedEdgeEncoding Q root)
    (V : Fin (h+1) → Type u) (G : ∀ i,SimpleGraph (V i)) (m : Fin (h+1) → ℕ)
    (seed : ∀ i,AlphaLabeling (G i) (m i)) (connected : ∀ i,(G i).Connected)
    (r : ∀ i,V i) (t : Fin (h+1) → ℕ) (hp : ∀ i,0<2*t i)
    (exitPort : ∀ i,i≠root → CompoundPort (V (E.parent i)))
    (A B c : ℕ) (hseed : ∀ i,m i+1≤c)
    (htlo : ∀ i,A≤t i)
    (budget : Fin (h+1) → ℕ) (cost : ∀ i,i≠root → ℕ)
    (hroot : c≤budget root)
    (hstep : ∀ i (hi : i≠root),budget (E.parent i)+cost i hi+c≤budget i)
    (hbound : ∀ i,budget i≤B) (hlarge : 8*(B+c)+16≤A)
    (hdrift : ∀ (bits : Fin (h+1) → Bool),
      (∀ i (hi : i≠root),bits i=compoundBand (seed (E.parent i)) (r (E.parent i))
        (bits (E.parent i)) (exitPort i hi)) →
      ∀ i (hi : i≠root) (x : ℤ),
      |trial x (sparseCompoundStart seed r t bits (E.parent i) (exitPort i hi))
        (sparseCompoundStart seed r t bits i (.inl ()))
        (vacancy (a:=sparseCompoundA seed r t bits) (b:=sparseCompoundB seed r t bits)
          g (E.edge ⟨i,hi⟩))
        (decide (sparseCompoundBlock seed r bits (E.parent i) (exitPort i hi)≤
          sparseCompoundBlock seed r bits i (.inl ())))-x|+
        |(compoundWidth (seed i) (r i) (t i) (.inl ()) : ℤ)-
          compoundWidth (seed (E.parent i)) (r (E.parent i)) (t (E.parent i)) (exitPort i hi)|≤cost i hi) :
    ∃ a b : Fin (h+1) → ℕ,
    ∃ f : ∀ i,AlphaIndexing (pendantGraph (G i) (r i) (2*t i)) (a i) (b i),
      (∀ i,a i+b i=m i+2*t i+1) ∧
      (∀ e : Q.edgeSet,
        Nat.dist (NestedPacket.vertexRank f ((rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => compoundVertex (r (E.parent i)) (t (E.parent i)) (hp (E.parent i)) (exitPort i hi))).left e)).val
          (NestedPacket.vertexRank f ((rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => compoundVertex (r (E.parent i)) (t (E.parent i)) (hp (E.parent i)) (exitPort i hi))).right e)).val =
          vacancy (a := a) (b := b) g e) ∧
      ∀ e : Q.edgeSet,∃ bit : Bool,
        ((f ((rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => compoundVertex (r (E.parent i)) (t (E.parent i)) (hp (E.parent i)) (exitPort i hi))).left e).1).vertex ((rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => compoundVertex (r (E.parent i)) (t (E.parent i)) (hp (E.parent i)) (exitPort i hi))).left e).2).isLeft=
          lowForBit ((rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => compoundVertex (r (E.parent i)) (t (E.parent i)) (hp (E.parent i)) (exitPort i hi))).left e).1 bit ∧
        ((f ((rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => compoundVertex (r (E.parent i)) (t (E.parent i)) (hp (E.parent i)) (exitPort i hi))).right e).1).vertex ((rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => compoundVertex (r (E.parent i)) (t (E.parent i)) (hp (E.parent i)) (exitPort i hi))).right e).2).isLeft=
          lowForBit ((rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => compoundVertex (r (E.parent i)) (t (E.parent i)) (hp (E.parent i)) (exitPort i hi))).right e).1 bit := by
  classical
  let bitStep : ∀ i,i≠root → Bool → Bool := fun i hi bit =>
    compoundBand (seed (E.parent i)) (r (E.parent i)) bit (exitPort i hi)
  let bits := propagate E (fun _ => Bool) true bitStep
  have hbits (i : Fin (h+1)) (hi : i≠root) : bits i=
      compoundBand (seed (E.parent i)) (r (E.parent i)) (bits (E.parent i)) (exitPort i hi) :=
    propagate_child E (fun _ => Bool) true bitStep i hi
  let low (i : Fin (h+1)) := lowForBit i (bits i)
  let a (i : Fin (h+1)) := compoundCut (seed i) (r i) (t i) (low i)
  let b (i : Fin (h+1)) := m i+2*t i+1-a i
  let widths := NestedPacket.physicalWidths a b
  let band (i : Fin (h+1)) (p : CompoundPort (V i)) := compoundBand (seed i) (r i) (low i) p
  let block (i : Fin (h+1)) (p : CompoundPort (V i)) := blockAt i (band i p)
  let start (i : Fin (h+1)) (p : CompoundPort (V i)) := (widths.take (block i p)).sum
  let P (i : Fin (h+1)) (hi : i≠root) := vacancy (a := a) (b := b) g (E.edge ⟨i,hi⟩)
  let entry (i : Fin (h+1)) : CompoundPort (V i) := .inl ()
  let exits (i : Fin (h+1)) (hi : i≠root) : CompoundPort (V (E.parent i)) := exitPort i hi
  let forward (i : Fin (h+1)) (hi : i≠root) :=
    decide (block (E.parent i) (exits i hi)≤block i (entry i))
  have hwidths : ∀ i p,A≤compoundWidth (seed i) (r i) (t i) p := by
    intro i p
    have hh := htlo i
    cases p <;> dsimp [compoundWidth] <;> omega
  have htrial := hdrift bits hbits
  obtain ⟨F,_,_,hedges⟩ := exists_budgeted_port_states E (fun i => CompoundPort (V i))
    (fun i => CompoundState (seed i) (r i) (t i) (hp i) (low i))
    (fun _ F p => F.coord p) (fun i => compoundWidth (seed i) (r i) (t i)) start entry exits P forward
    A B c budget cost hroot hstep hbound hlarge hwidths
    (fun i x hx hm hroom => CompoundState.realize (seed i) (connected i) (r i)
      (t i) c x (hp i) (hseed i) (low i) hx hm hroom) htrial
  let f (i : Fin (h+1)) : AlphaIndexing (pendantGraph (G i) (r i) (2*t i)) (a i) (b i) :=
    (F i).indexing
  have hr (i : Fin (h+1)) (p : CompoundPort (V i)) :
      (NestedPacket.vertexRank f ⟨i,compoundVertex (r i) (t i) (hp i) p⟩).val=
        start i p+(F i).coord p := by
    change (NestedPacket.rank a b ⟨i,(F i).indexing.vertex (compoundVertex (r i) (t i) (hp i) p)⟩).val=_
    rw [rank_physical_prefix,physicalBlock_eq_blockAt,(F i).color]
    rfl
  refine ⟨a,b,f,?_,?_,?_⟩
  · intro i
    have hc : a i≤m i+2*t i+1 := by
      rw [show a i=(F i).labeling.cut from (F i).cut.symm]
      exact (F i).labeling.cut_le
    dsimp [b]
    omega
  · intro e
    obtain ⟨⟨i,hi⟩,rfl⟩ := E.edge_surjective e
    simp only [rootedPorts_left,rootedPorts_right]
    change Nat.dist (NestedPacket.vertexRank f ⟨E.parent i,compoundVertex (r (E.parent i)) (t (E.parent i)) (hp (E.parent i)) (exits i hi)⟩).val
      (NestedPacket.vertexRank f ⟨i,compoundVertex (r i) (t i) (hp i) (entry i)⟩).val=_
    rw [hr,hr]
    have hh := hedges i hi
    apply Int.ofNat_inj.mp
    rw [nat_dist_cast,abs_sub_comm]
    simpa only [Nat.cast_add] using hh
  · intro e
    obtain ⟨⟨i,hi⟩,rfl⟩ := E.edge_surjective e
    rw [rootedPorts_left,rootedPorts_right]
    refine ⟨bits i,?_,?_⟩
    · have hc := (F (E.parent i)).color (exitPort i hi)
      rw [compoundBand_lowForBit,← hbits i hi] at hc
      exact hc
    · exact (F i).color (.inl ())

end ExactPath.QuotientPacket
