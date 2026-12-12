import ExactPath.GeneralPacketCompoundState
import ExactPath.GeneralPacketPropagation
import ExactPath.QuotientPacketIndexedPacking
import ExactPath.QuotientPacketRootedPorts

namespace ExactPath.QuotientPacket
open scoped BigOperators

universe u

 theorem compoundBand_lowForBit {h : ℕ} {V : Type u} {G : SimpleGraph V} {n : ℕ}
    (f : AlphaLabeling G n) (r : V) (i : Fin (h+1)) (bit : Bool) (p : CompoundPort V) :
    compoundBand f r (lowForBit i bit) p=lowForBit i (compoundBand f r bit p) := by
  unfold compoundBand
  cases hs : compoundSame f r p <;> cases bit <;> simp [lowForBit]

/-- Actual compound pieces (seed plus a fixed even entry tail) lift on any
physically indexed graceful quotient. Every outgoing bridge uses a named old
seed vertex; no local labeling, endpoint equation, or global palette is assumed. -/
theorem compound_lift_indexed_witness {h : ℕ} {Q : SimpleGraph (Fin (h+1))}
    (g : GracefulLabeling Q h) (hdepth : ∀ i,depth g i=i)
    {root : Fin (h+1)} (E : RootedEdgeEncoding Q root) (hrank : ∀ i,E.rank i<h+1)
    (V : Fin (h+1) → Type u) (G : ∀ i,SimpleGraph (V i)) (m : Fin (h+1) → ℕ)
    (seed : ∀ i,AlphaLabeling (G i) (m i)) (connected : ∀ i,(G i).Connected)
    (r : ∀ i,V i) (t : Fin (h+1) → ℕ) (hp : ∀ i,0<2*t i)
    (exitPort : ∀ i,i≠root → V (E.parent i))
    (A D c : ℕ) (hseed : ∀ i,m i+1≤c)
    (htlo : ∀ i,A≤t i) (hthi : ∀ i,t i+c≤A+D)
    (hlarge : 8*((h+1)*((2*(h+1)+1)*D+c)+c)+16≤A) :
    ∃ a b : Fin (h+1) → ℕ,
    ∃ f : ∀ i,AlphaIndexing (pendantGraph (G i) (r i) (2*t i)) (a i) (b i),
      (∀ i,a i+b i=m i+2*t i+1) ∧
      (∀ e : Q.edgeSet,
        Nat.dist (NestedPacket.vertexRank f ((rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => Sum.inl (exitPort i hi))).left e)).val
          (NestedPacket.vertexRank f ((rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => Sum.inl (exitPort i hi))).right e)).val =
          vacancy (a := a) (b := b) g e) ∧
      ∀ e : Q.edgeSet,∃ bit : Bool,
        ((f ((rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => Sum.inl (exitPort i hi))).left e).1).vertex ((rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => Sum.inl (exitPort i hi))).left e).2).isLeft=
          lowForBit ((rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => Sum.inl (exitPort i hi))).left e).1 bit ∧
        ((f ((rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => Sum.inl (exitPort i hi))).right e).1).vertex ((rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => Sum.inl (exitPort i hi))).right e).2).isLeft=
          lowForBit ((rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => Sum.inl (exitPort i hi))).right e).1 bit := by
  classical
  let bitStep : ∀ i,i≠root → Bool → Bool := fun i hi bit =>
    compoundBand (seed (E.parent i)) (r (E.parent i)) bit (.inr (exitPort i hi))
  let bits := propagate E (fun _ => Bool) true bitStep
  have hbits (i : Fin (h+1)) (hi : i≠root) : bits i=
      compoundBand (seed (E.parent i)) (r (E.parent i)) (bits (E.parent i)) (.inr (exitPort i hi)) :=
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
  let exits (i : Fin (h+1)) (hi : i≠root) : CompoundPort (V (E.parent i)) := .inr (exitPort i hi)
  let forward (i : Fin (h+1)) (hi : i≠root) :=
    decide (block (E.parent i) (exits i hi)≤block i (entry i))
  have hclassOrder (i : Fin (h+1)) (v : V i) : (seed i).classSize v≤m i+1 := by
    have hh := (seed i).cut_le
    unfold AlphaLabeling.classSize
    split_ifs <;> omega
  have hclass (i : Fin (h+1)) (v : V i) : (seed i).classSize v≤c := by
    have hh := (seed i).cut_le
    have hc := hseed i
    unfold AlphaLabeling.classSize
    split_ifs <;> omega
  have ha : ∀ i,A≤a i ∧ a i≤A+D := by
    intro i
    have hs := hclassOrder i (r i)
    have hc := hseed i
    have hl := htlo i
    have hh := hthi i
    dsimp [a,compoundCut]
    split_ifs <;> constructor <;> omega
  have hb : ∀ i,A≤b i ∧ b i≤A+D := by
    intro i
    have hs := hclassOrder i (r i)
    have hc := hseed i
    have hl := htlo i
    have hh := hthi i
    dsimp [b,a,compoundCut]
    split_ifs <;> constructor <;> omega
  have hwidths : ∀ i p,A≤compoundWidth (seed i) (r i) (t i) p ∧
      compoundWidth (seed i) (r i) (t i) p≤A+D := by
    intro i p
    have hl := htlo i
    have hh := hthi i
    cases p with
    | inl x => have hs := hclass i (r i); dsimp [compoundWidth]; constructor <;> omega
    | inr v => have hs := hclass i v; dsimp [compoundWidth]; constructor <;> omega
  have hblock (i : Fin (h+1)) (hi : i≠root) :
      Nat.dist (block (E.parent i) (exits i hi)) (block i (entry i))=
        2*((g.colors (E.edge ⟨i,hi⟩)).val+1) := by
    have h₁ : band (E.parent i) (exits i hi)=lowForBit (E.parent i) (bits i) := by
      dsimp [band,low,exits]
      rw [compoundBand_lowForBit,← hbits i hi]
    have h₂ : band i (entry i)=lowForBit i (bits i) := rfl
    dsimp [block]
    rw [h₁,h₂,same_bit_block_distance g hdepth]
    have hg := g.edge_length (E.edge ⟨i,hi⟩)
    change Nat.dist (g.label (E.parent i)).val (g.label i).val=_ at hg
    rw [hg]
  have htrial (i : Fin (h+1)) (hi : i≠root) (x : ℤ) :
      |trial x (start (E.parent i) (exits i hi)) (start i (entry i))
        (P i hi) (forward i hi)-x|≤2*(h+1)*D := by
    let u := block (E.parent i) (exits i hi)
    let v := block i (entry i)
    have hu : u<2*(h+1) := blockAt_lt _ _
    have hv : v<2*(h+1) := blockAt_lt _ _
    have hd := hblock i hi
    change Nat.dist u v=_ at hd
    by_cases huv : u≤v
    · have hf : forward i hi=true := by simp [forward,u,v] at *; exact huv
      rw [hf]
      apply trial_drift_forward
      · exact prefix_sum_mono widths huv
      · exact vacancy_prefix_drift g a b A D u v ha hb (E.edge ⟨i,hi⟩) huv hv.le
          (by unfold Nat.dist at hd; omega)
    · have hf : forward i hi=false := by simp [forward,u,v] at *; exact huv
      rw [hf]
      apply trial_drift_backward
      · exact prefix_sum_mono widths (by omega : v≤u)
      · exact vacancy_prefix_drift g a b A D v u ha hb (E.edge ⟨i,hi⟩) (by omega) hu.le
          (by unfold Nat.dist at hd; omega)
  have hlarge' : 8*((h+1)*(2*(h+1)*D+D+c)+c)+16≤A := by nlinarith
  obtain ⟨F,_,_,hedges⟩ := exists_tolerant_port_states E (fun i => CompoundPort (V i))
    (fun i => CompoundState (seed i) (r i) (t i) (hp i) (low i))
    (fun _ F p => F.coord p) (fun i => compoundWidth (seed i) (r i) (t i)) start entry exits P forward
    (h+1) A D c (2*(h+1)*D) hrank hlarge' hwidths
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
    · have hc := (F (E.parent i)).color (.inr (exitPort i hi))
      rw [compoundBand_lowForBit,← hbits i hi] at hc
      exact hc
    · exact (F i).color (.inl ())

end ExactPath.QuotientPacket
