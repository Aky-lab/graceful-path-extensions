import ExactPath.QuotientPacketRootedPorts
import ExactPath.QuotientPacketPropagation
import ExactPath.QuotientPacketIndexedPacking

namespace ExactPath.QuotientPacket
open scoped BigOperators

/-- Unequal path-packet lifting in physical depth coordinates. Both the
same-parity band choices and every actual endpoint rank are constructed. -/
theorem robust_path_packing_indexed_witness {h : ℕ} {Q : SimpleGraph (Fin (h+1))}
    (g : GracefulLabeling Q h) (hdepth : ∀ i, depth g i=i)
    {r : Fin (h+1)} (E : RootedEdgeEncoding Q r)
    (hrank : ∀ i, E.rank i<h+1)
    (k : Fin (h+1) → ℕ) (hk : ∀ i, 0<k i)
    (entry exitPort : ∀ i, i≠r → Bool)
    (A D : ℕ) (hlarge : 8*(h+1)*(2*(h+1)+1)*D+16≤A)
    (hklo : ∀ i, A≤k i/2) (hkhi : ∀ i, (k i+1)/2≤A+D) :
    ∃ bits : Fin (h+1) → Bool,
    ∃ f : ∀ i, AlphaIndexing (SimpleGraph.pathGraph (k i))
      (if lowForBit i (bits i) then (k i+1)/2 else k i/2)
      (if lowForBit i (bits i) then k i/2 else (k i+1)/2),
      (∀ i (hi : i≠r), tipBand (k i) (bits i) (entry i hi)=
        tipBand (k (E.parent i)) (bits (E.parent i)) (exitPort i hi)) ∧
      (∀ i p, ((f i).vertex (pathTip (k i) (hk i) p)).isLeft =
        lowForBit i (tipBand (k i) (bits i) p)) ∧
      ∀ e : Q.edgeSet,
        Nat.dist (NestedPacket.vertexRank f ((rootedPorts E (fun i => Fin (k i))
        (fun i hi => pathTip (k i) (hk i) (entry i hi))
        (fun i hi => pathTip (k (E.parent i)) (hk (E.parent i)) (exitPort i hi))).left e)).val
          (NestedPacket.vertexRank f ((rootedPorts E (fun i => Fin (k i))
        (fun i hi => pathTip (k i) (hk i) (entry i hi))
        (fun i hi => pathTip (k (E.parent i)) (hk (E.parent i)) (exitPort i hi))).right e)).val =
        vacancy
          (a := fun i => if lowForBit i (bits i) then (k i+1)/2 else k i/2)
          (b := fun i => if lowForBit i (bits i) then k i/2 else (k i+1)/2) g e := by
  classical
  obtain ⟨bits,_,hbits⟩ := exists_consistent_path_bits E k entry exitPort
  let low (i : Fin (h+1)) := lowForBit i (bits i)
  let a (i : Fin (h+1)) := if low i then (k i+1)/2 else k i/2
  let b (i : Fin (h+1)) := if low i then k i/2 else (k i+1)/2
  let widths := NestedPacket.physicalWidths a b
  let band (i : Fin (h+1)) (p : Bool) := tipBand (k i) (low i) p
  let block (i : Fin (h+1)) (p : Bool) := blockAt i (band i p)
  let start (i : Fin (h+1)) (p : Bool) := (widths.take (block i p)).sum
  let P (i : Fin (h+1)) (hi : i≠r) := vacancy (a := a) (b := b) g (E.edge ⟨i,hi⟩)
  let forward (i : Fin (h+1)) (hi : i≠r) :=
    decide (block (E.parent i) (exitPort i hi)≤block i (entry i hi))
  have ha : ∀ i, A≤a i ∧ a i≤A+D := by
    intro i
    have h₁ := hklo i
    have h₂ := hkhi i
    dsimp [a]
    split_ifs <;> constructor <;> omega
  have hb : ∀ i, A≤b i ∧ b i≤A+D := by
    intro i
    have h₁ := hklo i
    have h₂ := hkhi i
    dsimp [b]
    split_ifs <;> constructor <;> omega
  have hblock (i : Fin (h+1)) (hi : i≠r) :
      Nat.dist (block (E.parent i) (exitPort i hi)) (block i (entry i hi))=
        2*((g.colors (E.edge ⟨i,hi⟩)).val+1) := by
    have h₁ : band (E.parent i) (exitPort i hi)=
        lowForBit (E.parent i) (tipBand (k (E.parent i)) (bits (E.parent i)) (exitPort i hi)) :=
      lowForBit_tipBand _ _ _ _
    have h₂ : band i (entry i hi)=
        lowForBit i (tipBand (k (E.parent i)) (bits (E.parent i)) (exitPort i hi)) := by
      dsimp [band,low]
      rw [lowForBit_tipBand,hbits i hi]
    dsimp [block]
    rw [h₁,h₂,same_bit_block_distance g hdepth]
    have hg := g.edge_length (E.edge ⟨i,hi⟩)
    change Nat.dist (g.label (E.parent i)).val (g.label i).val=_ at hg
    rw [hg]
  have hwidths : ∀ i (_ : Bool), A≤(k i+1)/2 ∧ (k i+1)/2≤A+D := by
    intro i p
    have hh := hklo i
    exact ⟨by omega,hkhi i⟩
  have htrial (i : Fin (h+1)) (hi : i≠r) (t : ℤ) :
      |trial t (start (E.parent i) (exitPort i hi)) (start i (entry i hi))
        (P i hi) (forward i hi)-t|≤2*(h+1)*D := by
    let x := block (E.parent i) (exitPort i hi)
    let y := block i (entry i hi)
    have hx : x<2*(h+1) := blockAt_lt _ _
    have hy : y<2*(h+1) := blockAt_lt _ _
    have hd := hblock i hi
    change Nat.dist x y=_ at hd
    by_cases hxy : x≤y
    · have hf : forward i hi=true := by simp [forward,x,y] at *; exact hxy
      rw [hf]
      apply trial_drift_forward
      · exact prefix_sum_mono widths hxy
      · exact vacancy_prefix_drift g a b A D x y ha hb (E.edge ⟨i,hi⟩) hxy hy.le
          (by unfold Nat.dist at hd; omega)
    · have hf : forward i hi=false := by simp [forward,x,y] at *; exact hxy
      rw [hf]
      apply trial_drift_backward
      · exact prefix_sum_mono widths (by omega : y≤x)
      · exact vacancy_prefix_drift g a b A D y x ha hb (E.edge ⟨i,hi⟩) (by omega) hx.le
          (by unfold Nat.dist at hd; omega)
  obtain ⟨F,_,_,hedges⟩ := exists_robust_port_states E (fun _ => Bool)
    (fun i => PathState (k i) (hk i) (low i))
    (fun _ F p => F.coord p) (fun i _ => (k i+1)/2) start true entry exitPort P forward
    (h+1) A D hrank hlarge hwidths
    (fun i p t ht hm => PathState.realize (k i) t (hk i) (low i) p ht hm) htrial
  let f (i : Fin (h+1)) : AlphaIndexing (SimpleGraph.pathGraph (k i)) (a i) (b i) :=
    (F i).indexing
  have hr (i : Fin (h+1)) (p : Bool) :
      (NestedPacket.vertexRank f ⟨i,pathTip (k i) (hk i) p⟩).val=start i p+(F i).coord p := by
    change (NestedPacket.rank a b ⟨i,(F i).indexing.vertex (pathTip (k i) (hk i) p)⟩).val=_
    rw [rank_physical_prefix,physicalBlock_eq_blockAt,(F i).color]
    rfl
  refine ⟨bits,f,hbits,?_,?_⟩
  · intro i p
    rw [(F i).color]
    exact lowForBit_tipBand i (k i) (bits i) p
  intro e
  obtain ⟨⟨i,hi⟩,rfl⟩ := E.edge_surjective e
  simp only [rootedPorts_left,rootedPorts_right]
  rw [hr,hr]
  have hh := hedges i hi
  change |((start i (entry i hi) : ℤ)+(F i).coord (entry i hi))-
    ((start (E.parent i) (exitPort i hi) : ℤ)+(F (E.parent i)).coord (exitPort i hi))|=P i hi at hh
  apply Int.ofNat_inj.mp
  rw [nat_dist_cast,abs_sub_comm]
  simpa only [Nat.cast_add] using hh

end ExactPath.QuotientPacket
