import ExactPath.GeneralPacketPathLayout
import ExactPath.GeneralPacketBudgetPropagation

namespace ExactPath.QuotientPacket

/-- Complete actual path orders from a bounded potential for the literal
bridge-coordinate and endpoint-width costs. No endpoint ranks are supplied. -/
theorem budgeted_path_indexed_witness {h : ℕ} {Q : SimpleGraph (Fin (h+1))}
    (g : GracefulLabeling Q h) {root : Fin (h+1)} (E : RootedEdgeEncoding Q root)
    (k : Fin (h+1) → ℕ) (hk : ∀ i,0<k i)
    (entry exitPort : ∀ i,i≠root → Bool) (bits : Fin (h+1) → Bool)
    (hbits : ∀ i (hi : i≠root),tipBand (k i) (bits i) (entry i hi)=
      tipBand (k (E.parent i)) (bits (E.parent i)) (exitPort i hi))
    (A B : ℕ) (budget cost : Fin (h+1) → ℕ)
    (hbudget : ∀ i,budget i≤B)
    (hstep : ∀ i,i≠root → budget (E.parent i)+cost i≤budget i)
    (hlarge : 8*B+16≤A) (hwidth : ∀ i,A≤k i/2)
    (hdrift : ∀ i (hi : i≠root) (t : ℤ),
      |pathTrial g E k bits entry exitPort i hi t-t|+
        |(((k i+1)/2 : ℕ) : ℤ)-((k (E.parent i)+1)/2 : ℕ)|≤cost i) :
    ∃ f : ∀ i,AlphaIndexing (SimpleGraph.pathGraph (k i))
      (pathLowWidth k bits i) (pathHighWidth k bits i),
      (∀ i p,((f i).vertex (pathTip (k i) (hk i) p)).isLeft=
        lowForBit i (tipBand (k i) (bits i) p)) ∧
      (∀ e : Q.edgeSet,
        Nat.dist (NestedPacket.vertexRank f ((rootedPorts E (fun i => Fin (k i))
          (fun i hi => pathTip (k i) (hk i) (entry i hi))
          (fun i hi => pathTip (k (E.parent i)) (hk (E.parent i)) (exitPort i hi))).left e)).val
          (NestedPacket.vertexRank f ((rootedPorts E (fun i => Fin (k i))
          (fun i hi => pathTip (k i) (hk i) (entry i hi))
          (fun i hi => pathTip (k (E.parent i)) (hk (E.parent i)) (exitPort i hi))).right e)).val =
        vacancy (a := pathLowWidth k bits) (b := pathHighWidth k bits) g e) ∧
      ∀ i (hi : i≠root),∃ bit : Bool,
        ((f (E.parent i)).vertex (pathTip (k (E.parent i)) (hk (E.parent i)) (exitPort i hi))).isLeft=
          lowForBit (E.parent i) bit ∧
        ((f i).vertex (pathTip (k i) (hk i) (entry i hi))).isLeft=lowForBit i bit := by
  classical
  let incoming (i : Fin (h+1)) := if hi : i=root then true else entry i hi
  let P (i : Fin (h+1)) (hi : i≠root) :=
    vacancy (a := pathLowWidth k bits) (b := pathHighWidth k bits) g (E.edge ⟨i,hi⟩)
  let forward (i : Fin (h+1)) (hi : i≠root) :=
    decide (pathBlock k bits (E.parent i) (exitPort i hi)≤pathBlock k bits i (entry i hi))
  have hd (i : Fin (h+1)) (hi : i≠root) (t : ℤ) :
      |trial t (pathStart k bits (E.parent i) (exitPort i hi)) (pathStart k bits i (incoming i))
        (P i hi) (forward i hi)-t|+
        |(((k i+1)/2 : ℕ) : ℤ)-((k (E.parent i)+1)/2 : ℕ)|≤cost i := by
    simpa only [incoming,dif_neg hi] using hdrift i hi t
  obtain ⟨F,_,_,hedges⟩ := exists_budgeted_port_states E (fun _ => Bool)
    (fun i => PathState (k i) (hk i) (lowForBit i (bits i)))
    (fun _ F p => F.coord p) (fun i _ => (k i+1)/2) (pathStart k bits)
    incoming exitPort P forward A B 0 budget (fun i _ => cost i) (Nat.zero_le _)
    (fun i hi => by simpa using hstep i hi) hbudget (by simpa using hlarge)
    (fun i _ => by dsimp only; have := hwidth i; omega)
    (by
      intro i x hx hm hr
      dsimp only at hx hm hr
      have hmid : 2*x≠(k i+1)/2-1 := by unfold margin at hr; omega
      obtain ⟨F,hcoord,hall⟩ := PathState.realize (k i) x (hk i) (lowForBit i (bits i)) (incoming i) hx hmid
      refine ⟨F,hcoord,?_⟩
      intro q
      rw [hall q]
      simp) hd
  let f (i : Fin (h+1)) : AlphaIndexing (SimpleGraph.pathGraph (k i))
      (pathLowWidth k bits i) (pathHighWidth k bits i) := (F i).indexing
  have hc (i : Fin (h+1)) (p : Bool) :
      ((f i).vertex (pathTip (k i) (hk i) p)).isLeft=lowForBit i (tipBand (k i) (bits i) p) := by
    exact ((F i).color p).trans (lowForBit_tipBand _ _ _ _)
  have hr (i : Fin (h+1)) (p : Bool) :
      (NestedPacket.vertexRank f ⟨i,pathTip (k i) (hk i) p⟩).val=
        pathStart k bits i p+(F i).coord p := by
    change (NestedPacket.rank (pathLowWidth k bits) (pathHighWidth k bits)
      ⟨i,(F i).indexing.vertex (pathTip (k i) (hk i) p)⟩).val=_
    rw [rank_physical_prefix,physicalBlock_eq_blockAt]
    exact congrArg (fun z : Bool =>
      ((NestedPacket.physicalWidths (pathLowWidth k bits) (pathHighWidth k bits)).take (blockAt i z)).sum+
        physicalIndex ((F i).indexing.vertex (pathTip (k i) (hk i) p))) ((F i).color p)
  refine ⟨f,hc,?_,?_⟩
  · intro e
    obtain ⟨⟨i,hi⟩,rfl⟩ := E.edge_surjective e
    rw [rootedPorts_left,rootedPorts_right,hr,hr]
    have hh := hedges i hi
    simp only [incoming,dif_neg hi] at hh
    apply Int.ofNat_inj.mp
    rw [nat_dist_cast,abs_sub_comm]
    simpa only [Nat.cast_add] using hh
  · intro i hi
    refine ⟨tipBand (k i) (bits i) (entry i hi),?_,?_⟩
    · rw [hc,hbits]
    · exact hc _ _

end ExactPath.QuotientPacket
