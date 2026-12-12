import ExactPath.GeneralPacketSparseCompoundCost
import ExactPath.GeneralPacketSparseCompoundBudget

namespace ExactPath.QuotientPacket
open scoped BigOperators
open ComparablePacketGeometry SparseSizeCorrection
universe u

 theorem sparse_compound_corrected_witness {h M : ℕ} {Q : SimpleGraph (Fin (h+1))}
    (g : GracefulLabeling Q h) (hdepth : ∀ i,depth g i=i)
    {root : Fin (h+1)} (E : RootedEdgeEncoding Q root)
    (V : Fin (h+1) → Type u) (G : ∀ i,SimpleGraph (V i)) (m : Fin (h+1) → ℕ)
    (seed : ∀ i,AlphaLabeling (G i) (m i)) (connected : ∀ i,(G i).Connected)
    (r : ∀ i,V i) (exitPort : ∀ i,i≠root → CompoundPort (V (E.parent i)))
    {name : Fin (h+1) → Fin M} {H : ℕ} {p : Fin (h+1) → ℕ}
    {S : Fin M → ℕ} {d : Fin M → ℤ} (R : CorrectedComparableBaseline name H p S d)
    (hpbit : ∀ i,p i≤1) (hparity : ∀ i,(m i+1)%2=p i%2)
    (C : ℕ) (hseed : ∀ i,m i+1≤C) (hdegree : ∀ v,Q.degree v≤2*M)
    (hlarge : 100*((h+1)+1)^2*(C+1)+200*(M+1)^2*(∑j,(d j).natAbs)≤H/(h+1)) :
    ∃ (t : Fin (h+1) → ℕ) (hp : ∀ i,0<2*t i),
      (∀ i,m i+2*t i+1=R.lower i+R.upper i) ∧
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
  let W := H/(h+1)
  let D := ∑j,(d j).natAbs
  let t₀ := fun i => (PieceBaseline.lower H i+PieceBaseline.upper H p i-(m i+1))/2
  let t := fun i => (R.lower i+R.upper i-(m i+1))/2
  let A := W-C-2*D
  let B := 6*(h+1)^2*(C+1)+16*(M+1)^2*D+(h+2)*C
  have hreserve : 8*(B+C)+16≤A := sparse_compound_budget_reserve (h+1) M C D W (by omega) hlarge
  have hCW : C≤W := by
    have ha : 16≤A := by omega
    dsimp [A] at ha
    omega
  have hbase (i : Fin (h+1)) := PieceBaseline.band_bounds H p hpbit i
  have hparbase (i : Fin (h+1)) :
      (PieceBaseline.lower H i+PieceBaseline.upper H p i)%2=(m i+1)%2 := by
    exact (PieceBaseline.size_parity H p i).trans (hparity i).symm
  have hparnew (i : Fin (h+1)) : (R.lower i+R.upper i)%2=(m i+1)%2 :=
    (R.parity i).trans (hparity i).symm
  have htlo (i : Fin (h+1)) : A≤t i := by
    have hb := corrected_band_lower_bound R i
    have hs := hseed i
    dsimp [A,W,D,t]
    omega
  have hpos (i : Fin (h+1)) : 0<2*t i := by have := htlo i; omega
  have hnewle (i : Fin (h+1)) : m i+1≤R.lower i+R.upper i := by
    have hb := corrected_band_lower_bound R i
    have hs := hseed i
    have ha : 16≤A := by omega
    dsimp [A,W,D] at ha
    omega
  have hbasele (i : Fin (h+1)) : m i+1≤PieceBaseline.lower H i+PieceBaseline.upper H p i := by
    have := hbase i
    have := hseed i
    dsimp [W] at hCW
    omega
  have hexact (i : Fin (h+1)) : m i+2*t i+1=R.lower i+R.upper i := by
    have := sparse_compound_tail_exact _ _ (hnewle i) (hparnew i)
    dsimp [t]
    omega
  have ht (i : Fin (h+1)) : (t i:ℤ)=t₀ i+widthChange R.c i.val :=
    sparse_compound_tail_change _ _ _ _ _ _ (hbasele i) (hnewle i) (R.lower_eq i) (R.upper_eq i) (hparbase i)
  have hband (i : Fin (h+1)) (s : ℕ) (hs : s≤m i+1) :
      W-C≤s+t₀ i ∧ s+t₀ i≤W-C+2*(C+1) := by
    have hb := sparse_compound_baseline_band W (PieceBaseline.lower H i) (PieceBaseline.upper H p i)
      (m i+1) s C ⟨(hbase i).1,(hbase i).2.1⟩ (hbase i).2.2 (hseed i) hs hCW (hparbase i)
    dsimp [t₀]
    omega
  obtain ⟨budget,hroot,hstep,hbound⟩ := sparse_compound_budget g E R hdegree C
  refine ⟨t,hpos,hexact,?_⟩
  apply budgeted_compound_lift_indexed_witness g hdepth E V G m seed connected r t hpos exitPort
    A B C hseed htlo budget (fun i hi => correctedEdgeCost g E R.c ⟨i,hi⟩+(4*(h+1)+2)*C)
    hroot hstep hbound hreserve
  intro bits hbits i hi x
  apply sparseCompound_drift seed r g hdepth E t₀ t R.c R.boundary_zero R.boundary_end ht
    (W-C) C bits _ _ _ exitPort hbits i hi x
  · intro j
    rw [(sparseCompound_widths seed r t₀ bits j).1]
    apply hband
    split_ifs
    · exact sparseCompound_class_bound seed j (r j)
    · omega
  · intro j
    rw [(sparseCompound_widths seed r t₀ bits j).2]
    apply hband
    split_ifs
    · omega
    · exact sparseCompound_class_bound seed j (r j)
  · intro j port
    cases port with
    | inl x => exact hband j _ (sparseCompound_class_bound seed j (r j))
    | inr v => exact hband j _ (sparseCompound_class_bound seed j v)

end ExactPath.QuotientPacket
