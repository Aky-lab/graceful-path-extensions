import ExactPath.QuotientPacketRobustWitness

namespace ExactPath.QuotientPacket

variable {h : ℕ}

def pathLowWidth (k : Fin (h+1) → ℕ) (bits : Fin (h+1) → Bool) (i : Fin (h+1)) : ℕ :=
  if lowForBit i (bits i) then (k i+1)/2 else k i/2

def pathHighWidth (k : Fin (h+1) → ℕ) (bits : Fin (h+1) → Bool) (i : Fin (h+1)) : ℕ :=
  if lowForBit i (bits i) then k i/2 else (k i+1)/2

def pathBand (k : Fin (h+1) → ℕ) (bits : Fin (h+1) → Bool) (i : Fin (h+1)) (p : Bool) : Bool :=
  tipBand (k i) (lowForBit i (bits i)) p

def pathBlock (k : Fin (h+1) → ℕ) (bits : Fin (h+1) → Bool) (i : Fin (h+1)) (p : Bool) : ℕ :=
  blockAt i (pathBand k bits i p)

def pathStart (k : Fin (h+1) → ℕ) (bits : Fin (h+1) → Bool) (i : Fin (h+1)) (p : Bool) : ℕ :=
  ((NestedPacket.physicalWidths (pathLowWidth k bits) (pathHighWidth k bits)).take (pathBlock k bits i p)).sum

variable {Q : SimpleGraph (Fin (h+1))} (g : GracefulLabeling Q h)
  {root : Fin (h+1)} (E : RootedEdgeEncoding Q root)
  (k : Fin (h+1) → ℕ) (bits : Fin (h+1) → Bool)
  (entry exitPort : ∀ i,i≠root → Bool)

def pathTrial (i : Fin (h+1)) (hi : i≠root) (t : ℤ) : ℤ :=
  trial t (pathStart k bits (E.parent i) (exitPort i hi)) (pathStart k bits i (entry i hi))
    (vacancy (a := pathLowWidth k bits) (b := pathHighWidth k bits) g (E.edge ⟨i,hi⟩))
    (decide (pathBlock k bits (E.parent i) (exitPort i hi)≤pathBlock k bits i (entry i hi)))

 theorem pathBlock_edge_distance (hdepth : ∀ i,depth g i=i)
    (hbits : ∀ i (hi : i≠root),tipBand (k i) (bits i) (entry i hi)=
      tipBand (k (E.parent i)) (bits (E.parent i)) (exitPort i hi))
    (i : Fin (h+1)) (hi : i≠root) :
    Nat.dist (pathBlock k bits (E.parent i) (exitPort i hi)) (pathBlock k bits i (entry i hi))=
      2*((g.colors (E.edge ⟨i,hi⟩)).val+1) := by
  unfold pathBlock pathBand
  rw [lowForBit_tipBand,lowForBit_tipBand,hbits i hi,same_bit_block_distance g hdepth]
  have hg := g.edge_length (E.edge ⟨i,hi⟩)
  change Nat.dist (g.label (E.parent i)).val (g.label i).val=_ at hg
  rw [hg]

 theorem pathBlock_choice (hdepth : ∀ i,depth g i=i) (i : Fin (h+1)) (p : Bool) :
    pathBlock k bits i p=(evenBlock g i).val ∨ pathBlock k bits i p=(oddBlock g i).val := by
  unfold pathBlock pathBand
  rw [lowForBit_tipBand,blockAt_lowForBit g hdepth]
  cases tipBand (k i) (bits i) p <;> simp

end ExactPath.QuotientPacket
