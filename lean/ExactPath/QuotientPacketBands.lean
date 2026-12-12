import ExactPath.QuotientPacketPathState
import ExactPath.QuotientPacketRecursion

namespace ExactPath.QuotientPacket

 theorem tipBand_involution (n : ℕ) (b p : Bool) :
    tipBand n (tipBand n b p) p=b := by
  cases p <;> cases b <;> simp [tipBand]

/-- Same-bit bridge coloring is constructed on the actual rooted quotient.
Only path endpoint parities matter, so it is fixed before alpha orders. -/
 theorem exists_consistent_path_bits {I : Type*} {Q : SimpleGraph I} {r : I}
    (E : RootedEdgeEncoding Q r) (k : I → ℕ)
    (entry exitPort : ∀ i, i≠r → Bool) :
    ∃ firstBit : I → Bool, firstBit r=true ∧ ∀ i (hi : i≠r),
      tipBand (k i) (firstBit i) (entry i hi) =
        tipBand (k (E.parent i)) (firstBit (E.parent i)) (exitPort i hi) := by
  let step : ∀ i, i≠r → Bool → Bool := fun i hi parent =>
    tipBand (k i) (tipBand (k (E.parent i)) parent (exitPort i hi)) (entry i hi)
  refine ⟨propagate E (fun _ => Bool) true step,
    propagate_root E (fun _ => Bool) true step,?_⟩
  intro i hi
  rw [propagate_child E (fun _ => Bool) true step i hi]
  exact tipBand_involution _ _ _

/-- Which numerical band houses a given bit in the nested physical layout. -/
def lowForBit {n : ℕ} (i : Fin n) (bit : Bool) : Bool :=
  if bit then decide (i.val%2=0) else !decide (i.val%2=0)

def blockAt {n : ℕ} (i : Fin n) (low : Bool) : ℕ :=
  if low then i.val else 2*n-1-i.val

 theorem lowForBit_tipBand {n : ℕ} (i : Fin n) (k : ℕ) (b p : Bool) :
    tipBand k (lowForBit i b) p=lowForBit i (tipBand k b p) := by
  cases p <;> cases b <;> simp [lowForBit,tipBand]
  all_goals split_ifs <;> simp <;> omega

 theorem blockAt_lt {n : ℕ} (i : Fin n) (b : Bool) : blockAt i b<2*n := by
  have := i.isLt
  cases b <;> dsimp [blockAt] <;> omega

 theorem physicalBlock_eq_blockAt {n : ℕ} {a b : Fin n → ℕ} (i : Fin n)
    (x : Fin (a i) ⊕ Fin (b i)) : physicalBlock i x=blockAt i x.isLeft := rfl

variable {h : ℕ} {Q : SimpleGraph (Fin (h+1))} (g : GracefulLabeling Q h)

/-- Once vertices are enumerated by their derived physical depths, bit zero
and bit one are precisely the even and odd quotient-label blocks. -/
 theorem blockAt_lowForBit (hdepth : ∀ i, depth g i=i) (i : Fin (h+1)) (bit : Bool) :
    blockAt i (lowForBit i bit) =
      if bit then (evenBlock g i).val else (oddBlock g i).val := by
  have hd := depth_position g i
  rw [hdepth i] at hd
  have hc := complementary_blocks g i
  have he := evenBlock_parity g i
  have ho := oddBlock_parity g i
  cases bit <;> simp only [lowForBit,Bool.false_eq_true,if_false,if_true,blockAt]
  all_goals by_cases hi : i.val%2=0 <;> simp [hi] <;> omega

 theorem same_bit_block_distance (hdepth : ∀ i, depth g i=i)
    (i j : Fin (h+1)) (bit : Bool) :
    Nat.dist (blockAt i (lowForBit i bit)) (blockAt j (lowForBit j bit)) =
      2*Nat.dist (g.label i).val (g.label j).val := by
  rw [blockAt_lowForBit g hdepth,blockAt_lowForBit g hdepth]
  cases bit
  · exact oddBlock_distance g i j
  · exact evenBlock_distance g i j

end ExactPath.QuotientPacket
