import ExactPath.ValleyQuotientRobust
import ExactPath.ValleyQuotientExteriors

namespace ExactPath

theorem perturbed_valley_trunk_exteriors_alpha (m c d left right r h : ℕ) (hs : List ℕ)
    (hl : 0 < left) (hr : 0 < right) (ss : List TrunkArmStep)
    (hv : ValleyHalfWidths h hs)
    (hc : List.Forall₂ (fun (a b : ℕ) => |(a:ℤ)-(b:ℤ)| ≤ (c:ℤ))
      (h :: hs) (d/2 :: (ss.map (fun s => s.sideLength/2) ++ [r])))
    (hg : TrunkHalfSlackGuards m ss)
    (hleft : d/2 ≤ (left+1)/2+m) (hright : r ≤ (right+1)/2+m)
    (hmin : ∀ k ∈ h :: hs,
      (trunkPieces ss).length+3+2*(m+(ss.length+2)*c)+2 ≤ k) :
    Alpha (attachExterior
      (prescribedTrunk (plantJunction (initialExterior left hl) d) ss) right hr).graph := by
  obtain ⟨L,U,hw,hi⟩ := perturbed_valley_interval m c ((trunkPieces ss).length+3) h hs
    (d/2 :: (ss.map (fun s => s.sideLength/2) ++ [r])) hv hc (by simpa [Nat.add_assoc] using hmin)
  obtain ⟨hL,hU,htail⟩ := hi
  have hLU : L ≤ U := by omega
  have hUn : 0 ≤ U := by omega
  have hLn : 0 ≤ L := by omega
  have hLc : (L.toNat:ℤ)=L := Int.toNat_of_nonneg hLn
  have hUc : (U.toNat:ℤ)=U := Int.toNat_of_nonneg hUn
  let ps := ChainPathPiece.sideArm d :: trunkPieces ss ++ [ChainPathPiece.exterior right hr]
  have hcert : PathChainInterval (ChainPathPiece.exterior left hl :: ps) L U := by
    change 0 ≤ L ∧ U < ((left+1)/2 : ℕ) ∧ PathChainInterval ps L U
    refine ⟨by omega,by omega,?_⟩
    change 0 ≤ L ∧ U < ((d+1+1)/2 : ℕ) ∧ _
    refine ⟨by omega,by omega,?_⟩
    have hd : (d+1+1)/2-1=d/2 := by omega
    simpa only [ChainPathPiece.sideArm, hd, ↓reduceIte] using
      margin_halfWidthInterval_trunk_terminal m right r hr hright ss _ _ htail hg
  have ha : Alpha (assemblePathChain (initialExterior left hl) ps).graph := by
    apply exterior_chain_alpha_of_range_interval left hl ps L.toNat U.toNat
    · intro t htL htU
      apply PathChainInterval.ranges _ L U hcert t <;> omega
    · simp only [ps,List.length_cons,List.length_append,List.length_nil]
      omega
  change Alpha (assemblePathChain (plantJunction (initialExterior left hl) d)
    (trunkPieces ss ++ [ChainPathPiece.exterior right hr])).graph at ha
  rw [assemblePathChain_append] at ha
  rw [← prescribedTrunk_eq_partition] at ha
  exact ha


/-- Eventual robust quotient with both exteriors. The final entry of the
reference list and its integer counterpart `r` are an auxiliary numerical
terminal width only. They are not extra graph vertices. The reference can
use a duplicate of its last arm width; actual rounded arms need not be a valley. -/
theorem real_valley_eventual_robust_exteriors (h : ℝ) (hs : List ℝ) (m c : ℕ)
    (hv : RealValleyWidths h hs) (hp : ∀ a ∈ h :: hs, 0 < a) :
    ∃ N : ℕ, ∀ D ≥ N, ∀ (d left right r : ℕ) (hl : 0 < left) (hr : 0 < right)
      (ss : List TrunkArmStep),
      List.Forall₂ (fun (a : ℝ) (k : ℕ) => 0 ≤ a ∧ |(D:ℝ)*a-k| ≤ c)
        (h :: hs) (d/2 :: (ss.map (fun s => s.sideLength/2) ++ [r])) →
      TrunkHalfSlackGuards m ss →
      d/2 ≤ (left+1)/2+m → r ≤ (right+1)/2+m →
      Alpha (attachExterior
        (prescribedTrunk (plantJunction (initialExterior left hl) d) ss) right hr).graph := by
  let B := 2*hs.length+3+2*(m+(hs.length+1)*(c+1))+2
  obtain ⟨N,hN⟩ := eventually_large_rounded_halves (h :: hs) hp B
  refine ⟨N,?_⟩
  intro D hD d left right r hl hr ss he hg hleft hright
  have hlen : ss.length+1=hs.length := by
    have hh := he.length_eq
    simp only [List.length_cons,List.length_append,List.length_map,List.length_nil] at hh
    omega
  have hround := hv.round_scaled h hs D
  have herr := rounded_half_errors D c (h :: hs)
    (d/2 :: (ss.map (fun s => s.sideLength/2) ++ [r])) he
  apply perturbed_valley_trunk_exteriors_alpha m (c+1) d left right r _ _ hl hr ss
    hround herr hg hleft hright
  intro a ha
  have ha' : a ∈ (h :: hs).map (fun x => ⌊(D:ℝ)*x+1/2⌋₊) := ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha'
  have hb := hN D hD x hx
  have hparts := trunkPieces_length_le ss
  dsimp [B] at hb
  have hcount : ss.length+2=hs.length+1 := by omega
  rw [hcount]
  omega

end ExactPath
