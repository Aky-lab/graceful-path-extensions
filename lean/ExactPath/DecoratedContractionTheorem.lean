import ExactPath.DecoratedContractionPacket
import ExactPath.DecoratedContractionWidths

namespace ExactPath.DecoratedContraction
open scoped BigOperators
universe v
variable {I : Type} [DecidableEq I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (positive : ∀e,0<length e) (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ) (hk : ∀e,3≤k e)
    (V : I → Type v) (G : ∀i,SimpleGraph (V i)) (m : I → ℕ)
    (seed : ∀i,AlphaLabeling (G i) (m i))
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val)
    (width : ∀e,Fin (k e) → ℕ)
    (hwidth : ∀e j,seedExcess central k (fun i => m i+1) e j<width e j)
    (hsum : ∀e,(∑j,width e j)=length e+(m e.val+1)+(if e=central then m root+1 else 0))

include hk hwidth hsum in
 theorem normalized_group_sum (e : {i : I // i≠root}) :
    (∑j,spineWidths central k (fun i => m i+1) width e j)=
      PacketContraction.centralLengths (packetData E length) central e := by
  rw [spineWidths_group_sum central k hk (fun i => m i+1) length width
    (fun i => Nat.succ_pos (m i)) (fun e j => (hwidth e j).le) hsum e]
  unfold PacketContraction.centralLengths packetData OrderedBranchPacketData.ofRooted
  dsimp only
  split_ifs <;> omega

/-- Direct exact reconstruction from actual decorated group totals. The only
size premises describe the requested pieces; singleton-spine widths, endpoint
ports, and the target isomorphism are all computed. -/
noncomputable def normalizedPacketReassembleIso :=
  packetReassembleIso E length positive central hc k
    (spineWidths central k (fun i => m i+1) width)
    (spineWidths_positive central k (fun i => m i+1) width hwidth)
    (normalized_group_sum E length central k hk m width hwidth hsum)
    V G parentPort childPort

end ExactPath.DecoratedContraction
