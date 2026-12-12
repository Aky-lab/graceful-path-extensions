import ExactPath.OrderedSchedulingEncoding

/-! # Bare indexed-adjacency target checks, without an encoding provider -/
namespace ExactPath.OrderedPattern.Scheduling
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (hG : G.IsTree) (r : Fin n)

/-- Ancestor count is the primary key; the input vertex index breaks ties.
The distinguished root has rank zero. -/
def computedRank (v : Fin n) : ℕ :=
  if v = r then 0 else n * ancestorCount G r hG v + v.val + 1

 theorem computedRank_injective : Function.Injective (computedRank G hG r) := by
  intro v w h
  by_cases hv : v = r
  · subst v
    by_cases hw : w = r
    · exact hw.symm
    · simp [computedRank,hw] at h
  · by_cases hw : w = r
    · subst w; simp [computedRank,hv] at h
    · have hh := congrArg (fun k : ℕ => (k-1)%n) h
      simp only [computedRank, if_neg hv, if_neg hw, Nat.add_sub_cancel] at hh
      simp only [Nat.add_mod, Nat.mul_mod_right, zero_add,
        Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt w.isLt] at hh
      exact Fin.ext hh

 theorem computedRank_parent_lt (E : RootedEdgeEncoding G r)
    (v : Fin n) (hv : v ≠ r) : computedRank G hG r (E.parent v) < computedRank G hG r v := by
  by_cases hp : E.parent v = r
  · simp [computedRank,hp,hv]
  · simp only [computedRank, if_neg hp, if_neg hv]
    have hc := ancestorCount_parent_lt G r hG E v hv
    have hb := Nat.mul_le_mul_left n (Nat.add_one_le_iff.mpr hc)
    rw [Nat.mul_add, Nat.mul_one] at hb
    have hi := (E.parent v).isLt
    omega

/-- Construct the actual rooted encoding by finite adjacency searches. All
uses of a previously existing encoding are confined to correctness proofs. -/
def computedEncoding : RootedEdgeEncoding G r where
  parent := parentExec G r hG
  rank := computedRank G hG r
  rank_injective := computedRank_injective G hG r
  root_rank := by simp [computedRank]
  parent_root := by simp [parentExec]
  parent_lt v hv := by
    obtain ⟨E⟩ := exists_rootedEdgeEncoding G r hG
    rw [parentExec_eq G r hG E]
    exact computedRank_parent_lt G hG r E v hv
  adj_iff v w := by
    obtain ⟨E⟩ := exists_rootedEdgeEncoding G r hG
    rw [parentExec_eq G r hG E, parentExec_eq G r hG E]
    exact E.adj_iff v w

/-- End-to-end rational target-only executable check from indexed adjacency. -/
def indexedMarginCheck (p : G.edgeSet → ℚ) (eta : ℚ) : Bool :=
  targetMarginCheck (computedEncoding G hG) p eta

/-- End-to-end natural strict-width executable check from indexed adjacency. -/
def indexedPacketCheck (a : G.edgeSet → ℕ) : Bool :=
  targetPacketCheck (computedEncoding G hG) a

 theorem indexedMarginCheck_iff (p : G.edgeSet → ℚ) (hp : ∀ e, 0 < p e)
    (eta : ℚ) (heta : 0 < 1 + eta) :
    indexedMarginCheck G hG p eta = true ↔
      ∃ D : Data G, D.RelativeMargin eta (fun e => (p e : ℝ)) :=
  targetMarginCheck_iff (computedEncoding G hG) p hp eta heta

 theorem indexedPacketCheck_iff (a : G.edgeSet → ℕ) (ha : ∀ e, 0 < a e) :
    indexedPacketCheck G hG a = true ↔ ∃ D : Data G, PacketMargin D a :=
  targetPacketCheck_iff (computedEncoding G hG) a ha

end ExactPath.OrderedPattern.Scheduling
