import ExactPath.OrderedSchedulingTreeExecutable

/-! # Finite executable root/branch-bit search
A concrete target carries a parent encoding for each proposed root. The search
checks exactly Boolean assignments on root-incident edges, never edge orders.
The cardinality bounds count candidates only; they are not runtime claims.
-/
namespace ExactPath.OrderedPattern.Scheduling
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj]
  {r : V} (E : RootedEdgeEncoding G r)

/-- Follow parents to the first edge of the root branch. -/
def rootBranch (a : {v : V // v ≠ r}) : G.incidenceSet r :=
  if h : E.parent a.val = r then
    ⟨(E.edge a).val, (G.edge_mem_incidenceSet_iff).mpr (by simp [RootedEdgeEncoding.edge,h])⟩
  else rootBranch ⟨E.parent a.val,h⟩
termination_by E.rank a.val
decreasing_by exact E.parent_lt a.val a.property

def sideFromBits (bits : G.incidenceSet r → Bool) (e : G.edgeSet) : Bool :=
  bits (rootBranch E (childExec E e))

include E in
 theorem sideFromBits_restrict (s : SideChoice G r) :
    sideFromBits E (rootRestriction s) = s.val := by
  have h : ∀ n a, E.rank a.val = n →
      rootRestriction s (rootBranch E a) = s.val (E.edge a) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a hn
      rw [rootBranch]
      split_ifs with hp
      · rfl
      · have hh := ih (E.rank (E.parent a.val)) (hn ▸ E.parent_lt a.val a.property)
          ⟨E.parent a.val,hp⟩ rfl
        rw [hh]
        exact s.property (E.edge ⟨E.parent a.val,hp⟩) (E.edge a) (E.parent a.val)
          (by simp [RootedEdgeEncoding.edge]) (by simp [RootedEdgeEncoding.edge]) hp
  funext e
  change rootRestriction s (rootBranch E (childExec E e)) = s.val e
  rw [h _ _ rfl, childExec_eq, child_edge]

instance rootSidesDecidable (side : G.edgeSet → Bool) : Decidable (RootSides G r side) := by
  unfold RootSides
  infer_instance

/-- At a fixed root, enumerate only its incident-edge Boolean assignments. -/
def rootMarginCheck (p : G.edgeSet → ℚ) (eta : ℚ) : Bool :=
  decide (∃ bits : G.incidenceSet r → Bool,
    RootSides G r (sideFromBits E bits) ∧
      treeMarginCheck E (sideFromBits E bits) p eta = true)

 theorem rootMarginCheck_iff (p : G.edgeSet → ℚ) (hp : ∀ e, 0 < p e)
    (eta : ℚ) (heta : 0 < 1 + eta) :
    rootMarginCheck E p eta = true ↔
      ∃ D : Data G, D.root = r ∧ D.RelativeMargin eta (fun e => (p e : ℝ)) := by
  simp only [rootMarginCheck, decide_eq_true_eq]
  constructor
  · rintro ⟨bits,hs,hc⟩
    obtain ⟨D,hr,_,hm⟩ := (treeMarginCheck_iff_data E _ hs p hp eta heta).mp hc
    exact ⟨D,hr,hm⟩
  · rintro ⟨D,hr,hm⟩
    subst r
    let s : SideChoice G D.root := ⟨D.side,D.sides⟩
    refine ⟨rootRestriction s, ?_, ?_⟩
    · rw [sideFromBits_restrict E s]; exact D.sides
    · rw [sideFromBits_restrict E s]
      exact (treeMarginCheck_iff_data E D.side D.sides p hp eta heta).mpr ⟨D,rfl,rfl,hm⟩

/-- All roots are tested using supplied actual parent encodings of the same
finite target. These encodings do not include a side order. -/
def targetMarginCheck (enc : ∀ r : V, RootedEdgeEncoding G r)
    (p : G.edgeSet → ℚ) (eta : ℚ) : Bool :=
  decide (∃ r : V, rootMarginCheck (enc r) p eta = true)

 theorem targetMarginCheck_iff (enc : ∀ r : V, RootedEdgeEncoding G r)
    (p : G.edgeSet → ℚ) (hp : ∀ e, 0 < p e) (eta : ℚ) (heta : 0 < 1 + eta) :
    targetMarginCheck enc p eta = true ↔
      ∃ D : Data G, D.RelativeMargin eta (fun e => (p e : ℝ)) := by
  simp only [targetMarginCheck, decide_eq_true_eq]
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨D,_,hm⟩ := (rootMarginCheck_iff (enc r) p hp eta heta).mp hr
    exact ⟨D,hm⟩
  · rintro ⟨D,hm⟩
    exact ⟨D.root, (rootMarginCheck_iff (enc D.root) p hp eta heta).mpr ⟨D,rfl,hm⟩⟩

/-- The corresponding exact strict-width root/branch-bit search. -/
def rootPacketCheck (a : G.edgeSet → ℕ) : Bool :=
  decide (∃ bits : G.incidenceSet r → Bool,
    RootSides G r (sideFromBits E bits) ∧
      treePacketCheck E (sideFromBits E bits) a = true)

 theorem rootPacketCheck_iff (a : G.edgeSet → ℕ) (ha : ∀ e, 0 < a e) :
    rootPacketCheck E a = true ↔
      ∃ D : Data G, D.root = r ∧ PacketMargin D a := by
  simp only [rootPacketCheck, decide_eq_true_eq]
  constructor
  · rintro ⟨bits,hs,hc⟩
    obtain ⟨D,hr,_,hm⟩ := (treePacketCheck_iff_data E _ hs a ha).mp hc
    exact ⟨D,hr,hm⟩
  · rintro ⟨D,hr,hm⟩
    subst r
    let s : SideChoice G D.root := ⟨D.side,D.sides⟩
    refine ⟨rootRestriction s, ?_, ?_⟩
    · rw [sideFromBits_restrict E s]; exact D.sides
    · rw [sideFromBits_restrict E s]
      exact (treePacketCheck_iff_data E D.side D.sides a ha).mpr ⟨D,rfl,rfl,hm⟩

def targetPacketCheck (enc : ∀ r : V, RootedEdgeEncoding G r)
    (a : G.edgeSet → ℕ) : Bool :=
  decide (∃ r : V, rootPacketCheck (enc r) a = true)

 theorem targetPacketCheck_iff (enc : ∀ r : V, RootedEdgeEncoding G r)
    (a : G.edgeSet → ℕ) (ha : ∀ e, 0 < a e) :
    targetPacketCheck enc a = true ↔ ∃ D : Data G, PacketMargin D a := by
  simp only [targetPacketCheck, decide_eq_true_eq]
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨D,_,hm⟩ := (rootPacketCheck_iff (enc r) a ha).mp hr
    exact ⟨D,hm⟩
  · rintro ⟨D,hm⟩
    exact ⟨D.root, (rootPacketCheck_iff (enc D.root) a ha).mpr ⟨D,rfl,hm⟩⟩

/-- The implemented search's branch-bit candidate count at one root. -/
theorem root_candidate_count (hdegree : G.degree r ≤ 3) :
    Fintype.card (G.incidenceSet r → Bool) ≤ 8 := by
  rw [Fintype.card_fun, Fintype.card_bool, G.card_incidenceSet_eq_degree]
  calc
    2 ^ G.degree r ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hdegree
    _ = 8 := by norm_num

/-- Total candidate count for the implemented finite search. -/
theorem target_candidate_count (hdegree : ∀ r : V, G.degree r ≤ 3) :
    Fintype.card ((r : V) × (G.incidenceSet r → Bool)) ≤ 8 * Fintype.card V := by
  rw [Fintype.card_sigma]
  calc
    ∑ r, Fintype.card (G.incidenceSet r → Bool) ≤ ∑ _r : V, 8 := by
      apply Finset.sum_le_sum
      intro r _
      exact root_candidate_count (hdegree r)
    _ = 8 * Fintype.card V := by simp [Nat.mul_comm]

end ExactPath.OrderedPattern.Scheduling
