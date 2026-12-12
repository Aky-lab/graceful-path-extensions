import ExactPath.AlphaSearch
import ExactPath.TailSeedBasics
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Nat.Find

/-! Executable seed lengths and finite uniform bounds. The existence proof is
used only to justify termination of increasing search; it is erased at runtime.
In particular none of the definitions below is `noncomputable`. -/
namespace ExactPath
namespace UniformTailSeed

variable {V : Type*} [Fintype V] [DecidableEq V]

instance pendantDecidable (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (l : ℕ) :
    DecidableRel (pendantGraph G r l).Adj := by
  intro a b
  cases a <;> cases b <;> dsimp [pendantGraph]
  all_goals first | infer_instance | exact decidable_of_iff _ SimpleGraph.pathGraph_adj.symm

/-- A finite executable test of a positive length, on the literal pendant graph. -/
def seedCheck (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (l : ℕ) : Bool :=
  decide (0 < l) && AlphaSearch.hasAlpha (Fintype.card V + l - 1) (pendantGraph G r l)

theorem seedCheck_iff (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (l : ℕ) :
    seedCheck G r l = true ↔ 0 < l ∧ Alpha (pendantGraph G r l) := by
  have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hc : Fintype.card (V ⊕ Fin l) = Fintype.card V + l - 1 + 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  simp [seedCheck, AlphaSearch.hasAlpha_eq_true_iff _ _ hc]

/-- `Nat.find` is Mathlib's executable well-founded increasing search. Its
existence argument is a proof, not a computationally extracted upper bound. -/
def seedLength (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (h : HasAlphaTail G r) : ℕ :=
  Nat.find (show ∃ l, seedCheck G r l = true from by
    obtain ⟨l, hl, ha⟩ := h
    exact ⟨l, (seedCheck_iff G r l).mpr ⟨hl, ha⟩⟩)

theorem seedLength_spec (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (h : HasAlphaTail G r) :
    0 < seedLength G r h ∧ Alpha (pendantGraph G r (seedLength G r h)) := by
  apply (seedCheck_iff G r _).mp
  unfold seedLength
  exact Nat.find_spec (p := fun l => seedCheck G r l = true) _

theorem seedLength_min (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (h : HasAlphaTail G r) {l : ℕ} (hl : 0 < l) (ha : Alpha (pendantGraph G r l)) :
    seedLength G r h ≤ l :=
  Nat.find_min' _ ((seedCheck_iff G r l).mpr ⟨hl, ha⟩)

/-- All rooted numbered graphs with at most `b` vertices, as finite Boolean tables.
Redundant encodings are harmless; every actual graph has one. -/
abbrev Code (b : ℕ) := Σ n : Fin (b + 1),
  (Fin n.val → Fin n.val → Bool) × Fin n.val

def graph {b : ℕ} (c : Code b) : SimpleGraph (Fin c.1.val) :=
  SimpleGraph.fromRel (fun x y => c.2.1 x y = true)

instance {b : ℕ} (c : Code b) : DecidableRel (graph c).Adj := by
  dsimp [graph]
  infer_instance

/-- Tree testing uses finite connectivity and the exact edge count. -/
instance treeDecidable (G : SimpleGraph V) [DecidableRel G.Adj] : Decidable G.IsTree :=
  decidable_of_iff
    (G.Connected ∧ Fintype.card G.edgeSet + 1 = Fintype.card V) (by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      simp only [Nat.card_eq_fintype_card])

/-- The mathematical termination obligation for the finite family. -/
def SeedsExist (b : ℕ) : Prop :=
  ∀ c : Code b, (graph c).IsTree → HasAlphaTail (graph c) c.2.2

/-- Non-trees contribute zero; trees contribute their first successful positive stub. -/
def codeSeed {b : ℕ} (h : SeedsExist b) (c : Code b) : ℕ :=
  if ht : (graph c).IsTree then seedLength (graph c) c.2.2 (h c ht) else 0

/-- Computable uniform finite seed bound. -/
def bound (b : ℕ) (h : SeedsExist b) : ℕ :=
  Finset.univ.sup (codeSeed h)

theorem codeSeed_le_bound {b : ℕ} (h : SeedsExist b) (c : Code b) :
    codeSeed h c ≤ bound b h := Finset.le_sup (Finset.mem_univ c)

theorem bounded_seed_for_code {b : ℕ} (h : SeedsExist b) (c : Code b)
    (ht : (graph c).IsTree) :
    ∃ l, 0 < l ∧ l ≤ bound b h ∧ Alpha (pendantGraph (graph c) c.2.2 l) := by
  refine ⟨seedLength (graph c) c.2.2 (h c ht), ?_, ?_, ?_⟩
  · exact (seedLength_spec _ _ _).1
  · simpa [codeSeed, ht] using codeSeed_le_bound h c
  · exact (seedLength_spec _ _ _).2

/-- Encode a supplied numbered graph without changing its adjacency or root. -/
def encode {b n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : Fin n) (hn : n ≤ b) : Code b :=
  ⟨⟨n, by omega⟩, (fun x y => decide (G.Adj x y)), r⟩

@[simp] theorem graph_encode {b n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (r : Fin n) (hn : n ≤ b) :
    graph (encode G r hn) = G := by
  ext x y
  simp only [graph, encode, SimpleGraph.fromRel_adj, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨h.ne, Or.inl h⟩

theorem bounded_seed_numbered {b n : ℕ} (h : SeedsExist b)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : Fin n) (hn : n ≤ b) (ht : G.IsTree) :
    ∃ l, 0 < l ∧ l ≤ bound b h ∧ Alpha (pendantGraph G r l) := by
  have hc : (graph (encode G r hn)).IsTree := by simpa using ht
  have hh := bounded_seed_for_code h (encode G r hn) hc
  rw [graph_encode] at hh
  exact hh

/-- The bound applies to actual finite graphs, keeping the old core literally
unchanged and bounding only the number of newly attached path vertices. -/
theorem bounded_seed {b : ℕ} (h : SeedsExist b) (G : SimpleGraph V) (r : V)
    (hn : Fintype.card V ≤ b) (ht : G.IsTree) :
    ∃ l, 0 < l ∧ l ≤ bound b h ∧ Alpha (pendantGraph G r l) := by
  classical
  let e := Fintype.equivFin V
  let H := G.comap e.symm
  let i : H ≃g G := SimpleGraph.Iso.comap e.symm G
  have hH : H.IsTree := i.isTree_iff.mpr ht
  obtain ⟨l, hl, hb, ha⟩ := bounded_seed_numbered h H (e r) hn hH
  refine ⟨l, hl, hb, ?_⟩
  have hi := alpha_iso_iff (pendantIso i (e r) l)
  have hh := hi.mp ha
  change Alpha (pendantGraph G (e.symm (e r)) l) at hh
  simpa only [Equiv.symm_apply_apply] using hh

/-- Search adjacent positive odd/even lengths together. -/
def pairedCheck (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (t : ℕ) : Bool :=
  seedCheck G r (2*t+1) && seedCheck G r (2*t+2)

theorem pairedCheck_exists (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (h : HasAlphaTail G r) : ∃ t, pairedCheck G r t = true := by
  obtain ⟨L, hL⟩ := h.eventually
  refine ⟨L, ?_⟩
  simp only [pairedCheck, Bool.and_eq_true, seedCheck_iff]
  exact ⟨⟨by omega, hL _ (by omega)⟩, ⟨by omega, hL _ (by omega)⟩⟩

def pairedIndex (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (h : HasAlphaTail G r) : ℕ := Nat.find (pairedCheck_exists G r h)

theorem pairedIndex_spec (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (h : HasAlphaTail G r) :
    Alpha (pendantGraph G r (2*pairedIndex G r h+1)) ∧
    Alpha (pendantGraph G r (2*pairedIndex G r h+2)) := by
  have hh := Nat.find_spec (pairedCheck_exists G r h)
  simp only [pairedCheck, Bool.and_eq_true, seedCheck_iff] at hh
  exact ⟨hh.1.2, hh.2.2⟩

/-- Largest of the two parity stubs, or zero for a non-tree code. -/
def codeParityStub {b : ℕ} (h : SeedsExist b) (c : Code b) : ℕ :=
  if ht : (graph c).IsTree then 2*pairedIndex (graph c) c.2.2 (h c ht)+2 else 0

/-- Bounds the order of each parity-adjusted seed, uniformly over all rooted
cores of order at most `b`, with no dependence on the number of components. -/
def seedOrderBound (b : ℕ) (h : SeedsExist b) : ℕ :=
  b + Finset.univ.sup (codeParityStub h)

theorem le_seedOrderBound (b : ℕ) (h : SeedsExist b) : b ≤ seedOrderBound b h :=
  Nat.le_add_right _ _

theorem bounded_parity_for_code {b : ℕ} (h : SeedsExist b) (c : Code b)
    (ht : (graph c).IsTree) :
    ∃ t, c.1.val + (2*t+2) ≤ seedOrderBound b h ∧
      Alpha (pendantGraph (graph c) c.2.2 (2*t+1)) ∧
      Alpha (pendantGraph (graph c) c.2.2 (2*t+2)) := by
  refine ⟨pairedIndex (graph c) c.2.2 (h c ht), ?_, pairedIndex_spec _ _ _⟩
  have hh : codeParityStub h c ≤ Finset.univ.sup (codeParityStub h) :=
    Finset.le_sup (Finset.mem_univ c)
  simp only [codeParityStub, dif_pos ht] at hh
  have hn := c.1.isLt
  unfold seedOrderBound
  omega

theorem bounded_parity_numbered {b n : ℕ} (h : SeedsExist b)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : Fin n) (hn : n ≤ b) (ht : G.IsTree) :
    ∃ t, n + (2*t+2) ≤ seedOrderBound b h ∧
      Alpha (pendantGraph G r (2*t+1)) ∧ Alpha (pendantGraph G r (2*t+2)) := by
  have hc : (graph (encode G r hn)).IsTree := by simpa using ht
  have hh := bounded_parity_for_code h (encode G r hn) hc
  rw [graph_encode] at hh
  exact hh

/-- Both stub parities are available below a single computable order bound;
all old core vertices and edges are retained in the literal pendant graph. -/
theorem bounded_parity {b : ℕ} (h : SeedsExist b) (G : SimpleGraph V) (r : V)
    (hn : Fintype.card V ≤ b) (ht : G.IsTree) :
    ∃ t, Fintype.card V + (2*t+2) ≤ seedOrderBound b h ∧
      Alpha (pendantGraph G r (2*t+1)) ∧ Alpha (pendantGraph G r (2*t+2)) := by
  classical
  let e := Fintype.equivFin V
  let H := G.comap e.symm
  let i : H ≃g G := SimpleGraph.Iso.comap e.symm G
  have hH : H.IsTree := i.isTree_iff.mpr ht
  obtain ⟨t, hb, ha, ha'⟩ := bounded_parity_numbered h H (e r) hn hH
  refine ⟨t, hb, ?_, ?_⟩
  · have hh := (alpha_iso_iff (pendantIso i (e r) (2*t+1))).mp ha
    change Alpha (pendantGraph G (e.symm (e r)) (2*t+1)) at hh
    simpa only [Equiv.symm_apply_apply] using hh
  · have hh := (alpha_iso_iff (pendantIso i (e r) (2*t+2))).mp ha'
    change Alpha (pendantGraph G (e.symm (e r)) (2*t+2)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

end UniformTailSeed
end ExactPath
