import ExactPath.TipGapFiniteGraph

namespace ExactPath.TipGap.Finite
universe u v

/-- A computable rooted graph invariant. Excluding the incoming vertex makes
this a finite nonbacktracking recursion. Only invariance, not universal
injectivity of this numerical invariant, is needed for the certificate. -/
def branchHash {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → Option V → V → ℕ
  | 0,_,_ => 1
  | d+1,parent,v => 1 + ∑ w : V,
      if G.Adj v w ∧ some w ≠ parent then (branchHash G d (some v) w + 1)^2 else 0

theorem branchHash_iso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (d : ℕ) :
    ∀ parent v, branchHash G d parent v = branchHash H d (parent.map e) (e v) := by
  induction d with
  | zero => intro _ _; rfl
  | succ d ih =>
    intro parent v
    simp only [branchHash]
    congr 1
    apply Fintype.sum_equiv e.toEquiv
    intro w
    have hp : some (e w) ≠ parent.map e ↔ some w ≠ parent := by
      cases parent <;> simp [e.injective.eq_iff]
    change (if G.Adj v w ∧ some w ≠ parent then (branchHash G d (some v) w + 1)^2 else 0) =
      (if H.Adj (e v) (e w) ∧ some (e w) ≠ parent.map e then
        (branchHash H d (some (e v)) (e w) + 1)^2 else 0)
    by_cases h : G.Adj v w ∧ some w ≠ parent
    · have hh : H.Adj (e v) (e w) ∧ some (e w) ≠ parent.map e :=
        ⟨e.map_rel_iff.mpr h.1,hp.mpr h.2⟩
      rw [if_pos h,if_pos hh,ih (some v) w]
      rfl
    · have hh : ¬(H.Adj (e v) (e w) ∧ some (e w) ≠ parent.map e) :=
        fun hh => h ⟨e.map_rel_iff.mp hh.1,hp.mp hh.2⟩
      rw [if_neg h,if_neg hh]

def rootedHash {n : ℕ} (p : ParentCode n) : ℕ := branchHash (codeGraph p) 9 none 0

theorem rootedHash_iso {n : ℕ} {p q : ParentCode n}
    (e : codeGraph p ≃g codeGraph q) (he : e 0=0) : rootedHash p=rootedHash q := by
  simpa only [rootedHash,Option.map_none,he] using branchHash_iso e 9 none 0

end ExactPath.TipGap.Finite
