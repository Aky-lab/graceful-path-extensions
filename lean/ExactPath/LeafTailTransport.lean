import ExactPath.LeafTailBridge
import ExactPath.TailGraph

/-! Explicit vertex transport: a leaf-plus-tail operation on an existing
pendant extension adds one core leaf and concatenates the two tail segments. -/
namespace ExactPath

universe u
variable {V : Type u}

/-- Send old tail positions first and reverse the new surviving tail behind them.
New position zero is the new core leaf. -/
def leafTailVertexEquiv (V : Type u) (L p : ℕ) :
    ((V ⊕ Fin L) ⊕ Fin (2*p+1)) ≃ ((V ⊕ Fin 1) ⊕ Fin (L+2*p)) where
  toFun v := match v with
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr i) => .inr ⟨i.val, by have := i.isLt; omega⟩
    | .inr j => if h : j.val=0 then .inl (.inr ⟨0, by omega⟩)
      else .inr ⟨L+2*p-j.val, by have := j.isLt; omega⟩
  invFun v := match v with
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr _) => .inr ⟨0, by omega⟩
    | .inr i => if h : i.val<L then .inl (.inr ⟨i.val,h⟩)
      else .inr ⟨L+2*p-i.val, by have := i.isLt; omega⟩
  left_inv v := by
    cases v with
    | inl v =>
      cases v with
      | inl a => rfl
      | inr i => simp [i.isLt]
    | inr j =>
      dsimp
      split_ifs with hj
      · apply congrArg Sum.inr
        apply Fin.ext
        exact hj.symm
      · have hjb := j.isLt
        have h : ¬ L+2*p-j.val<L := by omega
        simp only [dif_neg h]
        apply congrArg Sum.inr
        apply Fin.ext
        dsimp
        omega
  right_inv v := by
    cases v with
    | inl v =>
      cases v with
      | inl a => rfl
      | inr i =>
        simp only [dite_true]
        congr 2
        exact Subsingleton.elim _ _
    | inr i =>
      dsimp
      split_ifs with hi
      · rfl
      · have hib := i.isLt
        have h : L+2*p-i.val≠0 := by omega
        simp only [dif_neg h]
        apply congrArg Sum.inr
        apply Fin.ext
        dsimp
        omega

@[simp] theorem leafTailVertexEquiv_oldCore (L p : ℕ) (a : V) :
    leafTailVertexEquiv V L p (.inl (.inl a)) = .inl (.inl a) := rfl

@[simp] theorem leafTailVertexEquiv_oldTail (L p : ℕ) (i : Fin L) :
    leafTailVertexEquiv V L p (.inl (.inr i)) =
      .inr ⟨i.val, by have := i.isLt; omega⟩ := rfl

@[simp] theorem leafTailVertexEquiv_newLeaf (L p : ℕ) :
    leafTailVertexEquiv V L p (.inr (leafTailZero p)) =
      .inl (.inr ⟨0, by omega⟩) := by simp [leafTailVertexEquiv, leafTailZero]

@[simp] theorem leafTailVertexEquiv_newTail (L p : ℕ) (j : Fin (2*p+1))
    (hj : j.val≠0) :
    leafTailVertexEquiv V L p (.inr j) =
      .inr ⟨L+2*p-j.val, by have := j.isLt; omega⟩ := by
  simp only [leafTailVertexEquiv, Equiv.coe_fn_mk, dif_neg hj]

@[simp] theorem leafTailVertexEquiv_tip (L p : ℕ) (hp : 0<p) :
    leafTailVertexEquiv V L p (.inr (leafTailOne p hp)) =
      .inr ⟨L+2*p-1, by omega⟩ := by
  simp [leafTailVertexEquiv, leafTailOne]

/-- The leaf-plus-tail operation on a pendant path is exactly a pendant path
of the enlarged core, with the old tail followed by the reversed new tail. -/
def leafTailPendantIso (G : SimpleGraph V) (root u : V) (L p : ℕ)
    (hL : 0<L) (hp : 0<p) :
    leafTailGraph (pendantGraph G root L) (.inl u) (pendantTip L hL) p hp ≃g
      pendantGraph (bridgeGraph G (SimpleGraph.pathGraph 1) u ⟨0, by omega⟩)
        (.inl root) (L+2*p) where
  toEquiv := leafTailVertexEquiv V L p
  map_rel_iff' := by
    intro a b
    rcases a with (a | i) | j <;> rcases b with (b | k) | l
    all_goals simp only [leafTailVertexEquiv, Equiv.coe_fn_mk]
    all_goals try split_ifs
    all_goals simp only [leafTailGraph_adj_inl, leafTailGraph_adj_cross,
      leafTailGraph_adj_cross_rev, leafTailGraph_adj_inr, pendantGraph_adj_inl,
      pendantGraph_adj_cross, pendantGraph_adj_cross_rev, pendantGraph_adj_inr,
      bridgeGraph_adj_inl, bridgeGraph_adj_inr, bridgeGraph_adj_cross,
      bridgeGraph_adj_cross', pendantTip, pathLast, leafTailZero,
      leafTailLast, SimpleGraph.pathGraph_adj, Fin.ext_iff, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, Sum.inr_ne_inl, false_and, or_false, false_or, and_true]
    all_goals try have hi_bound := i.isLt
    all_goals try have hj_bound := j.isLt
    all_goals try have hk_bound := k.isLt
    all_goals try have hl_bound := l.isLt
    all_goals try simp_all only [and_true, and_false]
    all_goals try omega
    all_goals simp only [iff_false, false_iff]
    all_goals rintro ⟨ha, hb⟩
    all_goals omega

end ExactPath
