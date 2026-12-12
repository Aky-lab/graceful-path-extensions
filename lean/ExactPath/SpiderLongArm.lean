import ExactPath.BlockJoin
import ExactPath.PathZeroEven

/-! # Long even-arm attachment preserving a prescribed zero

This is the even case of Panpa--Imnang--Wasuanankul, Theorem 3.1
(https://doi.org/10.1155/jama/5826777), proved by the actual block maps.
The path order counts NEW vertices, hence also the length of the added arm.
The library cut is the low-band cardinality; the paper's index is cut - 1.
-/
namespace ExactPath
universe u v
namespace SpiderLongArm
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
  {n m : ℕ}

/-- Insert a graceful component into an alpha gap, joining its translated
mark to the outer zero at the unique missing length. -/
noncomputable def lowZeroGracefulJoin (f : GracefulLabeling G n) (g : AlphaLabeling H m)
    (r : V) (w : W) (hw : (g.label w).val=0) (hc : 0<g.cut)
    (hr : g.cut+(f.label r).val=n+1) :
    GracefulLabeling (bridgeGraph G H r w) (n+m+1) where
  label := blockLabel f g
  colors := blockColors f g r w
  edge_length e := by
    obtain ⟨tag,rfl⟩ := (bridgeEdge_bijective G H r w).2 e
    rw [blockColors_bridgeEdge]
    cases tag with
    | inl e => exact block_inner_length f g e
    | inr e =>
      cases e with
      | none =>
        change Nat.dist (g.cut+(f.label r).val)
          (if (g.label w).val<g.cut then (g.label w).val else
            (g.label w).val+(n+1))=n+1
        rw [hw, if_pos hc, hr]
        simp [Nat.dist]
      | some e =>
        change edgeLength (fun x => (blockLabel f g x).val)
          (e.val.map Sum.inr)=((g.colors e).val+(n+1))+1
        rw [block_outer_length]
        omega

/-- The same gap insertion is alpha when the inner mark is in its high band. -/
noncomputable def lowZeroJoin (f : AlphaLabeling G n) (g : AlphaLabeling H m)
    (r : V) (w : W) (hw : (g.label w).val=0) (hc : 0<g.cut)
    (hr : g.cut+(f.label r).val=n+1) (hhigh : f.cut≤(f.label r).val) :
    AlphaLabeling (bridgeGraph G H r w) (n+m+1) where
  toGracefulLabeling := lowZeroGracefulJoin f.toGracefulLabeling g r w hw hc hr
  cut := g.cut+f.cut
  cut_le := by have := g.cut_le; have := f.cut_le; omega
  cross x y h := by
    change ((blockLabel f.toGracefulLabeling g x).val<g.cut+f.cut ∧
        g.cut+f.cut≤(blockLabel f.toGracefulLabeling g y).val) ∨
      ((blockLabel f.toGracefulLabeling g y).val<g.cut+f.cut ∧
        g.cut+f.cut≤(blockLabel f.toGracefulLabeling g x).val)
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hh := f.cross ((bridgeGraph_adj_inl ..).mp h)
        simp only [blockLabel_inl]
        omega
      | inr y =>
        rcases (bridgeGraph_adj_cross ..).mp h with ⟨rfl,rfl⟩
        simp only [blockLabel_inl,blockLabel_inr,hw,if_pos hc]
        right; omega
    | inr x =>
      cases y with
      | inl y =>
        rcases (bridgeGraph_adj_cross' ..).mp h with ⟨rfl,rfl⟩
        simp only [blockLabel_inl,blockLabel_inr,hw,if_pos hc]
        left; omega
      | inr y =>
        have hh := g.cross ((bridgeGraph_adj_inr ..).mp h)
        have hf := f.cut_le
        simp only [blockLabel_inr]
        rcases hh with hh | hh
        · rw [if_pos hh.1,if_neg (not_lt.mpr hh.2)]; left; omega
        · rw [if_neg (not_lt.mpr hh.2),if_pos hh.1]; right; omega

@[simp] theorem lowZeroJoin_zero (f : AlphaLabeling G n) (g : AlphaLabeling H m)
    (r : V) (w : W) (hw : (g.label w).val=0) (hc : 0<g.cut)
    (hr : g.cut+(f.label r).val=n+1) (hhigh : f.cut≤(f.label r).val) :
    ((lowZeroJoin f g r w hw hc hr hhigh).label (.inr w)).val=0 := by
  change (blockLabel f.toGracefulLabeling g (.inr w)).val=0
  simp [hw,hc]

/-- Attach a path of `2*k` new vertices to the zero mark, preserving alpha
and that same zero. The inequality is exactly `2*k > 2*(cut-1)` for positive cut.
No odd-order endpoint exceptions are involved. -/
theorem exists_even_attachment (g : AlphaLabeling H m) (w : W)
    (hw : (g.label w).val=0) (hc : 0<g.cut) (k : ℕ) (hk : g.cut≤k) :
    ∃ f : AlphaLabeling
      (bridgeGraph (SimpleGraph.pathGraph (2*k)) H
        (pathFirst (by omega)) w) (2*k-1+m+1),
      f.cut=g.cut+k ∧ (f.label (.inr w)).val=0 := by
  obtain ⟨f,hcut,hfirst,_⟩ := exists_even_alpha_labeling_path k (g.cut-1) (by omega)
  let F := f.complement
  have hFcut : F.cut=k := by
    change 2*k-1+1-f.cut=k
    rw [hcut]; omega
  have hFfirst : (F.label (pathFirst (by omega))).val=2*k-g.cut := by
    change (Fin.revPerm (f.label _)).val=_
    rw [rev_value,hfirst]
    omega
  have hr : g.cut+(F.label (pathFirst (by omega))).val=2*k-1+1 := by
    rw [hFfirst]; omega
  have hh : F.cut≤(F.label (pathFirst (by omega))).val := by
    rw [hFcut,hFfirst]; omega
  refine ⟨lowZeroJoin F g _ w hw hc hr hh,?_,?_⟩
  · change g.cut+F.cut=g.cut+k; rw [hFcut]
  · exact lowZeroJoin_zero F g _ w hw hc hr hh

end SpiderLongArm
end ExactPath
