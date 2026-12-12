import ExactPath.BlockJoinGraph
import ExactPath.Transform

namespace ExactPath

/-- Insert a complete inner interval of size `n+1` immediately below outer rank `p`. -/
def blockRank {n m : ℕ} (p : ℕ) (hp : p ≤ m + 1) :
    Fin (n + 1) ⊕ Fin (m + 1) → Fin (n + m + 1 + 1)
  | .inl i => ⟨p + i.val, by have := i.isLt; omega⟩
  | .inr j => ⟨if j.val < p then j.val else j.val + (n+1), by
      have := j.isLt
      split <;> omega⟩

 theorem blockRank_bijective {n m : ℕ} (p : ℕ) (hp : p ≤ m + 1) :
    Function.Bijective (@blockRank n m p hp) := by
  constructor
  · intro a b hab
    have h := congrArg Fin.val hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        apply congrArg Sum.inl
        apply Fin.ext
        simpa [blockRank] using h
      | inr b =>
        have := a.isLt
        dsimp [blockRank] at h
        split at h <;> omega
    | inr a =>
      cases b with
      | inl b =>
        have := b.isLt
        dsimp [blockRank] at h
        split at h <;> omega
      | inr b =>
        apply congrArg Sum.inr
        apply Fin.ext
        dsimp [blockRank] at h
        split at h <;> split at h <;> omega
  · intro k
    by_cases h0 : k.val < p
    · refine ⟨.inr ⟨k.val, by omega⟩, ?_⟩
      apply Fin.ext
      simp [blockRank, h0]
    · by_cases h1 : k.val < p + (n+1)
      · refine ⟨.inl ⟨k.val-p, by omega⟩, ?_⟩
        apply Fin.ext
        dsimp [blockRank]
        omega
      · refine ⟨.inr ⟨k.val-(n+1), by have := k.isLt; omega⟩, ?_⟩
        apply Fin.ext
        dsimp [blockRank]
        split <;> omega

noncomputable def blockRankEquiv {n m : ℕ} (p : ℕ) (hp : p ≤ m+1) :
    Fin (n+1) ⊕ Fin (m+1) ≃ Fin (n+m+1+1) :=
  Equiv.ofBijective _ (blockRank_bijective p hp)

/-- Inner colors stay fixed, the bridge receives `n`, and outer colors rise by `n+1`. -/
def blockColor {n m : ℕ} : Fin n ⊕ Option (Fin m) → Fin (n+m+1)
  | .inl i => ⟨i.val, by have := i.isLt; omega⟩
  | .inr none => ⟨n, by omega⟩
  | .inr (some j) => ⟨j.val+(n+1), by have := j.isLt; omega⟩

 theorem blockColor_bijective {n m : ℕ} : Function.Bijective (@blockColor n m) := by
  constructor
  · intro a b hab
    have h := congrArg Fin.val hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Fin.ext h)
      | inr b => cases b <;> simp only [blockColor] at h <;> have := a.isLt <;> omega
    | inr a =>
      cases b with
      | inl b => cases a <;> simp only [blockColor] at h <;> have := b.isLt <;> omega
      | inr b =>
        cases a with
        | none =>
          cases b with
          | none => rfl
          | some b => dsimp [blockColor] at h; omega
        | some a =>
          cases b with
          | none => simp [blockColor] at h; omega
          | some b =>
            apply congrArg (fun x => Sum.inr (some x))
            apply Fin.ext
            simpa [blockColor] using h
  · intro k
    by_cases h0 : k.val < n
    · exact ⟨.inl ⟨k.val, h0⟩, Fin.ext rfl⟩
    · by_cases h1 : k.val = n
      · exact ⟨.inr none, Fin.ext h1.symm⟩
      · refine ⟨.inr (some ⟨k.val-(n+1), by have := k.isLt; omega⟩), ?_⟩
        apply Fin.ext
        dsimp [blockColor]
        omega

noncomputable def blockColorEquiv {n m : ℕ} : Fin n ⊕ Option (Fin m) ≃ Fin (n+m+1) :=
  Equiv.ofBijective _ blockColor_bijective

universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} {n m : ℕ}

/-- Insert the first graceful graph at any cut in the second graph's vertex palette.
This definition requires no alpha hypothesis and permits both exterior cuts. -/
noncomputable def intervalLabel (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (p : ℕ) (hp : p ≤ m+1) : V ⊕ W ≃ Fin (n+m+1+1) :=
  (f.label.sumCongr g.label).trans (blockRankEquiv p hp)

@[simp] theorem intervalLabel_inl (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (p : ℕ) (hp : p ≤ m+1) (x : V) :
    (intervalLabel f g p hp (.inl x)).val = p + (f.label x).val := rfl

@[simp] theorem intervalLabel_inr (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (p : ℕ) (hp : p ≤ m+1) (y : W) :
    (intervalLabel f g p hp (.inr y)).val =
      if (g.label y).val < p then (g.label y).val else (g.label y).val+(n+1) := rfl

/-- An unordered edge crosses a cut exactly when its endpoint labels lie on opposite sides. -/
def edgeCrossesGap {U : Type*} (f : U → ℕ) (p : ℕ) : Sym2 U → Prop :=
  Sym2.lift ⟨fun x y => (f x < p ∧ p ≤ f y) ∨ (f y < p ∧ p ≤ f x),
    fun _ _ => propext or_comm⟩

@[simp] theorem edgeCrossesGap_mk {U : Type*} (f : U → ℕ) (p : ℕ) (x y : U) :
    edgeCrossesGap f p s(x,y) ↔ (f x < p ∧ p ≤ f y) ∨ (f y < p ∧ p ≤ f x) := Iff.rfl

open scoped Classical in
/-- Literal change in each outer edge length at an arbitrary cut. -/
theorem interval_outer_length (f : GracefulLabeling G n) (g : GracefulLabeling H m)
    (p : ℕ) (hp : p ≤ m+1) (e : H.edgeSet) :
    edgeLength (fun x => (intervalLabel f g p hp x).val) (e.val.map Sum.inr) =
      (g.colors e).val+1 +
        (if edgeCrossesGap (fun x => (g.label x).val) p e.val then n+1 else 0) := by
  classical
  rw [edgeLength_map]
  have ht : edgeLength (fun y => (intervalLabel f g p hp (.inr y)).val) e.val =
      edgeLength (fun y => (g.label y).val) e.val +
        (if edgeCrossesGap (fun x => (g.label x).val) p e.val then n+1 else 0) := by
    induction e.val using Sym2.inductionOn with
    | _ x y =>
      simp only [edgeLength_mk, intervalLabel_inr, edgeCrossesGap_mk, Nat.dist]
      split_ifs <;> omega
  change edgeLength (fun y => (intervalLabel f g p hp (.inr y)).val) e.val = _
  rw [ht, g.edge_length]

/-- The literal, fully specified vertex numbering for the all-crossing block join. -/
noncomputable def blockLabel (f : GracefulLabeling G n) (g : AlphaLabeling H m) :
    V ⊕ W ≃ Fin (n+m+1+1) :=
  intervalLabel f g.toGracefulLabeling g.cut g.cut_le

@[simp] theorem blockLabel_inl (f : GracefulLabeling G n) (g : AlphaLabeling H m) (x : V) :
    (blockLabel f g (.inl x)).val = g.cut + (f.label x).val := rfl

@[simp] theorem blockLabel_inr (f : GracefulLabeling G n) (g : AlphaLabeling H m) (y : W) :
    (blockLabel f g (.inr y)).val =
      if (g.label y).val < g.cut then (g.label y).val else (g.label y).val+(n+1) := rfl

/-- The literal edge numbering for the block join. -/
noncomputable def blockColors (f : GracefulLabeling G n) (g : AlphaLabeling H m)
    (r : V) (w : W) : (bridgeGraph G H r w).edgeSet ≃ Fin (n+m+1) :=
  (bridgeEdgeEquiv G H r w).symm.trans
    ((f.colors.sumCongr (Equiv.optionCongr g.colors)).trans blockColorEquiv)

@[simp] theorem blockColors_bridgeEdge (f : GracefulLabeling G n) (g : AlphaLabeling H m)
    (r : V) (w : W) (e : G.edgeSet ⊕ Option H.edgeSet) :
    blockColors f g r w (bridgeEdge G H r w e) =
      blockColor ((f.colors.sumCongr (Equiv.optionCongr g.colors)) e) := by
  change blockColor ((f.colors.sumCongr (Equiv.optionCongr g.colors))
    ((bridgeEdgeEquiv G H r w).symm ((bridgeEdgeEquiv G H r w) e))) = _
  rw [Equiv.symm_apply_apply]

 theorem block_inner_length (f : GracefulLabeling G n) (g : AlphaLabeling H m)
    (e : G.edgeSet) :
    edgeLength (fun x => (blockLabel f g x).val) (e.val.map Sum.inl) = (f.colors e).val+1 := by
  rw [edgeLength_map]
  have ht : edgeLength (fun x => g.cut + (f.label x).val) e.val =
      edgeLength (fun x => (f.label x).val) e.val := by
    induction e.val using Sym2.inductionOn with
    | _ x y => simp only [edgeLength_mk, Nat.dist]; omega
  exact ht.trans (f.edge_length e)

 theorem block_outer_length (f : GracefulLabeling G n) (g : AlphaLabeling H m)
    (e : H.edgeSet) :
    edgeLength (fun x => (blockLabel f g x).val) (e.val.map Sum.inr) =
      (g.colors e).val+1+(n+1) := by
  rw [edgeLength_map]
  have ht : edgeLength (fun y => (blockLabel f g (.inr y)).val) e.val =
      edgeLength (fun y => (g.label y).val) e.val + (n+1) := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : H.Adj x y := he
      rcases g.cross hxy with h | h
      · simp [edgeLength_mk, blockLabel_inr, h.1, not_lt.mpr h.2, Nat.dist]
        omega
      · simp [edgeLength_mk, blockLabel_inr, h.1, not_lt.mpr h.2, Nat.dist]
        omega
  change edgeLength (fun y => (blockLabel f g (.inr y)).val) e.val = _
  rw [ht, g.edge_length]

/-- Exact block joining. The hypotheses explicitly identify the selected outer high rank. -/
noncomputable def GracefulLabeling.blockJoin (f : GracefulLabeling G n)
    (g : AlphaLabeling H m) (r : V) (w : W)
    (hmark : (g.label w).val = g.cut + (f.label r).val) :
    GracefulLabeling (bridgeGraph G H r w) (n+m+1) where
  label := blockLabel f g
  colors := blockColors f g r w
  edge_length e := by
    obtain ⟨tag, rfl⟩ := bridgeEdge_bijective G H r w |>.2 e
    rw [blockColors_bridgeEdge]
    cases tag with
    | inl e => exact block_inner_length f g e
    | inr e =>
      cases e with
      | none =>
        change Nat.dist (g.cut+(f.label r).val)
          (if (g.label w).val < g.cut then (g.label w).val else (g.label w).val+(n+1)) = n+1
        have hhigh : ¬(g.label w).val < g.cut := by omega
        rw [if_neg hhigh]
        simp only [Nat.dist]
        omega
      | some e =>
        change edgeLength (fun x => (blockLabel f g x).val) (e.val.map Sum.inr) =
          ((g.colors e).val+(n+1))+1
        rw [block_outer_length]
        omega

/-- The low bands unite when the inner mark is on its low side. -/
noncomputable def AlphaLabeling.blockJoin (f : AlphaLabeling G n)
    (g : AlphaLabeling H m) (r : V) (w : W)
    (hmark : (g.label w).val = g.cut + (f.label r).val)
    (hlow : (f.label r).val < f.cut) :
    AlphaLabeling (bridgeGraph G H r w) (n+m+1) where
  toGracefulLabeling := f.toGracefulLabeling.blockJoin g r w hmark
  cut := g.cut + f.cut
  cut_le := by have := f.cut_le; have := g.cut_le; omega
  cross x y h := by
    change ((blockLabel f.toGracefulLabeling g x).val < g.cut + f.cut ∧
        g.cut + f.cut ≤ (blockLabel f.toGracefulLabeling g y).val) ∨
      ((blockLabel f.toGracefulLabeling g y).val < g.cut + f.cut ∧
        g.cut + f.cut ≤ (blockLabel f.toGracefulLabeling g x).val)
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hxy : G.Adj x y := (bridgeGraph_adj_inl ..).mp h
        simp only [blockLabel_inl]
        rcases f.cross hxy with hxy | hyx
        · left; omega
        · right; omega
      | inr y =>
        rcases (bridgeGraph_adj_cross ..).mp h with ⟨rfl, rfl⟩
        simp only [blockLabel_inl, blockLabel_inr]
        have := f.cut_le
        left
        split <;> omega
    | inr x =>
      cases y with
      | inl y =>
        rcases (bridgeGraph_adj_cross' ..).mp h with ⟨rfl, rfl⟩
        simp only [blockLabel_inl, blockLabel_inr]
        have := f.cut_le
        right
        split <;> omega
      | inr y =>
        have hxy : H.Adj x y := (bridgeGraph_adj_inr ..).mp h
        simp only [blockLabel_inr]
        have := f.cut_le
        rcases g.cross hxy with hxy | hyx
        · left
          rw [if_pos hxy.1, if_neg (not_lt.mpr hxy.2)]
          omega
        · right
          rw [if_neg (not_lt.mpr hyx.2), if_pos hyx.1]
          omega

end ExactPath
