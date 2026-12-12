import ExactPath.SpiderAmalgamationGraph
import ExactPath.BandInversion
import Mathlib.Logic.Equiv.Fin.Basic

namespace ExactPath.SpiderAmalgamation
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} {n m : ℕ}

def rawRank (g : AlphaLabeling G n) (f : GracefulLabeling H m) (w : W) :
    Vertex V W w → ℕ
  | .inl x => if (g.label x).val<g.cut then (g.label x).val else (g.label x).val+m
  | .inr y => g.cut-1+(f.label y.val).val

 theorem rawRank_bound (g : AlphaLabeling G n) (f : GracefulLabeling H m)
    (w : W) (z : Vertex V W w) : rawRank g f w z<n+m+1 := by
  have hc := g.cut_le
  cases z with
  | inl x => have := (g.label x).isLt; simp only [rawRank]; split <;> omega
  | inr y => have := (f.label y.val).isLt; simp only [rawRank]; omega

 theorem right_positive (f : GracefulLabeling H m) (w : W)
    (hw : (f.label w).val=0) (y : {y:W // y≠w}) : 0<(f.label y.val).val := by
  by_contra h
  have he : (f.label y.val).val=(f.label w).val := by omega
  exact y.property (f.label_injective he)

 theorem rawRank_injective (g : AlphaLabeling G n) (f : GracefulLabeling H m)
    (w : W) (hw : (f.label w).val=0) (hc : 0<g.cut) :
    Function.Injective (rawRank g f w) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      apply congrArg Sum.inl
      apply g.label_injective
      change (g.label x).val=(g.label y).val
      simp only [rawRank] at h
      split_ifs at h <;> omega
    | inr y =>
      have hy := right_positive f w hw y
      have hb := (f.label y.val).isLt
      simp only [rawRank] at h
      split_ifs at h <;> omega
  | inr x =>
    cases y with
    | inl y =>
      have hx := right_positive f w hw x
      have hb := (f.label x.val).isLt
      simp only [rawRank] at h
      split_ifs at h <;> omega
    | inr y =>
      apply congrArg Sum.inr
      apply Subtype.ext
      apply f.label_injective
      change (f.label x.val).val=(f.label y.val).val
      simp only [rawRank] at h
      omega

 theorem rawRank_surjective (g : AlphaLabeling G n) (f : GracefulLabeling H m)
    (w : W) (hw : (f.label w).val=0) (hc : 0<g.cut) :
    ∀ k, k<n+m+1 → ∃ z : Vertex V W w, rawRank g f w z=k := by
  intro k hk
  have hcut := g.cut_le
  by_cases hl : k<g.cut
  · let x := g.label.symm ⟨k,by omega⟩
    refine ⟨.inl x,?_⟩
    simp [rawRank,x,hl]
  · by_cases hm : k<g.cut+m
    · let q : Fin (m+1) := ⟨k-(g.cut-1),by omega⟩
      let y := f.label.symm q
      have hy : y≠w := by
        intro heq
        have hh : (f.label y).val=q.val := by simp [y]
        rw [heq,hw] at hh
        dsimp [q] at hh
        omega
      refine ⟨.inr ⟨y,hy⟩,?_⟩
      simp only [rawRank,y,Equiv.apply_symm_apply]
      dsimp [q]
      omega
    · let q : Fin (n+1) := ⟨k-m,by omega⟩
      let x := g.label.symm q
      refine ⟨.inl x,?_⟩
      simp only [rawRank,x,Equiv.apply_symm_apply]
      dsimp [q]
      rw [if_neg (by omega)]
      omega

noncomputable def rankEquiv (g : AlphaLabeling G n) (f : GracefulLabeling H m)
    (w : W) (hw : (f.label w).val=0) (hc : 0<g.cut) :
    Vertex V W w ≃ Fin (n+m+1) :=
  Equiv.ofBijective (fun z => ⟨rawRank g f w z,rawRank_bound g f w z⟩)
    ⟨fun _ _ h => rawRank_injective g f w hw hc (congrArg Fin.val h),by
      intro k
      obtain ⟨z,hz⟩ := rawRank_surjective g f w hw hc k.val k.isLt
      exact ⟨z,Fin.ext hz⟩⟩

 theorem rawRank_right (g : AlphaLabeling G n) (f : GracefulLabeling H m)
    (r : V) (w : W) (hw : (f.label w).val=0) (hc : 0<g.cut)
    (hr : (g.label r).val=g.cut-1) (y : W) :
    rawRank g f w (right r w y)=g.cut-1+(f.label y).val := by
  classical
  by_cases h : y=w
  · subst y
    simp [right_mark,rawRank,hw,hr,show g.cut-1<g.cut by omega]
  · simp [right,h,rawRank]

noncomputable def colors (g : AlphaLabeling G n) (f : GracefulLabeling H m)
    (r : V) (w : W) : (graph G H r w).edgeSet ≃ Fin (n+m) :=
  (edgeEquiv G H r w).symm.trans
    ((g.colors.sumCongr f.colors).trans
      ((Equiv.sumComm _ _).trans
        (finSumFinEquiv.trans (finCongr (Nat.add_comm m n)))))

@[simp] theorem colors_left (g : AlphaLabeling G n) (f : GracefulLabeling H m)
    (r : V) (w : W) (e : G.edgeSet) :
    (colors g f r w (edge G H r w (.inl e))).val=m+(g.colors e).val := by
  unfold colors
  simp only [Equiv.trans_apply]
  rw [show edge G H r w (.inl e)=edgeEquiv G H r w (.inl e) from rfl,
    Equiv.symm_apply_apply]
  rfl

@[simp] theorem colors_right (g : AlphaLabeling G n) (f : GracefulLabeling H m)
    (r : V) (w : W) (e : H.edgeSet) :
    (colors g f r w (edge G H r w (.inr e))).val=(f.colors e).val := by
  unfold colors
  simp only [Equiv.trans_apply]
  rw [show edge G H r w (.inr e)=edgeEquiv G H r w (.inr e) from rfl,
    Equiv.symm_apply_apply]
  rfl

/-- Amalgamate a low-band maximum and an ordinary zero, with literal
vertex and edge bijections and disjoint intervals of edge lengths. -/
noncomputable def labeling (g : AlphaLabeling G n) (f : GracefulLabeling H m)
    (r : V) (w : W) (hw : (f.label w).val=0) (hc : 0<g.cut)
    (hr : (g.label r).val=g.cut-1) : GracefulLabeling (graph G H r w) (n+m) where
  label := rankEquiv g f w hw hc
  colors := colors g f r w
  edge_length e := by
    obtain ⟨e,rfl⟩ := (edgeEquiv G H r w).surjective e
    cases e with
    | inl e =>
      rw [show edgeEquiv G H r w (.inl e)=edge G H r w (.inl e) from rfl,colors_left]
      rcases e with ⟨e,he⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hxy : G.Adj x y := he
        have hold := g.edge_length ⟨s(x,y),he⟩
        simp only [edgeLength_mk] at hold
        change Nat.dist (rawRank g f w (.inl x)) (rawRank g f w (.inl y))=_
        simp only [rawRank,Nat.dist] at *
        rcases g.cross hxy with hh | hh <;> split_ifs <;> omega
    | inr e =>
      rw [show edgeEquiv G H r w (.inr e)=edge G H r w (.inr e) from rfl,colors_right]
      rcases e with ⟨e,he⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hold := f.edge_length ⟨s(x,y),he⟩
        change Nat.dist (rawRank g f w (right r w x))
          (rawRank g f w (right r w y))=_
        rw [rawRank_right g f r w hw hc hr,rawRank_right g f r w hw hc hr]
        simp only [edgeLength_mk,Nat.dist] at hold ⊢
        omega

/-- The ordinary zero/zero amalgamation. The output hub rank is `cut-1`,
not in general zero; this matches the source construction exactly. -/
noncomputable def zeroLabeling (g : AlphaLabeling G n) (f : GracefulLabeling H m)
    (r : V) (w : W) (hg : (g.label r).val=0) (hf : (f.label w).val=0)
    (hc : 0<g.cut) : GracefulLabeling (graph G H r w) (n+m) :=
  labeling g.invertBands f r w hf hc (by simp [hg,hc])

 theorem zeroLabeling_hub (g : AlphaLabeling G n) (f : GracefulLabeling H m)
    (r : V) (w : W) (hg : (g.label r).val=0) (hf : (f.label w).val=0)
    (hc : 0<g.cut) :
    ((zeroLabeling g f r w hg hf hc).label (.inl r)).val=g.cut-1 := by
  change rawRank g.invertBands f w (.inl r)=g.cut-1
  simp [rawRank,hg,hc,show g.cut-1<g.cut by omega]

end ExactPath.SpiderAmalgamation
