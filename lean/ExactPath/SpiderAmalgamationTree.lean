import ExactPath.SpiderAmalgamationLabeling

namespace ExactPath.SpiderAmalgamation
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

noncomputable def leftHom (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W) :
    G →g graph G H r w where
  toFun := Sum.inl
  map_rel' := by
    intro x y h
    exact (edge G H r w (.inl ⟨s(x,y),h⟩)).property

noncomputable def rightHom (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W) :
    H →g graph G H r w where
  toFun := right r w
  map_rel' := by
    intro x y h
    exact (edge G H r w (.inr ⟨s(x,y),h⟩)).property

 theorem connected (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W)
    (hG : G.Connected) (hH : H.Connected) : (graph G H r w).Connected := by
  classical
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl r,?_⟩
  intro x
  cases x with
  | inl x => exact (hG r x).map (leftHom G H r w)
  | inr y =>
    have h := (hH w y.val).map (rightHom G H r w)
    simpa [rightHom,right,y.property] using h

 theorem tree_of_labeling {n : ℕ} (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (w : W) (hG : G.Connected) (hH : H.Connected)
    (f : GracefulLabeling (graph G H r w) n) : (graph G H r w).IsTree := by
  letI : Finite (Vertex V W w) := Finite.of_equiv _ f.label.symm
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨connected G H r w hG hH,?_⟩
  rw [Nat.card_congr f.colors,Nat.card_congr f.label]
  simp

 theorem zeroLabeling_isTree {n m : ℕ} (g : AlphaLabeling G n) (f : GracefulLabeling H m)
    (r : V) (w : W) (hg : (g.label r).val=0) (hf : (f.label w).val=0)
    (hc : 0<g.cut) (hG : G.IsTree) (hH : H.IsTree) :
    (graph G H r w).IsTree :=
  tree_of_labeling G H r w hG.connected hH.connected (zeroLabeling g f r w hg hf hc)

end ExactPath.SpiderAmalgamation
