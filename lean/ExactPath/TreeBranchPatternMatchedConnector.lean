import ExactPath.TreeBranchPatternMatchedPath
import ExactPath.TreeBranchPatternDoubleJunction

/-! # Label actual matched double-junction shapes without parity assumptions -/
namespace ExactPath.TreeBranchPattern

 def connectorLeftPathEmbedding (m : ℕ) (W : Type) (k : ℕ) :
    Fin m ↪ ((Fin m ⊕ W) ⊕ Fin k) where
  toFun x := .inl (.inl x)
  inj' := by intro x y h; exact Sum.inl.inj (Sum.inl.inj h)

 def connectorRightPathEmbedding (V : Type) (n k : ℕ) :
    Fin n ↪ ((V ⊕ Fin n) ⊕ Fin k) where
  toFun x := .inl (.inr x)
  inj' := by intro x y h; exact Sum.inr.inj (Sum.inl.inj h)

 theorem isMarkedPath_connector_left {W : Type} {m : ℕ} (H : SimpleGraph W)
    (r : Fin m) (s : W) (k : ℕ) :
    IsMarkedPath (G:=connectorGraph (SimpleGraph.pathGraph m) H r s k)
      (connectorLeftPathEmbedding m W k) r := by
  constructor
  · intro x y; rfl
  · intro x hx y hxy
    rcases y with (y|y)|y
    · exact ⟨y,rfl⟩
    · exact (hx hxy.2.1).elim
    · exact (hx hxy.1).elim

 theorem isMarkedPath_connector_right {V : Type} {n : ℕ} (G : SimpleGraph V)
    (r : V) (s : Fin n) (k : ℕ) :
    IsMarkedPath (G:=connectorGraph G (SimpleGraph.pathGraph n) r s k)
      (connectorRightPathEmbedding V n k) s := by
  constructor
  · intro x y; rfl
  · intro x hx y hxy
    rcases y with (y|y)|y
    · exact (hx hxy.2.2).elim
    · exact ⟨y,rfl⟩
    · exact (hx hxy.1).elim

/-- Every matched double junction with long outer arms has a literal balanced
alpha labeling. The central connector length is completely unrestricted. -/
theorem matched_connector_balanced_alpha (m n k : ℕ) (r : Fin m) (s : Fin n)
    (hl : 3 ≤ r.val) (hr : 3 ≤ m-1-r.val)
    (hl' : 3 ≤ s.val) (hr' : 3 ≤ n-1-s.val)
    (P : ValleyPerfectPairing
      (connectorGraph (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n) r s k)) :
    ∃ t, ∃ F : AlphaLabeling
      (connectorGraph (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n) r s k) t,
      2*F.cut=t+1 := by
  obtain ⟨t,F,hcF,hF⟩ := matched_path_zero P (connectorLeftPathEmbedding m (Fin n) k) r
    (isMarkedPath_connector_left (SimpleGraph.pathGraph n) r s k) hl hr
  obtain ⟨u,H,hcH,hH⟩ := matched_path_zero P (connectorRightPathEmbedding (Fin m) n k) s
    (isMarkedPath_connector_right (SimpleGraph.pathGraph m) r s k) hl' hr'
  obtain ⟨A⟩ := SmallLeafZeroConnector.alpha_connector F H r s hF hH hcF hcH k
  exact ⟨_,A,(P.alpha_midpoint A).1⟩

end ExactPath.TreeBranchPattern
