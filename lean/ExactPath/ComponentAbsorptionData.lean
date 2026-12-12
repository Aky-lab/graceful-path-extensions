import ExactPath.ComponentAbsorptionFibers

/-! # The actual fixed host and its internally named remaining subdivision sites -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (O : Orientation G)
  (b n : G.edgeSet → ℕ) (hG : G.IsTree)

abbrev Host := graph G O b

noncomputable def origin (e : (Host G O b).edgeSet) : Token G b :=
  (tokenEdgeEquiv G O b hG).symm e

noncomputable def freshCount (e : (Host G O b).edgeSet) : ℕ := n (origin G O b hG e).1

/-- The fixed host's edge orientation is the exact original path-segment
orientation, extracted by the proved source-token bijection. -/
noncomputable def hostOrientation : Orientation (Host G O b) where
  left e := tokenLeft G O b (origin G O b hG e)
  right e := tokenRight G O b (origin G O b hG e)
  endpoints e := congrArg Subtype.val ((tokenEdgeEquiv G O b hG).apply_symm_apply e)

@[simp] theorem origin_tokenEdge (t : Token G b) :
    origin G O b hG (tokenEdge G O b t)=t :=
  (tokenEdgeEquiv G O b hG).symm_apply_apply t

@[simp] theorem freshCount_tokenEdge (t : Token G b) :
    freshCount G O b n hG (tokenEdge G O b t)=n t.1 := by
  unfold freshCount
  rw [origin_tokenEdge]

noncomputable def freshReindex :
    (Σ e : (Host G O b).edgeSet,Fin (freshCount G O b n hG e)) ≃
      Σ e : G.edgeSet,Σ _ : Fin (b e+1),Fin (n e) :=
  (Equiv.sigmaCongrLeft (β := fun t : Token G b => Fin (n t.1))
    (tokenEdgeEquiv G O b hG).symm).trans (Equiv.sigmaAssoc (fun e _ => Fin (n e)))

variable (hd : ∀ e,b e=0 ∨ n e=0)

/-- Regroup the fixed old interiors and the fresh interiors of remaining sites.
The map preserves every original vertex and original edge name. -/
noncomputable def vertexEquiv :
    Vertex (Host G O b) (freshCount G O b n hG) ≃ Vertex G (fun e => b e+n e) :=
  (Equiv.sumCongr (Equiv.refl _) (freshReindex G O b n hG)).trans
    ((Equiv.sumAssoc V (Σ e,Fin (b e)) (Σ e,Σ _ : Fin (b e+1),Fin (n e))).trans
      (Equiv.sumCongr (Equiv.refl V)
        ((Equiv.sigmaSumDistrib (fun e : G.edgeSet => Fin (b e))
          (fun e => Σ _ : Fin (b e+1),Fin (n e))).symm.trans
          (Equiv.sigmaCongrRight (fun e => interiorEquiv (b e) (n e) (hd e))))))

@[simp] theorem vertexEquiv_original (v : V) :
    vertexEquiv G O b n hG hd (.inl (.inl v))=.inl v := rfl

@[simp] theorem vertexEquiv_fixed (e : G.edgeSet) (j : Fin (b e)) :
    vertexEquiv G O b n hG hd (.inl (.inr ⟨e,j⟩))=.inr ⟨e,j.castAdd (n e)⟩ := rfl

@[simp] theorem vertexEquiv_fresh (f : (Host G O b).edgeSet)
    (j : Fin (freshCount G O b n hG f)) :
    vertexEquiv G O b n hG hd (.inr ⟨f,j⟩)=
      .inr ⟨(origin G O b hG f).1,j.natAdd (b (origin G O b hG f).1)⟩ := rfl

/-- Every final segment comes from one actual fixed-host edge and one fresh
segment of that edge. This is a bijection, not a segment-count assumption. -/
noncomputable def tokenEquiv :
    Token (Host G O b) (freshCount G O b n hG) ≃ Token G (fun e => b e+n e) :=
  (Equiv.sigmaCongrLeft (β := fun t : Token G b => Fin (n t.1+1))
    (tokenEdgeEquiv G O b hG).symm).trans
      ((Equiv.sigmaAssoc (fun e _ => Fin (n e+1))).trans
        (Equiv.sigmaCongrRight (fun e => segmentEquiv (b e) (n e) (hd e))))

@[simp] theorem tokenEquiv_apply (f : (Host G O b).edgeSet)
    (j : Fin (freshCount G O b n hG f+1)) :
    tokenEquiv G O b n hG hd ⟨f,j⟩ =
      ⟨(origin G O b hG f).1,segmentEquiv _ _ (hd _) ⟨(origin G O b hG f).2,j⟩⟩ := rfl

end ExactPath.ComponentAbsorption
