import ExactPath.ComponentAbsorptionCuts
import ExactPath.ComponentAbsorptionLengths

/-! # Actual component seeds after bounded-coordinate absorption -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision ComponentQuotient
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (B M : Set G.edgeSet)
  (A L : G.edgeSet → ℕ) (hG : G.IsTree)

/-- The selected cut on the fixed host is named by actual original edges. -/
def absorbedCut : Set (Sym2 (Vertex G (fixedCount G B (fun e => A e-1)))) :=
  liftedCut G (canonicalOrientation G) (fixedCount G B (fun e => A e-1)) hG M

 theorem absorbedCut_subset : absorbedCut G B M A hG ⊆ (lengthHost G B A).edgeSet :=
  liftedCut_subset G (canonicalOrientation G) _ hG M

omit [Finite V] in
 theorem absorbedCut_zero (hMB : Disjoint M B) :
    ∀ e ∈ M,fixedCount G B (fun e => A e-1) e=0 := by
  classical
  intro e he
  have hb : e ∉ B := fun hb => Set.disjoint_left.mp hMB he hb
  simp [fixedCount,hb]

/-- Every remaining major site is exactly one edge of the absorbed host. -/
noncomputable def absorbedCutEquiv (hMB : Disjoint M B) : M ≃ absorbedCut G B M A hG :=
  liftedCutEquiv G (canonicalOrientation G) _ hG M (absorbedCut_zero G B M A hMB)

 theorem absorbedCut_card (hMB : Disjoint M B) :
    Nat.card (absorbedCut G B M A hG)=Nat.card M :=
  Nat.card_congr (absorbedCutEquiv G B M A hG hMB).symm

/-- The major connector's positive edge length is literally the requested
length of its named original edge, not merely an equal total count. -/
theorem absorbedCut_length (hMB : Disjoint M B) (hL : ∀ e,0<L e) (e : M) :
    residualLength G B A L hG
      ⟨(absorbedCutEquiv G B M A hG hMB e).val,
        absorbedCut_subset G B M A hG (absorbedCutEquiv G B M A hG hMB e).property⟩=L e.val := by
  classical
  unfold residualLength freshCount
  change residualCount G B (fun e => L e-1)
    (origin G (canonicalOrientation G) (fixedCount G B (fun e => A e-1)) hG
      (tokenEdge G (canonicalOrientation G) (fixedCount G B (fun e => A e-1))
        ⟨e.val,⟨0,Nat.succ_pos _⟩⟩)).1+1=L e.val
  rw [origin_tokenEdge]
  have hb : e.val ∉ B := fun hb => Set.disjoint_left.mp hMB e.property hb
  simp only [residualCount,if_neg hb]
  have := hL e.val
  omega

/-- The rooted component quotient and its original endpoint ports are derived
internally after absorption. No rooting or representation is supplied. -/
noncomputable def absorbedCutData : Cut (lengthHost G B A) (absorbedCut G B M A hG) :=
  Cut.ofTree _ _ (absorbedHost_isTree G (canonicalOrientation G) B _ hG)
    (absorbedCut_subset G B M A hG)

/-- Actual fixed-host components, subdivided at the residual minor sites, and
exact major paths reassemble the original full graph. This is the concrete
multiscale source identification after bounded-coordinate absorption. -/
noncomputable def absorbedDecoratedIso (hfixed : ∀ e ∈ B,L e=A e) :
    (absorbedCutData G B M A hG).decoratedGraph (absorbedCut_subset G B M A hG)
      (fun e => residualLength G B A L hG e-1) ≃g full G L :=
  (actualIso (lengthHost G B A) (absorbedCut G B M A hG)
    (absorbedHost_isTree G (canonicalOrientation G) B _ hG)
    (absorbedCut_subset G B M A hG) (residualLength G B A L hG)).trans
      (absorbFullIso G B A L hG hfixed)

/-- The whole composition fixes every original vertex, including its literal
identity inside its actual absorbed component. -/
theorem absorbedDecoratedIso_original (hfixed : ∀ e ∈ B,L e=A e)
    (v : V) (c : Component (lengthHost G B A) (absorbedCut G B M A hG))
    (hv : (Sum.inl v : Vertex G (fixedCount G B (fun e => A e-1))) ∈ c.supp) :
    absorbedDecoratedIso G B M A L hG hfixed (.inl ⟨c,.inl ⟨.inl v,hv⟩⟩)=.inl v := by
  exact (congrArg (absorbFullIso G B A L hG hfixed)
    (actualIso_old (lengthHost G B A) (absorbedCut G B M A hG)
      (absorbedHost_isTree G (canonicalOrientation G) B _ hG)
      (absorbedCut_subset G B M A hG) (residualLength G B A L hG)
      c ⟨.inl v,hv⟩)).trans (absorbFullIso_original G B A L hG hfixed v)

 theorem absorbed_component_isTree
    (c : Component (lengthHost G B A) (absorbedCut G B M A hG)) :
    (componentGraph (lengthHost G B A) (absorbedCut G B M A hG) c).IsTree :=
  componentGraph_isTree _ _ (absorbedHost_isTree G (canonicalOrientation G) B _ hG).isAcyclic c

end ExactPath.ComponentAbsorption
