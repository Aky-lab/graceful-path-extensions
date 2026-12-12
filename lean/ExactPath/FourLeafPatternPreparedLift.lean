import ExactPath.FourLeafPatternMajorAllocation
import ExactPath.DecoratedSparseLift

/-! # Sparse lifting of the actual prepared seeds on one common final tail -/
noncomputable section
namespace ExactPath.FourLeafPattern
open ComponentSubdivision ComponentQuotient ComponentAbsorption ComponentMinorPattern
  TreeBranchPattern DecoratedContraction Filter
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (D : NormalizedBad G S)
  [Fintype (Component G D.majorCut)]
  (P : Cut G D.majorCut) (central : P.Major) (hc : P.encoding.parent central.val=P.root)

abbrev PreparedVertex (q : Component G D.majorCut → ℕ) (t : ℕ)
    (c : Component G D.majorCut) := SeedVertex G D.majorCut (D.counts t) c ⊕ Fin (q c)

def residualLength (q : Component G D.majorCut → ℕ) (t : ℕ) (e : P.Major) : ℕ :=
  majorCount G S D P t e-q e.val-(if e=central then q P.root else 0)

theorem prepared_named_total (hG : G.IsTree) (q : Component G D.majorCut → ℕ)
    (t : ℕ) (hpos : ∀ e,0<residualLength G S D P central q t e) :
    DecoratedSparse.namedGroupSize (residualLength G S D P central q t) central
      (preparedOrder G S D q t)=namedActualTotal G S D P central t := by
  funext j
  let e : P.Major := DecoratedSparse.groupIndex.symm j
  change residualLength G S D P central q t e+(preparedOrder G S D q t e.val+1)+
    (if e=central then preparedOrder G S D q t P.root+1 else 0)=_
  rw [preparedOrder_succ G S hG D,preparedOrder_succ G S hG D]
  exact stub_group_total G S D P central q t e (by
    have hh := hpos e
    dsimp only [residualLength] at hh
    omega)

set_option maxHeartbeats 1600000 in
/-- Every numerical and seed requirement holds simultaneously. The ports may
be any actual prepared-seed vertices, including the internally constructed
shifted ports used by fixed-stub absorption. -/
theorem eventually_prepared_lift (hG : G.IsTree)
    (mark : ∀ c : Component G D.majorCut,Fiber G D.majorCut c)
    (q : Component G D.majorCut → ℕ) (B : ℕ) (hq : ∀ c,q c≤B)
    (ha : ∀ᶠ t in atTop,∀ c,Alpha (preparedGraph G S D P.orientation mark q t c))
    (A : ActualAllocation G S D P central hc q B) :
    ∀ᶠ t in atTop,
      ∀ (parentPort : ∀ e : P.Major,PreparedVertex G S D q t (P.encoding.parent e.val))
        (childPort : ∀ e : P.Major,PreparedVertex G S D q t e.val),
      Alpha (DecoratedContraction.graph P.encoding (PreparedVertex G S D q t)
        (preparedGraph G S D P.orientation mark q t) parentPort childPort
        (residualLength G S D P central q t)) := by
  classical
  filter_upwards [ha,eventually_positive_residual G S D P central q,A.corrected]
    with t ht hpos halloc
  intro parentPort childPort
  obtain ⟨H,p,delta,⟨R⟩,hp,hpar,hw⟩ := halloc
  let a := fun c => (preparedGraph_labeling G S D P.orientation mark q t c (ht c)).some
  let g := layoutAlpha P.encoding (fun _ => 0) (residualLength G S D P central q t)
    central hc A.counts A.labeling
  have hd : QuotientPacket.depth g.toGracefulLabeling=
      QuotientPacket.depth A.labeling.toGracefulLabeling :=
    layoutAlpha_depth P.encoding (fun _ => 0) (residualLength G S D P central q t)
      central hc A.counts A.labeling
  have hn : DecoratedSparse.allocationName P.encoding (residualLength G S D P central q t)
      central hc A.counts g.toGracefulLabeling=
      DecoratedSparse.allocationName P.encoding (fun _ => 0) central hc A.counts
        A.labeling.toGracefulLabeling := by
    exact congrArg (ComparableContraction.depthName DecoratedSparse.groupIndex A.counts) hd
  have RR : CorrectedComparableBaseline
      (DecoratedSparse.allocationName P.encoding (residualLength G S D P central q t)
        central hc A.counts g.toGracefulLabeling) H p
      (DecoratedSparse.namedGroupSize (residualLength G S D P central q t) central
        (preparedOrder G S D q t)) delta := by
    rw [hn,prepared_named_total G S D P central hG q t hpos]
    exact R
  apply DecoratedSparse.corrected_decorated_alpha P.encoding
    (residualLength G S D P central q t) hpos central hc A.counts
    (fun e => by have := A.minimum e; omega) (PreparedVertex G S D q t)
    (preparedGraph G S D P.orientation mark q t) (preparedOrder G S D q t) a
    (fun c => (preparedGraph_isTree G S hG D P.orientation mark q t c).connected)
    parentPort childPort g A.midpoint RR hp _ (preparedBound G S D B t)
    (preparedBound_two G S D B t) (preparedOrder_le G S hG D q B hq t) hw
  intro c
  rw [hd]
  exact hpar c

include hc in
set_option maxHeartbeats 1600000 in
/-- A genuine smaller-site induction hypothesis constructs all seed labels,
all fixed stubs, a balanced quotient, and the exact sparse allocation. -/
theorem exists_eventually_prepared_lift (hG : G.IsTree)
    (mark : ∀ c : Component G D.majorCut,Fiber G D.majorCut c)
    (hpattern : Nat.card (Leaves (quotient G (originalCut G S)))≤4)
    (ih : ∀ (W : Type) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
      H.IsTree → Nat.card T<Nat.card S →
      Nat.card (Leaves (quotient H (originalCut H T)))≤4 →
      (alphaExceptions H (canonicalOrientation H) T).Finite) :
    ∃ q : Component G D.majorCut → ℕ,
      ∀ᶠ t in atTop,
        ∀ (parentPort : ∀ e : P.Major,PreparedVertex G S D q t (P.encoding.parent e.val))
          (childPort : ∀ e : P.Major,PreparedVertex G S D q t e.val),
        Alpha (DecoratedContraction.graph P.encoding (PreparedVertex G S D q t)
          (preparedGraph G S D P.orientation mark q t) parentPort childPort
          (residualLength G S D P central q t)) := by
  obtain ⟨q,B,hq,_,ha⟩ := exists_uniform_stubbed_seeds G S hG D P.orientation mark hpattern ih
  obtain ⟨A⟩ := exists_actualAllocation G S D P central hc hG hpattern q B
  exact ⟨q,eventually_prepared_lift G S D P central hc hG mark q B hq ha A⟩

end ExactPath.FourLeafPattern
