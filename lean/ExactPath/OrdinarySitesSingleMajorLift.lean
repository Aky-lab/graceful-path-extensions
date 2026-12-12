import ExactPath.OrdinarySitesMixedSeeds
import ExactPath.OrdinarySitesSingleMajorCounts
import ExactPath.OrdinarySitesDominance
import ExactPath.DecoratedSingleConnector
import ExactPath.QuantitativeConnector

/-! # The genuine graceful-to-alpha join in the one-major branch -/
noncomputable section
namespace ExactPath.OrdinarySites
open ComponentSubdivision ComponentQuotient ComponentAbsorption ComponentMinorPattern
  FourLeafPattern DecoratedContraction Filter
attribute [local instance] Classical.propDecidable

theorem graceful_connector_from_orders {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (s : W) (k C : ℕ) (hg : Graceful G) (ha : Alpha H)
    (hG : Nat.card V≤C) (hH : Nat.card W≤C) (hC : 2≤C) (hk : 14*C+24≤k+1) :
    Graceful (connectorGraph G H r s k) := by
  obtain ⟨n,⟨f⟩⟩ := hg
  obtain ⟨m,⟨a⟩⟩ := ha
  have hn : n+1≤C := by
    have hh : Nat.card V=n+1 := (Nat.card_congr f.label).trans (Nat.card_fin _)
    omega
  have hm : m+1≤C := by
    have hh : Nat.card W=m+1 := (Nat.card_congr a.label).trans (Nat.card_fin _)
    omega
  have hb : a.classSize s≤C := by
    have := a.cut_le
    unfold AlphaLabeling.classSize
    split_ifs <;> omega
  obtain ⟨F,_⟩ := exists_graceful_connector_quantitative f a r s C (k+1) hn hb hC hk
  refine ⟨n+m+(k+1),⟨?_⟩⟩
  simpa only [Nat.add_sub_cancel] using F

theorem graceful_connector_from_either_alpha {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (s : W) (k C : ℕ) (h : (Graceful G ∧ Alpha H) ∨ (Alpha G ∧ Graceful H))
    (hG : Nat.card V≤C) (hH : Nat.card W≤C) (hC : 2≤C) (hk : 14*C+24≤k+1) :
    Graceful (connectorGraph G H r s k) := by
  rcases h with ⟨hg,ha⟩ | ⟨ha,hg⟩
  · exact graceful_connector_from_orders G H r s k C hg ha hG hH hC hk
  · exact (graceful_iso_iff (connectorSwapIso G H r s k)).mpr
      (graceful_connector_from_orders H G s r k C hg ha hH hG hC hk)

variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (D : NormalizedBad G S)
  [Fintype (Component G D.majorCut)]
  (P : Cut G D.majorCut) (central : P.Major) (hc : P.encoding.parent central.val=P.root)

theorem actualStubSource_eq_prepared (q : Component G D.majorCut → ℕ) (t : ℕ) :
    actualStubSource G S D P central hc q t=
      DecoratedContraction.graph P.encoding (PreparedVertex G S D q t)
        (preparedGraph G S D P.orientation (actualStubMark G S D P central hc) q t)
        (DecoratedStub.parentStubPort P.encoding central (SeedVertex G D.majorCut (D.counts t))
          (fun e => Sum.inl (P.parentPort e)) q)
        (DecoratedStub.childStubPort (SeedVertex G D.majorCut (D.counts t))
          (fun e => Sum.inl (P.childPort e)) q)
        (residualLength G S D P central q t) := by
  unfold actualStubSource
  congr 1
  funext c
  rw [actualStubMark_old]
  rfl

include D in
set_option maxHeartbeats 1600000 in
/-- For six sites and one major connector, the two minor counts sum to at
most five. One actual side is alpha, the other is ordinary graceful by the
completed five-site theorem. The prescribed-port quantitative join applies. -/
theorem eventually_graceful_single_major (hG : G.IsTree) (hS : Nat.card S≤6)
    (hmajor : Nat.card D.majorCut=1) :
    ∀ᶠ t in atTop,Graceful (graph G (canonicalOrientation G) (D.counts t)) := by
  classical
  let P := Cut.ofTree G D.majorCut hG D.majorCut_subset_edges
  obtain ⟨e,he⟩ := D.majorCut_nonempty
  let central := P.majorEquiv.symm ⟨e,he⟩
  have hu : ∀ e : P.Major,e=central := single_major_unique G S D P central hmajor
  have hc : P.encoding.parent central.val=P.root := singleConnector_parent_eq_root P.encoding central hu
  have hminor : ∀ c,Nat.card (actualSites G D.majorCut (originalCut G S) c)≤5 :=
    single_major_minor_bound G S hG D hmajor hS
  obtain ⟨q,B,hq,hmixed⟩ := exists_mixed_prepared_seeds G S hG D P.orientation
    (actualStubMark G S D P central hc) hminor
  have hside := single_major_has_alpha_side G S hG D P central hmajor hS
  filter_upwards [hmixed,eventually_positive_residual G S D P central q,
    eventually_connector_margin G S D P central q B hq] with t ht hpos hmargin
  let T := preparedGraph G S D P.orientation (actualStubMark G S D P central hc) q t
  let pp := DecoratedStub.parentStubPort P.encoding central (SeedVertex G D.majorCut (D.counts t))
    (fun e => Sum.inl (P.parentPort e)) q
  let cp := DecoratedStub.childStubPort (SeedVertex G D.majorCut (D.counts t))
    (fun e => Sum.inl (P.childPort e)) q
  have horder (c : Component G D.majorCut) :
      Nat.card (PreparedVertex G S D q t c)≤preparedBound G S D B t := by
    have hh := stubbed_seed_order_le G D.limit hG.isAcyclic (D.counts t) c (q c) B (hq c)
    change Nat.card (PreparedVertex G S D q t c)≤seedOrderBound G S D t+B at hh
    unfold preparedBound
    omega
  have hpair : (Graceful (T P.root) ∧ Alpha (T central.val)) ∨
      (Alpha (T P.root) ∧ Graceful (T central.val)) := by
    rcases hside with hr | hc'
    · exact Or.inr ⟨ht.2 P.root hr,ht.1 central.val⟩
    · exact Or.inl ⟨ht.1 P.root,ht.2 central.val hc'⟩
  have hconn := graceful_connector_from_either_alpha (T P.root) (T central.val)
    (hc ▸ pp central) (cp central) (residualLength G S D P central q t central)
    (preparedBound G S D B t) hpair (horder P.root) (horder central.val)
    (preparedBound_two G S D B t) (hmargin central)
  have hs : Graceful (actualStubSource G S D P central hc q t) := by
    rw [actualStubSource_eq_prepared]
    exact (graceful_iso_iff (singleConnectorIso P.encoding central hu hc
      (PreparedVertex G S D q t) T pp cp (residualLength G S D P central q t))).mpr hconn
  exact (graceful_iso_iff (actualStubAssemblyIso G S D P central hc hG q t hpos)).mp hs

end ExactPath.OrdinarySites
