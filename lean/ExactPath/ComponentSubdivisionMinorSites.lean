import ExactPath.ComponentSubdivisionIso

/-! # Actual minor-site presentations for induction on the designated edge set -/
namespace ExactPath.ComponentSubdivision
open ComponentQuotient
universe u
variable {V : Type u} (G : SimpleGraph V) (F T : Set (Sym2 V))

/-- Original designated sites that lie in the actual component, expressed as
unordered edges on that component's original vertex subtype. -/
def minorSites (c : Component G F) : Set (Sym2 (Fiber G F c)) :=
  {e | e.map Subtype.val ∈ T}

 theorem minorSites_subset (hT : T ⊆ G.edgeSet) (c : Component G F) :
    minorSites G F T c ⊆ (componentGraph G F c).edgeSet := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y => exact hT he

/-- Every local varying site is an actual nonmajor original designated edge. -/
def minorSiteEmbedding (hG : G.IsAcyclic) (hT : T ⊆ G.edgeSet) (c : Component G F) :
    minorSites G F T c ↪ {e : T // e.val ∉ F} where
  toFun e := ⟨⟨e.val.map Subtype.val,e.property⟩,
    seedEdge_not_selected G F hG c ⟨e.val,minorSites_subset G F T hT c e.property⟩⟩
  inj' := by
    intro e f h
    apply Subtype.ext
    apply Sym2.map.injective Subtype.val_injective
    exact congrArg (fun e : {e : T // e.val ∉ F} => e.val.val) h

 theorem minorSite_card_le [Finite V] (hG : G.IsAcyclic) (hT : T ⊆ G.edgeSet)
    (c : Component G F) : Nat.card (minorSites G F T c) ≤ Nat.card {e : T // e.val ∉ F} :=
  Nat.card_le_card_of_injective _ (minorSiteEmbedding G F T hG hT c).injective

/-- A nonempty major cut strictly reduces the number of designated varying
sites in every seed, without assuming a component presentation. -/
theorem minorSite_card_lt [Finite V] (hG : G.IsAcyclic) (hT : T ⊆ G.edgeSet)
    (hFT : F ⊆ T) (hF : F.Nonempty) (c : Component G F) :
    Nat.card (minorSites G F T c) < Nat.card T := by
  classical
  letI : Fintype T := Fintype.ofFinite _
  letI : Fintype {e : T // e.val ∉ F} := Fintype.ofFinite _
  obtain ⟨e,he⟩ := hF
  have hlt : Fintype.card {e : T // e.val ∉ F} < Fintype.card T :=
    Fintype.card_subtype_lt (x := ⟨e,hFT he⟩) (by simpa using he)
  have hle := minorSite_card_le G F T hG hT c
  have hlt' : Nat.card {e : T // e.val ∉ F} < Nat.card T := by
    simpa only [Nat.card_eq_fintype_card] using hlt
  exact hle.trans_lt hlt'

/-- The literal seed presentation used by the induction has precisely the
original lengths of its original host edges. -/
def seedLength (L : G.edgeSet → ℕ) (c : Component G F)
    (e : (componentGraph G F c).edgeSet) : ℕ := L (seedEdge G F c e)

 theorem seedLength_positive (L : G.edgeSet → ℕ) (hL : ∀ e,0<L e)
    (c : Component G F) (e : (componentGraph G F c).edgeSet) :
    0 < seedLength G F L c e := hL _

/-- Unit lengths away from the original designated sites stay unit away from
the extracted local sites. Thus no new varying coordinates are introduced. -/
theorem seedLength_one_off_sites (L : G.edgeSet → ℕ)
    (hL : ∀ e : G.edgeSet,e.val ∉ T → L e=1) (c : Component G F)
    (e : (componentGraph G F c).edgeSet) (he : e.val ∉ minorSites G F T c) :
    seedLength G F L c e=1 := hL _ he

/-- Each actual seed is explicitly a full subdivision of its fixed original
component host. The only map needed is a proved coordinate reversal. -/
noncomputable def seedPresentationIso (O : Orientation G) (L : G.edgeSet → ℕ)
    (c : Component G F) :
    seedGraph G F O (fun e => L e-1) c ≃g full (componentGraph G F c) (seedLength G F L c) :=
  orientationIso _ (seedOrientation G F O c) (canonicalOrientation (componentGraph G F c))
    (fun e => L (seedEdge G F c e)-1)

@[simp] theorem seedPresentationIso_old (O : Orientation G) (L : G.edgeSet → ℕ)
    (c : Component G F) (v : Fiber G F c) :
    seedPresentationIso G F O L c (.inl v)=.inl v := rfl

end ExactPath.ComponentSubdivision
