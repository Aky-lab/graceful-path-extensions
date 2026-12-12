import ExactPath.ComponentAbsorptionCounts

/-! # Strict graph-theoretic reduction for a fixed coordinate block -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (O : Orientation G)
  (S B : Set G.edgeSet) (a : G.edgeSet → ℕ) (hG : G.IsTree)

/-- The remaining designated sites are literal edges of the newly fixed host. -/
def absorbedSites : Set (absorbedHost G O B a).edgeSet :=
  remainingSites G O (fixedCount G B a) hG (S \ B)

noncomputable def absorbedSiteEquiv : absorbedSites G O S B a hG ≃ ↥(S \ B) :=
  remainingSiteEquiv G O (fixedCount G B a) hG (S \ B)
    (fixedCount_zero_remaining G B a S)

 theorem absorbedSites_card : Nat.card (absorbedSites G O S B a hG)=Nat.card ↥(S \ B) :=
  Nat.card_congr (absorbedSiteEquiv G O S B a hG)

/-- Absorbing a nonempty block of designated coordinates strictly reduces
site count, even when the fixed coordinate values themselves are zero. -/
theorem absorbedSites_card_lt (hBS : B ⊆ S) (hB : B.Nonempty) :
    Nat.card (absorbedSites G O S B a hG)<Nat.card S := by
  classical
  rw [absorbedSites_card]
  let e : ↥(S \ B) ≃ {e : S // e.val ∉ B} :=
    { toFun := fun f => ⟨⟨f.val,f.property.1⟩,f.property.2⟩
      invFun := fun f => ⟨f.val.val,f.val.property,f.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  letI : Fintype S := Fintype.ofFinite _
  letI : Fintype {e : S // e.val ∉ B} := Fintype.ofFinite _
  obtain ⟨f,hf⟩ := hB
  have hlt : Fintype.card {e : S // e.val ∉ B}<Fintype.card S :=
    Fintype.card_subtype_lt (x := (⟨f,hBS hf⟩ : S)) (by simpa using hf)
  simpa only [Nat.card_eq_fintype_card] using hlt

 theorem absorbedCounts_zero_off_sites (m : G.edgeSet → ℕ)
    (hm : ∀ e,e ∉ S → m e=0) (f : (absorbedHost G O B a).edgeSet)
    (hf : f ∉ absorbedSites G O S B a hG) :
    freshCount G O (fixedCount G B a) (residualCount G B m) hG f=0 :=
  freshCount_zero_off_sites G O _ hG (S \ B) _
    (residualCount_zero_off_remaining G B m S hm) f hf

/-- Injectivity of an exceptional sequence survives actual bounded-coordinate
absorption. Nothing is lost merely by changing the fixed host. -/
theorem absorbedSequence_injective (x : ℕ → G.edgeSet → ℕ)
    (hx : Function.Injective x) (hfixed : ∀ i e,e ∈ B → x i e=a e) :
    Function.Injective (fun i =>
      freshCount G O (fixedCount G B a) (residualCount G B (x i)) hG) := by
  classical
  intro i j hij
  apply hx
  have hr := freshCount_injective G O (fixedCount G B a) hG hij
  funext e
  by_cases he : e ∈ B
  · exact (hfixed i e he).trans (hfixed j e he).symm
  · have heq := congrFun hr e
    simpa only [residualCount,if_neg he] using heq

end ExactPath.ComponentAbsorption
