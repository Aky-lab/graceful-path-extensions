import ExactPath.ComponentAbsorptionData

/-! # Actual surviving sites after fixed-coordinate absorption -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (O : Orientation G)
  (b : G.edgeSet → ℕ) (hG : G.IsTree) (R : Set G.edgeSet)

/-- An actual edge of the fixed host is still a variable site precisely when
its proved original edge identity is a remaining site. -/
def remainingSites : Set (Host G O b).edgeSet := {f | (origin G O b hG f).1 ∈ R}

/-- When fixed counts vanish on remaining sites, each has exactly one surviving
host edge, with its original endpoints and original edge name. -/
noncomputable def remainingSiteEquiv (hb : ∀ e ∈ R,b e=0) :
    remainingSites G O b hG R ≃ R where
  toFun f := ⟨(origin G O b hG f.val).1,f.property⟩
  invFun e := ⟨tokenEdge G O b ⟨e.val,⟨0,Nat.succ_pos _⟩⟩,by
    change (origin G O b hG (tokenEdge G O b _)).1 ∈ R
    rw [origin_tokenEdge]
    exact e.property⟩
  left_inv f := by
    apply Subtype.ext
    change tokenEdge G O b ⟨(origin G O b hG f.val).1,⟨0,_⟩⟩=f.val
    have ht : (⟨(origin G O b hG f.val).1,⟨0,Nat.succ_pos _⟩⟩ : Token G b)=
        origin G O b hG f.val := by
      apply congrArg (Sigma.mk ((origin G O b hG f.val).1))
      apply Fin.ext
      have hi := (origin G O b hG f.val).2.isLt
      have hz := hb _ f.property
      dsimp only
      omega
    rw [ht]
    exact (tokenEdgeEquiv G O b hG).apply_symm_apply f.val
  right_inv e := by
    apply Subtype.ext
    exact congrArg Sigma.fst (origin_tokenEdge G O b hG _)

@[simp] theorem remainingSiteEquiv_origin (hb : ∀ e ∈ R,b e=0)
    (f : remainingSites G O b hG R) :
    (remainingSiteEquiv G O b hG R hb f).val=(origin G O b hG f.val).1 := rfl

 theorem remainingSites_card (hb : ∀ e ∈ R,b e=0) :
    Nat.card (remainingSites G O b hG R)=Nat.card R :=
  Nat.card_congr (remainingSiteEquiv G O b hG R hb)

 theorem freshCount_zero_off_sites (n : G.edgeSet → ℕ)
    (hn : ∀ e,e ∉ R → n e=0) (f : (Host G O b).edgeSet)
    (hf : f ∉ remainingSites G O b hG R) : freshCount G O b n hG f=0 := hn _ hf

 theorem freshCount_on_site (n : G.edgeSet → ℕ) (hb : ∀ e ∈ R,b e=0)
    (f : remainingSites G O b hG R) :
    freshCount G O b n hG f.val=n (remainingSiteEquiv G O b hG R hb f).val := rfl

/-- Fresh coordinates introduce no identifications: every original edge has
an actual first segment on which its fresh count is recovered. -/
theorem freshCount_injective : Function.Injective (fun n : G.edgeSet → ℕ =>
    freshCount G O b n hG) := by
  intro n m h
  funext e
  have he := congrFun h (tokenEdge G O b ⟨e,⟨0,Nat.succ_pos _⟩⟩)
  simpa only [freshCount_tokenEdge] using he

end ExactPath.ComponentAbsorption
