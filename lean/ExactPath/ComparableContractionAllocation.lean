import ExactPath.ComparableSizeFlexible
import ExactPath.PacketContraction
import ExactPath.QuotientPacketReindex

namespace ExactPath.ComparableContraction
open scoped BigOperators

/-- Group names in an arbitrary physical-depth enumeration of actual pieces. -/
def depthName {E : Type} {m q : ℕ} (e : E ≃ Fin m) (k : E → ℕ)
    (d : (Σ g, Fin (k g)) ≃ Fin q) : Fin q → Fin m :=
  fun i => e (d.symm i).1

/-- Fiber sums preserve the individual original group identities under depth reindexing. -/
theorem depth_fiber_sum {E : Type} [Fintype E] {m q : ℕ}
    (e : E ≃ Fin m) (k : E → ℕ) (d : (Σ g, Fin (k g)) ≃ Fin q)
    {M : Type} [AddCommMonoid M] (f : Fin q → M) (g : E) :
    (∑ i, if depthName e k d i=e g then f i else 0) =
      ∑ j : Fin (k g), f (d ⟨g,j⟩) := by
  classical
  rw [← d.sum_comp (fun i => if depthName e k d i=e g then f i else 0)]
  simp only [depthName,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
  rw [Fintype.sum_sigma]
  dsimp only
  classical
  rw [Finset.sum_eq_single g]
  · simp
  · intro b _ hbg
    simp [hbg]
  · simp

/-- Depth reindexing satisfies the exact prescribed group multiplicities. -/
theorem depth_name_counts {E : Type} [Fintype E] {m q : ℕ}
    (e : E ≃ Fin m) (k : E → ℕ) (d : (Σ g, Fin (k g)) ≃ Fin q) (g : Fin m) :
    (∑ i, if depthName e k d i=g then (1:ℕ) else 0)=k (e.symm g) := by
  simpa using depth_fiber_sum e k d (fun _ => (1:ℕ)) (e.symm g)

/-- Positive natural corrected widths become actual consecutive path-piece
sizes, with the exact original group totals and at least two vertices per piece. -/
theorem corrected_piece_totals {E : Type} [Fintype E] {m q : ℕ}
    (e : E ≃ Fin m) (k : E → ℕ) (dpt : (Σ g, Fin (k g)) ≃ Fin q)
    (H : ℕ) (p : Fin q → ℕ) (S : Fin m → ℕ) (d : Fin m → ℤ)
    (C : CorrectedComparableBaseline (depthName e k dpt) H p S d) :
    (∀ g (j : Fin (k g)), 2≤C.lower (dpt ⟨g,j⟩)+C.upper (dpt ⟨g,j⟩)) ∧
    (∀ g : E, (∑ j : Fin (k g), (C.lower (dpt ⟨g,j⟩)+C.upper (dpt ⟨g,j⟩)))=S (e g)) := by
  refine ⟨fun g j => C.size_ge_two _, ?_⟩
  intro g
  rw [← depth_fiber_sum e k dpt (fun i => C.lower i+C.upper i) g]
  exact C.group_total (e g)


/-- Transfer the order-flexible numerical allocation to actual named groups.
No vertex enumeration is fixed until the quotient labeling determines its depth. -/
theorem exists_named_flexible_allocation {E : Type} [Fintype E] {m : ℕ}
    (e : E ≃ Fin m) (hm : 2≤m) (R : ℝ) (hR : 1≤R)
    (S : E → ℕ) (a : E) (hlo : ∀ g,(S a:ℝ)/R≤S g)
    (hhi : ∀ g,S g≤S a) (hlarge : comparableSizeBound m R<S a) :
    ∃ k : E → ℕ, (∀ g,0<k g) ∧ m≤∑ g,k g ∧
      (∑ g,k g)≤comparableQuotientBound m R ∧
    ∀ q (dpt : (Σ g,Fin (k g)) ≃ Fin q),
    ∃ p : Fin q → ℕ, (∀ i,p i≤1) ∧
    let SN := fun i => S (e.symm i)
    let H := ∑ g,SN g/2
    let d : Fin m → ℤ := fun g => (SN g/2:ℕ) -
      (∑ i,if depthName e k dpt i=g then (PieceBaseline.lower H i:ℤ) else 0)
    100*((q:ℝ)+1)^2+200*((m:ℝ)+1)^2*(∑ g,|(d g:ℝ)|)≤(H/q:ℕ) ∧
    Nonempty (CorrectedComparableBaseline (depthName e k dpt) H p SN d) := by
  classical
  obtain ⟨kn,hkn,hmq,hqQ,hflex⟩ := exists_order_flexible_comparable_allocation hm R hR
    (fun i => S (e.symm i)) (e a) (by simpa using fun i => hlo (e.symm i))
    (by simpa using fun i => hhi (e.symm i)) (by simpa using hlarge)
  let k : E → ℕ := fun g => kn (e g)
  have hsum : (∑ g,k g)=∑ i,kn i := e.sum_comp kn
  refine ⟨k,fun g => hkn (e g),by simpa [hsum] using hmq,
    by simpa [hsum] using hqQ,?_⟩
  intro q dpt
  have hq : (∑ i,kn i)=q := by
    have hc := Nat.card_congr dpt
    rw [Nat.card_sigma,Nat.card_fin] at hc
    simpa [Nat.card_fin,hsum] using hc
  rw [hq] at hflex
  obtain ⟨p,hp,hpar,hd,hbound,C⟩ := hflex (depthName e k dpt) (by
    intro g
    simpa [k] using depth_name_counts e k dpt g)
  exact ⟨p,hp,by simpa only [← Nat.cast_sum,hq] using hbound,C⟩

end ExactPath.ComparableContraction
