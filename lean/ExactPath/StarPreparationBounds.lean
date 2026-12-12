import ExactPath.StarPreparationGraph
import ExactPath.StarMainBounds

namespace ExactPath.StarConnector
universe u
namespace Preparation
variable {h : ℕ} {C D : Type u} {P : Fin h → Type u}
  [Fintype C] [Fintype D] [∀ i, Fintype (P i)]
  {G : SimpleGraph C} {H : SimpleGraph D} {Q : ∀ i, SimpleGraph (P i)}
  {r₀ : C} {s₀ : D} {s : ∀ i, P i} {c L₀ : ℕ} {L : Fin h → ℕ}

abbrev rootEdges (A : Preparation G H Q r₀ s₀ s c L₀ L) : ℕ :=
  (Fintype.card C+A.center.length-1)+(Fintype.card D+A.distinguished.length-1)+2*A.half+1

abbrev seedEdges (A : Preparation G H Q r₀ s₀ s c L₀ L) (i : Fin h) : ℕ :=
  Fintype.card (P i)+(A.peripheral i).length-1

def orders (A : Preparation G H Q r₀ s₀ s c L₀ L) : Fin (h+1) → ℕ :=
  Fin.cases (A.rootEdges+1) (fun i => A.seedEdges i+2*A.halves i+1)

theorem root_order_eq (A : Preparation G H Q r₀ s₀ s c L₀ L) :
    A.rootEdges+1=Fintype.card C+Fintype.card D+L₀-1 := by
  have := A.distinguished_order
  have := A.center.order_positive
  have := A.distinguished.order_positive
  dsimp [rootEdges]
  omega

theorem arm_order_eq (A : Preparation G H Q r₀ s₀ s c L₀ L) (i : Fin h) :
    A.seedEdges i+2*A.halves i+1=Fintype.card (P i)+L i-1 := by
  have := A.peripheral_order i
  have := (A.peripheral i).order_positive
  dsimp [seedEdges]
  omega

theorem seed_order_le (A : Preparation G H Q r₀ s₀ s c L₀ L) (i : Fin h) :
    A.seedEdges i+1≤c := by
  have := (A.peripheral i).order_positive
  have := (A.peripheral i).order_le
  dsimp [seedEdges]
  omega

/-- Piece-width input to discrepancy is derived from original core orders and
original connector lengths, not from a chosen labeling. -/
theorem width_bounds (A : Preparation G H Q r₀ s₀ s c L₀ L)
    (b lo D₀ : ℕ) (hC : Fintype.card C≤b) (hD : Fintype.card D≤b)
    (hP : ∀ i,Fintype.card (P i)≤b)
    (h₀ : lo≤L₀ ∧ L₀≤lo+D₀) (hL : ∀ i,lo≤L i ∧ L i≤lo+D₀) :
    ∀ j,(lo:ℝ)/2≤(A.orders j:ℝ)/2 ∧
      (A.orders j:ℝ)/2≤((lo:ℝ)+D₀+2*b)/2 := by
  intro j
  induction j using Fin.cases with
  | zero =>
    change (lo:ℝ)/2≤((A.rootEdges+1:ℕ):ℝ)/2 ∧
      ((A.rootEdges+1:ℕ):ℝ)/2≤((lo:ℝ)+D₀+2*b)/2
    rw [A.root_order_eq]
    exact piece_width_bounds lo D₀ b L₀ (Fintype.card C+Fintype.card D)
      h₀.1 h₀.2 (by have := Fintype.card_pos_iff.mpr (show Nonempty C from ⟨r₀⟩); omega)
      (by omega)
  | succ i =>
    change (lo:ℝ)/2≤((A.seedEdges i+2*A.halves i+1:ℕ):ℝ)/2 ∧
      ((A.seedEdges i+2*A.halves i+1:ℕ):ℝ)/2≤((lo:ℝ)+D₀+2*b)/2
    rw [A.arm_order_eq]
    have hp : 0<Fintype.card (P i) := Fintype.card_pos_iff.mpr ⟨s i⟩
    exact piece_width_bounds lo D₀ b (L i) (Fintype.card (P i)) (hL i).1 (hL i).2
      (by omega) (by have := hP i; omega)

/-- The source constants also give every marked peripheral width the full
prescribed-port safety reserve. -/
theorem marked_width_room (A : Preparation G H Q r₀ s₀ s c L₀ L)
    (b lo D₀ : ℕ) (hbc : b≤c) (hlo : 80*D₀+additiveBound c≤lo)
    (hL : ∀ i,lo≤L i) (i : Fin h) :
    4*errorBudget D₀ b c+9*c+8≤
      (A.peripheral i).labeling.classSize
        (pendantTip (A.peripheral i).length (A.peripheral i).positive)+A.halves i := by
  let f := (A.peripheral i).labeling
  let mark : P i ⊕ Fin (A.peripheral i).length :=
    pendantTip (A.peripheral i).length (A.peripheral i).positive
  have hc : f.classSize mark≤A.seedEdges i+1 := by
    have := f.cut_le
    change f.classSize mark≤(Fintype.card (P i)+(A.peripheral i).length-1)+1
    unfold AlphaLabeling.classSize
    split_ifs <;> omega
  exact marked_class_room lo D₀ b c (A.seedEdges i) (f.classSize mark) (A.halves i)
    (Fintype.card (P i)) (L i) hbc hlo (hL i)
    (by have := Fintype.card_pos_iff.mpr (show Nonempty (P i) from ⟨s i⟩); omega)
    hc (A.seed_order_le i) (A.arm_order_eq i)

/-- Root class imbalance is bounded independently of all connector lengths. -/
theorem root_error (A : Preparation G H Q r₀ s₀ s c L₀ L)
    (F : AlphaLabeling (A.pieces 0) A.rootEdges)
    (hcut : F.cut=((Fintype.card C+A.center.length-1)+1-A.center.labeling.cut)+
      A.distinguished.labeling.cut+A.half) :
    |(F.cut:ℝ)-((A.rootEdges+1:ℕ):ℝ)/2|≤c := by
  have hn : Fintype.card C+A.center.length-1+1≤c := by
    have := A.center.order_positive
    have := A.center.order_le
    omega
  have hm : Fintype.card D+A.distinguished.length-1+1≤c := by
    have := A.distinguished.order_positive
    have := A.distinguished.order_le
    omega
  rw [hcut]
  exact distinguished_class_error _ _ A.center.labeling.cut A.distinguished.labeling.cut
    A.half c A.center.labeling.cut_le A.distinguished.labeling.cut_le hn hm

end Preparation
end ExactPath.StarConnector
