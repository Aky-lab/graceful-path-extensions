import ExactPath.StarPreparationBounds
import ExactPath.SeedPacketPermutationExistence

namespace ExactPath.StarConnector
universe u
theorem pendantEnd_eq_tip {V : Type u} (r : V) (k : ℕ) (hk : 0<k) :
    pendantEnd r k=pendantTip k hk := by
  cases k with
  | zero => omega
  | succ k => rfl

namespace Preparation
variable {h : ℕ} {C D : Type u} {P : Fin h → Type u}
  [Fintype C] [Fintype D] [∀ i, Fintype (P i)]
  {G : SimpleGraph C} {H : SimpleGraph D} {Q : ∀ i, SimpleGraph (P i)}
  {r₀ : C} {s₀ : D} {s : ∀ i, P i} {c L₀ : ℕ} {L : Fin h → ℕ}

/-- Every geometric and ordering premise is discharged from the original
bounded component orders and the source's absolute spread inequality. -/
theorem graceful (A : Preparation G H Q r₀ s₀ s c L₀ L) (r : Fin h → C)
    (b short spread : ℕ) (hbc : b≤c)
    (hC : Fintype.card C≤b) (hD : Fintype.card D≤b)
    (hP : ∀ i,Fintype.card (P i)≤b)
    (h₀ : short≤L₀ ∧ L₀≤short+spread)
    (hL : ∀ i,short≤L i ∧ L i≤short+spread)
    (hshort : 80*spread+additiveBound c≤short) :
    Graceful (A.graph r) := by
  classical
  let E := errorBudget spread b c
  let lo : ℝ := (short:ℝ)/2
  let hi : ℝ := ((short:ℝ)+spread+2*b)/2
  have hE : Discrepancy.boundaryAllowance (hi-lo) c=E := by
    dsimp [E,errorBudget,hi,lo]
    congr 1
    ring
  have hb := source_budgets short spread b c hbc hshort
  obtain ⟨F,hcut,hF⟩ := A.exists_root_labeling E (by dsimp [E]; omega)
  let f := fun i => (A.peripheral i).labeling
  let mark := fun i => (pendantTip (A.peripheral i).length (A.peripheral i).positive :
    P i ⊕ Fin (A.peripheral i).length)
  have class_le (i : Fin h) : (f i).classSize (mark i)≤A.seedEdges i+1 := by
    have hh := (f i).cut_le
    change (f i).classSize (mark i)≤(Fintype.card (P i)+(A.peripheral i).length-1)+1
    unfold AlphaLabeling.classSize
    split_ifs <;> omega
  have htot (j : Fin (h+1)) :
      NestedPacket.seedMarkedWidths F f mark A.halves j+
        NestedPacket.seedOtherWidths F f mark A.halves j=A.orders j := by
    induction j using Fin.cases with
    | zero =>
      change F.cut+(A.rootEdges+1-F.cut)=A.rootEdges+1
      have hFc : F.cut≤A.rootEdges+1 := F.cut_le
      omega
    | succ i =>
      change (f i).classSize (mark i)+A.halves i+
        (A.seedEdges i+2*A.halves i+1-((f i).classSize (mark i)+A.halves i))=
          A.seedEdges i+2*A.halves i+1
      have := class_le i
      omega
  have hw := A.width_bounds b short spread hC hD hP h₀ hL
  have hlo : ∀ j,lo≤((NestedPacket.seedMarkedWidths F f mark A.halves j:ℝ)+
      (NestedPacket.seedOtherWidths F f mark A.halves j:ℝ))/2 := by
    intro j
    rw [← Nat.cast_add,htot]
    exact (hw j).1
  have hhi : ∀ j,((NestedPacket.seedMarkedWidths F f mark A.halves j:ℝ)+
      (NestedPacket.seedOtherWidths F f mark A.halves j:ℝ))/2≤hi := by
    intro j
    rw [← Nat.cast_add,htot]
    exact (hw j).2
  have hr : |((F.cut:ℝ)-((A.rootEdges+1-F.cut:ℕ):ℝ))/2|≤c := by
    have he := A.root_error F hcut
    have hFc : F.cut≤A.rootEdges+1 := F.cut_le
    have hh : ((F.cut:ℝ)-((A.rootEdges+1-F.cut:ℕ):ℝ))/2=
        (F.cut:ℝ)-((A.rootEdges+1:ℕ):ℝ)/2 := by
      rw [Nat.cast_sub hFc]
      ring
    rw [hh]
    exact he
  have herr (i : Fin h) :
      |Discrepancy.markedError ((f i).classSize (mark i)+A.halves i)
        (A.seedEdges i+2*A.halves i+1-((f i).classSize (mark i)+A.halves i))
        (F.toAlphaIndexing.vertex (A.parent r i)).isLeft|≤(c:ℝ)/2 := by
    have hc := class_le i
    have he := prepared_class_difference (A.seedEdges i) ((f i).classSize (mark i))
      (A.halves i) c hc (A.seed_order_le i)
    have hn : A.seedEdges i+2*A.halves i+1-((f i).classSize (mark i)+A.halves i)=
        A.seedEdges i+1-(f i).classSize (mark i)+A.halves i := by omega
    rw [hn]
    unfold Discrepancy.markedError
    split_ifs
    · exact he
    · have hh : (((A.seedEdges i+1-(f i).classSize (mark i)+A.halves i:ℕ):ℝ)-
          (((f i).classSize (mark i)+A.halves i:ℕ):ℝ))/2=
        -(((((f i).classSize (mark i)+A.halves i:ℕ):ℝ)-
          ((A.seedEdges i+1-(f i).classSize (mark i)+A.halves i:ℕ):ℝ))/2) := by ring
      rw [hh,abs_neg]
      exact he
  have hroom : ∀ i,4*Discrepancy.boundaryAllowance (hi-lo) c+9*c+8≤
      (f i).classSize (mark i)+A.halves i := by
    intro i
    rw [hE]
    exact A.marked_width_room b short spread hbc hshort (fun i => (hL i).1) i
  obtain ⟨hp,hg⟩ := NestedPacket.exists_seed_packet_graceful_of_width_bounds
    F f (A.parent r) mark A.halves c lo hi (A.seed_order_le)
    (fun i => by rw [hE]; exact (hF (r i)).2.1)
    (fun i => by rw [hE]; exact (hF (r i)).2.2)
    hroom hlo hhi hr herr
  have htip : A.tip=(fun i => pendantTip (2*A.halves i) (hp i)) := by
    funext i
    exact pendantEnd_eq_tip _ _ (hp i)
  change Graceful (packetGraph A.Vertex A.pieces (A.parent r) A.tip)
  rw [htip]
  exact hg

end Preparation
end ExactPath.StarConnector
