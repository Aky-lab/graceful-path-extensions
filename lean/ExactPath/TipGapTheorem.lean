import ExactPath.TipGapObstruction
import ExactPath.TipGapTree
import ExactPath.TipGapCounts
import ExactPath.TipGapAlphaOrders

/-! Public statements for the actual two-slot and three-tip obstructions.
No rooted-minimality assertion is included: the separate through-nine union
of insertion rules and the six-vertex sequential-only claim are distinct
statements and require their own complete rooted-tree enumeration. -/
namespace ExactPath.TipGap
open RegularGap

def SequentialExtension (f : GracefulLabeling tenGraph 9) : Prop :=
  ∃ h : Fin 11, ∃ t : Fin 12,
    ∃ F : GracefulLabeling oneGraph 10, ∃ H : GracefulLabeling twoGraph 11,
      (∀ v, (F.label v).val = oneRank f.label h v) ∧
      (∀ v, (H.label v).val =
        finalRank f.label (fun r => openRank t (openRank h r)) (openRank t h) t v)

def AdjacentExtension (f : GracefulLabeling tenGraph 9) : Prop :=
  ∃ x y : Fin 12, Nat.dist x.val y.val = 1 ∧
    ∃ H : GracefulLabeling twoGraph 11,
      ∀ v, (H.label v).val = finalRank f.label (openTwo x y) x y v

def SeparatedExtension (f : GracefulLabeling tenGraph 9) : Prop :=
  ∃ x y : Fin 12, 1 < Nat.dist x.val y.val ∧
    ∃ H : GracefulLabeling twoGraph 11,
      ∀ v, (H.label v).val = finalRank f.label (openTwo x y) x y v

/-- A genuine ten-vertex tree for which every initial graceful order fails both
successive one-slot and adjacent joint insertion, but separated joint insertion
succeeds. The original named vertex order may be chosen freely. -/
theorem ten_vertex_two_slot_obstruction :
    tenGraph.IsTree ∧
    (∀ f : GracefulLabeling tenGraph 9, ¬SequentialExtension f ∧ ¬AdjacentExtension f) ∧
    (∃ f : GracefulLabeling tenGraph 9, SeparatedExtension f) := by
  refine ⟨tenGraph_isTree,?_,?_⟩
  · intro f
    constructor
    · rintro ⟨h,t,F,H,hF,hH⟩
      exact ten_no_sequential f h t F H hF hH
    · rintro ⟨x,y,hxy,H,hH⟩
      exact ten_no_adjacent f x y hxy H hH
  · exact ⟨oldWitness,6,4,by decide,finalWitness,separated_witness_layout⟩

/-- The 144 joint-success tables are exactly the initial named orders that
permit separated final slots; adjacent slots have already been excluded for
all possible initial labelings. -/
theorem joint_named_table_iff_separated (t : List (Fin 10)) :
    t ∈ jointNamedTables ↔
      ∃ f : GracefulLabeling tenGraph 9, List.ofFn f.label = t ∧ SeparatedExtension f := by
  constructor
  · intro ht
    obtain ⟨f,hf,x,y,hxy,F,hF⟩ := jointNamedTables_sound ht
    refine ⟨f,hf,x,y,?_,F,hF⟩
    have hneq : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    have hno : Nat.dist x.val y.val ≠ 1 :=
      fun h => ten_no_adjacent f x y h F hF
    simp only [Nat.dist] at hno ⊢
    omega
  · rintro ⟨f,hf,x,y,hxy,F,hF⟩
    rw [← hf]
    apply jointNamedTables_complete f x y ?_ F hF
    intro h
    subst y
    simp at hxy

/-- The three exact finite totals in the named-vertex experiment. Each list's
soundness, completeness and nonduplication are separate proved theorems. -/
theorem named_order_totals :
    allNamedTables.length = 1152 ∧ firstNamedRecords.length = 384 ∧
      jointNamedTables.length = 144 :=
  ⟨named_graceful_order_count,first_named_record_count,joint_named_order_count⟩

end ExactPath.TipGap
