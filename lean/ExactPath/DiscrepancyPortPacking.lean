import ExactPath.DiscrepancyPortGeometry
import ExactPath.PhysicalBlockGeometry

namespace ExactPath.NestedPacket
open scoped BigOperators

/-- Boundary viewed from the central parent's outside extreme. -/
def portBoundary {h : ℕ} (a b : Fin (h+1) → ℕ) (i : Fin h) (parentLow : Bool) : ℕ :=
  if (i.val+1)%2=0 then
    if parentLow then blockPrefix a i.succ else blockPrefix b i.succ
  else
    if parentLow then rightBlockStart a b i.succ else rightBlockStart b a i.succ

def indexedClassSize {a b : ℕ} : Fin a ⊕ Fin b → ℕ :=
  Sum.elim (fun _ => a) (fun _ => b)

universe u
variable {h : ℕ} {V : Fin (h+1) → Type u} {G : ∀ i, SimpleGraph (V i)}
  {a b : Fin (h+1) → ℕ} (f : ∀ i, AlphaIndexing (G i) (a i) (b i))

/-- The four rank orientations combine to an actual bridge-distance equation.
Inputs specify only endpoint band, outward margin, and the scalar boundary sum. -/
theorem port_distance_of_margin (r : V 0) (i : Fin h) (w : V i.succ) (d ρ : ℕ)
    (hs : ((f i.succ).vertex w).isLeft =
      if (i.val+1)%2=0 then ((f 0).vertex r).isLeft else !((f 0).vertex r).isLeft)
    (hm : classIndex ((f i.succ).vertex w) =
      if (i.val+1)%2=0 then ρ else indexedClassSize ((f i.succ).vertex w)-1-ρ)
    (hρ : ρ < indexedClassSize ((f i.succ).vertex w))
    (he : portBoundary a b i ((f 0).vertex r).isLeft+ρ =
      classIndex ((f 0).vertex r)+d) :
    Nat.dist (vertexRank f ⟨0,r⟩).val (vertexRank f ⟨i.succ,w⟩).val=d := by
  cases hr : (f 0).vertex r with
  | inl x =>
    cases hw : (f i.succ).vertex w with
    | inl y =>
      have hp : (i.val+1)%2=0 := by
        by_contra hp
        simp [hr,hw,hp] at hs
      simp only [hw,classIndex,Sum.elim_inl,hp,if_true] at hm
      simp [portBoundary,hr,hp,classIndex] at he
      exact port_low_low f r i.succ w x y d ρ hr hw hm he
    | inr y =>
      have hp : ¬(i.val+1)%2=0 := by
        intro hp
        simp [hr,hw,hp] at hs
      simp [hw,classIndex,indexedClassSize,hp] at hm hρ
      simp [portBoundary,hr,hp,classIndex] at he
      exact port_low_high f r i.succ w x y d ρ hr hw (by omega) he
  | inr x =>
    cases hw : (f i.succ).vertex w with
    | inl y =>
      have hp : ¬(i.val+1)%2=0 := by
        intro hp
        simp [hr,hw,hp] at hs
      simp [hw,classIndex,indexedClassSize,hp] at hm hρ
      simp [portBoundary,hr,hp,classIndex] at he
      exact port_high_low f r i.succ w x y d ρ hr hw (by omega) he
    | inr y =>
      have hp : (i.val+1)%2=0 := by
        by_contra hp
        simp [hr,hw,hp] at hs
      simp only [hw,classIndex,Sum.elim_inr,hp,if_true] at hm
      simp [portBoundary,hr,hp,classIndex] at he
      exact port_high_high f r i.succ w x y d ρ hr hw hm he

/-- Build the global graceful labeling from locally prescribed bands/margins.
In particular the caller does not supply bridge-distance equations. -/
noncomputable def gracefulPackingOfMargins (r : Fin h → V 0) (w : ∀ i : Fin h, V i.succ)
    (ρ : Fin h → ℕ)
    (hs : ∀ i, ((f i.succ).vertex (w i)).isLeft =
      if (i.val+1)%2=0 then ((f 0).vertex (r i)).isLeft else !((f 0).vertex (r i)).isLeft)
    (hm : ∀ i, classIndex ((f i.succ).vertex (w i)) =
      if (i.val+1)%2=0 then ρ i else indexedClassSize ((f i.succ).vertex (w i))-1-ρ i)
    (hρ : ∀ i, ρ i < indexedClassSize ((f i.succ).vertex (w i)))
    (he : ∀ i, portBoundary a b i ((f 0).vertex (r i)).isLeft+ρ i =
      classIndex ((f 0).vertex (r i))+
        innerOrder (fun j => a j+b j) (physicalVacancyAssignment h i).castSucc) :
    GracefulLabeling (packetGraph V G r w) ((∑ i,(a i+b i))-1) :=
  gracefulPacking f r w (physicalVacancyAssignment h)
    (fun i => port_distance_of_margin f (r i) i (w i) _ (ρ i) (hs i) (hm i) (hρ i) (he i))

end ExactPath.NestedPacket
