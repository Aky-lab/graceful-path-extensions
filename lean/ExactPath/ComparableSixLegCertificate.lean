import ExactPath.PacketContractionTopology

namespace ExactPath.ComparableSixLeg

/-- The exact count vector used in the source's unconditional six-leg example. -/
def counts : Fin 6 → ℕ := ![1,1,2,3,4,5]
abbrev skeleton : PacketContraction.Skeleton where
  Group := Fin 6
  parent i := if i=0 then none else some (0,false)
  parent_ne := by
    intro e f b h
    by_cases he : e=0
    · simp [he] at h
    · simp only [he,if_false,Option.some.injEq,Prod.mk.injEq] at h
      exact h.1 ▸ he

def graph : SimpleGraph (Σ i : Fin 6,Fin (counts i)) := skeleton.graph counts

instance : DecidableRel graph.Adj := fun x y => by
  change Decidable
    ((x.1=y.1 ∧ (x.2.val+1=y.2.val ∨ y.2.val+1=x.2.val)) ∨
    (∃ b, skeleton.parent y.1=some (x.1,b) ∧ PacketContraction.Skeleton.atEnd x.2 b ∧ y.2.val=0) ∨
    (∃ b, skeleton.parent x.1=some (y.1,b) ∧ PacketContraction.Skeleton.atEnd y.2 b ∧ x.2.val=0))
  unfold PacketContraction.Skeleton.atEnd skeleton
  infer_instance

def first : Fin 6 → ℕ := ![0,1,2,4,7,11]
def order : Fin 16 → Fin 16 := ![13,2,5,6,3,12,9,1,14,0,15,8,10,4,11,7]

def index (v : Σ i : Fin 6,Fin (counts i)) : Fin 16 :=
  ⟨first v.1+v.2.val, by
    have hh : ∀ i : Fin 6,first i+counts i≤16 := by decide
    have := hh v.1
    have := v.2.isLt
    omega⟩

def label (v : Σ i : Fin 6,Fin (counts i)) : Fin 16 := order (index v)

 theorem label_bijective : Function.Bijective label := by decide
 theorem edge_bounds : ∀ e : graph.edgeSet,
    0<edgeLength (fun v => (label v).val) e.val ∧
    edgeLength (fun v => (label v).val) e.val≤15 := by decide

def color (e : graph.edgeSet) : Fin 15 :=
  ⟨edgeLength (fun v => (label v).val) e.val-1,by
    have := edge_bounds e
    omega⟩

 theorem color_bijective : Function.Bijective color := by decide

/-- Kernel-checked literal graceful order (13,2,5,6,3,12,9,1,14,0,15,8,10,4,11,7).
No external search output is trusted. -/
noncomputable def labeling : GracefulLabeling graph 15 where
  label := Equiv.ofBijective label label_bijective
  colors := Equiv.ofBijective color color_bijective
  edge_length e := by
    change edgeLength (fun v => (label v).val) e.val= (color e).val+1
    have := (edge_bounds e).1
    simp only [color]
    omega

 theorem graceful : Graceful graph := ⟨15,⟨labeling⟩⟩

end ExactPath.ComparableSixLeg
