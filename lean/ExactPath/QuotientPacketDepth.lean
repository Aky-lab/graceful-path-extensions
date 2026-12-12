import ExactPath.Basic

namespace ExactPath.QuotientPacket

/-- Fold the physical even block `2k` onto the outer-to-inner packet depth.
The other block is its reflection in `2h+1`. -/
def foldedDepth {h : ℕ} (k : Fin (h+1)) : Fin (h+1) :=
  ⟨if 2*k.val < h+1 then 2*k.val else 2*h+1-2*k.val, by
    have := k.isLt
    split_ifs <;> omega⟩

 theorem foldedDepth_injective {h : ℕ} : Function.Injective (@foldedDepth h) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hv := congrArg Fin.val hij
  apply Fin.ext
  dsimp [foldedDepth] at hv
  split_ifs at hv <;> omega

noncomputable def foldedDepthEquiv (h : ℕ) : Fin (h+1) ≃ Fin (h+1) :=
  Equiv.ofBijective foldedDepth
    ((Finite.injective_iff_bijective).mp foldedDepth_injective)

 theorem foldedDepth_position {h : ℕ} (k : Fin (h+1)) :
    (foldedDepth k).val = min (2*k.val) (2*h+1-2*k.val) := by
  have := k.isLt
  dsimp [foldedDepth]
  split_ifs <;> omega

variable {I : Type*} {Q : SimpleGraph I} {h : ℕ} (g : GracefulLabeling Q h)

/-- Physical packet depth is determined by the actual quotient vertex labeling. -/
noncomputable def depth : I ≃ Fin (h+1) := g.label.trans (foldedDepthEquiv h)

def evenBlock (v : I) : Fin (2*(h+1)) :=
  ⟨2*(g.label v).val, by have := (g.label v).isLt; omega⟩

def oddBlock (v : I) : Fin (2*(h+1)) :=
  ⟨2*h+1-2*(g.label v).val, by have := (g.label v).isLt; omega⟩

 theorem complementary_blocks (v : I) :
    (evenBlock g v).val + (oddBlock g v).val = 2*(h+1)-1 := by
  have := (g.label v).isLt
  dsimp [evenBlock,oddBlock]
  omega

 theorem depth_position (v : I) :
    (depth g v).val = min (evenBlock g v).val (oddBlock g v).val :=
  foldedDepth_position (g.label v)

 theorem evenBlock_parity (v : I) : (evenBlock g v).val % 2 = 0 := by
  simp [evenBlock]

 theorem oddBlock_parity (v : I) : (oddBlock g v).val % 2 = 1 := by
  have := (g.label v).isLt
  dsimp [oddBlock]
  omega

 theorem evenBlock_distance (v w : I) :
    Nat.dist (evenBlock g v).val (evenBlock g w).val =
      2 * Nat.dist (g.label v).val (g.label w).val := by
  dsimp [evenBlock]
  unfold Nat.dist
  omega

 theorem oddBlock_distance (v w : I) :
    Nat.dist (oddBlock g v).val (oddBlock g w).val =
      2 * Nat.dist (g.label v).val (g.label w).val := by
  have := (g.label v).isLt
  have := (g.label w).isLt
  dsimp [oddBlock]
  unfold Nat.dist
  omega

/-- This cut leaves exactly `colors e + 1` innermost packets. -/
def vacancyCut (e : Q.edgeSet) : Fin h := (g.colors e).rev

noncomputable def vacancyAssignment : Q.edgeSet ≃ Fin h :=
  g.colors.trans Fin.revPerm

@[simp] theorem vacancyAssignment_apply (e : Q.edgeSet) :
    vacancyAssignment g e = vacancyCut g e := rfl

 theorem vacancyCut_count (e : Q.edgeSet) :
    h - (vacancyCut g e).val = (g.colors e).val + 1 := by
  have := (g.colors e).isLt
  simp only [vacancyCut,Fin.val_rev]
  omega

 theorem vacancyCut_edgeLength (e : Q.edgeSet) :
    h - (vacancyCut g e).val = edgeLength (fun v => (g.label v).val) e.val := by
  rw [vacancyCut_count,g.edge_length]

end ExactPath.QuotientPacket
