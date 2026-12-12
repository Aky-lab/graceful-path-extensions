import ExactPath.ValleyPatternSpine

/-! # Actual source conditions at side-arm junctions -/
namespace ExactPath.ValleyPattern
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G)

 theorem attachment_ne_left (hlen : 0 < P.walk.length) (hleaf : G.degree P.left = 1)
    (v : P.Off) : P.attachment G v ≠ P.left := by
  classical
  intro he
  have hv : G.Adj P.left v.val := by
    exact (congrArg (fun z : V => G.Adj z v.val) he).mp (P.attachment_adj G v).symm
  have hp : G.Adj P.left (P.walk.getVert 1) := by
    simpa using P.walk.adj_getVert_succ (i := 0) hlen
  obtain ⟨x,hx,hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hleaf
  have hvp : v.val = P.walk.getVert 1 := (hu v.val hv).trans (hu _ hp).symm
  exact v.property (hvp ▸ P.walk.getVert_mem_support 1)

 theorem attachment_ne_right (hlen : 0 < P.walk.length) (hleaf : G.degree P.right = 1)
    (v : P.Off) : P.attachment G v ≠ P.right := by
  classical
  intro he
  have hv : G.Adj P.right v.val := by
    exact (congrArg (fun z : V => G.Adj z v.val) he).mp (P.attachment_adj G v).symm
  have hp : G.Adj P.right (P.walk.reverse.getVert 1) := by
    simpa using P.walk.reverse.adj_getVert_succ (i := 0) (by simpa using hlen)
  obtain ⟨x,hx,hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hleaf
  have hvp : v.val = P.walk.reverse.getVert 1 := (hu v.val hv).trans (hu _ hp).symm
  apply v.property
  rw [hvp]
  simpa using P.walk.reverse.getVert_mem_support 1

/-- Subcubic degree and actual leaf endpoints imply that each spine junction
has at most one pendant. No unique-attachment provider is required. -/
theorem source_attachment_injective (hT : G.IsTree) (hlen : 0 < P.walk.length)
    (hl : G.degree P.left = 1) (hr : G.degree P.right = 1)
    (hdeg : ∀ x, G.degree x ≤ 3) : Function.Injective (P.attachment G) := by
  classical
  intro v w hvw
  by_contra hne
  have hneval : v.val ≠ w.val := fun h => hne (Subtype.ext h)
  let x := P.attachment G v
  obtain ⟨i,hi,hilen⟩ := P.walk.mem_support_iff_exists_getVert.mp (P.attachment_mem G v)
  have hi0 : 0 < i := by
    by_contra hn
    have hiz : i = 0 := by omega
    subst i
    simp only [SimpleGraph.Walk.getVert_zero] at hi
    exact attachment_ne_left G P hlen hl v hi.symm
  have hil : i < P.walk.length := by
    by_contra hn
    have hie : i = P.walk.length := by omega
    subst i
    simp only [SimpleGraph.Walk.getVert_length] at hi
    exact attachment_ne_right G P hlen hr v hi.symm
  let l := P.walk.getVert (i-1)
  let r := P.walk.getVert (i+1)
  have hlr : l ≠ r := by
    intro h
    have hh := P.simple.getVert_injOn (by dsimp; omega) (by dsimp; omega) h
    omega
  have hvl : v.val ≠ l := fun h => v.property (h ▸ P.walk.getVert_mem_support (i-1))
  have hvr : v.val ≠ r := fun h => v.property (h ▸ P.walk.getVert_mem_support (i+1))
  have hwl : w.val ≠ l := fun h => w.property (h ▸ P.walk.getVert_mem_support (i-1))
  have hwr : w.val ≠ r := fun h => w.property (h ▸ P.walk.getVert_mem_support (i+1))
  have hxl : G.Adj x l := by
    have hh := (P.walk.adj_getVert_succ (i := i-1) (by omega)).symm
    simpa only [show i-1+1=i by omega,hi] using hh
  have hxr : G.Adj x r := by simpa only [hi] using P.walk.adj_getVert_succ hil
  have hxv : G.Adj x v.val := (P.attachment_adj G v).symm
  have hxw : G.Adj x w.val := by
    change G.Adj (P.attachment G v) w.val
    rw [hvw]
    exact (P.attachment_adj G w).symm
  have hs : ({v.val,w.val,l,r} : Finset V) ⊆ G.neighborFinset x := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simpa using (show G.Adj x _ from by assumption)
  have hh := Finset.card_le_card hs
  have hc : 4 ≤ G.degree x := by simpa [hneval,hvl,hvr,hwl,hwr,hlr] using hh
  have hd := hdeg x
  omega

end ExactPath.ValleyPattern
