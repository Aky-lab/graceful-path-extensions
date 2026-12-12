import ExactPath.ValleyPatternSpine

/-! # Extending an actual spine to a pendant leaf -/
namespace ExactPath.ValleyPattern
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G)

/-- Add the actual pendant edge at the first endpoint to the source path. -/
noncomputable def extendLeft (v : P.Off) (hv : P.attachment G v = P.left) : Spine G where
  left := v.val
  right := P.right
  walk := .cons ((congrArg (fun z : V => G.Adj v.val z) hv).mp (P.attachment_adj G v)) P.walk
  simple := P.simple.cons v.property
  pendant := by
    intro y hy
    have hn : y ∉ P.walk.support := by
      intro hh
      apply hy
      exact List.mem_cons_of_mem v.val hh
    obtain ⟨x,hx,ha,hu⟩ := P.pendant y hn
    exact ⟨x,List.mem_cons_of_mem v.val hx,ha,hu⟩

/-- The newly included endpoint is an actual leaf of the original graph. -/
theorem extendLeft_degree (v : P.Off) (hv : P.attachment G v = P.left) :
    G.degree (extendLeft G P v hv).left = 1 := by
  classical
  exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    ⟨P.attachment G v,P.attachment_adj G v,fun y hy => P.neighbor_eq_attachment G v hy⟩

/-- Reversing the actual spine changes no outside pendant condition. -/
def reverseSpine : Spine G where
  left := P.right
  right := P.left
  walk := P.walk.reverse
  simple := P.simple.reverse
  pendant := by simpa using P.pendant

/-- Every remaining side arm is an old side arm, with its old actual
attachment. Thus endpoint extension only deletes arm entries. -/
theorem extendLeft_pendant_inherited (v : P.Off) (hv : P.attachment G v = P.left)
    (w : (extendLeft G P v hv).Off) :
    ∃ u : P.Off, u.val = w.val ∧
      P.attachment G u = (extendLeft G P v hv).attachment G w := by
  have hn : w.val ∉ P.walk.support := by
    intro hh
    exact w.property (List.mem_cons_of_mem v.val hh)
  let u : P.Off := ⟨w.val,hn⟩
  refine ⟨u,rfl,?_⟩
  exact ((extendLeft G P v hv).neighbor_eq_attachment G w (P.attachment_adj G u))

end ExactPath.ValleyPattern
