import ExactPath.RootedEdgeEncoding
import ExactPath.QuotientPacketPath
import ExactPath.QuotientPacketBridge

namespace ExactPath.QuotientPacket

universe u v
variable {I : Type u} {Q : SimpleGraph I} {r : I}

/-- Compress the topological numbering to the actual vertex count, without
changing a single parent or edge. -/
 theorem exists_bounded_encoding [Fintype I] (E : RootedEdgeEncoding Q r) :
    ∃ F : RootedEdgeEncoding Q r, F.parent=E.parent ∧
      ∀ v, F.rank v < Fintype.card I := by
  classical
  obtain ⟨e,he⟩ := E.exists_topologicalEnumeration
  let k : I → ℕ := fun v => (e.symm v).val
  have hk : Function.Injective k := fun _ _ h => e.symm.injective (Fin.ext h)
  have hroot : k r=0 := by
    have hb := (e.symm r).isLt
    by_contra hn
    have hp : 0 < k r := by omega
    let z : Fin (Fintype.card I) := ⟨0,by omega⟩
    have hz : z < e.symm r := hp
    have hh := he hz
    change E.rank (e z) < E.rank (e (e.symm r)) at hh
    rw [Equiv.apply_symm_apply,E.root_rank] at hh
    omega
  have hparent (v : I) (hv : v≠r) : k (E.parent v)<k v := by
    have hh := E.parent_lt v hv
    by_contra hn
    have hj : e.symm v ≤ e.symm (E.parent v) := by
      change k v ≤ k (E.parent v)
      omega
    have hm := he.monotone hj
    change E.rank (e (e.symm v)) ≤ E.rank (e (e.symm (E.parent v))) at hm
    simp only [Equiv.apply_symm_apply] at hm
    omega
  let F : RootedEdgeEncoding Q r :=
    { E with
      rank := k
      rank_injective := hk
      root_rank := hroot
      parent_lt := hparent }
  refine ⟨F, rfl, ?_⟩
  intro v
  exact (e.symm v).isLt

variable (E : RootedEdgeEncoding Q r) (S : I → Type v)
  (root : S r) (step : ∀ v, v≠r → S (E.parent v) → S v)

/-- Actual deterministic root-to-child propagation. Recursive calls only use
the parent, so unrelated branches contribute no error or compatibility premise. -/
noncomputable def propagate : ∀ v, S v := by
  classical
  exact (measure E.rank).wf.fix (fun v rec =>
    if hv : v=r then hv.symm ▸ root else step v hv (rec (E.parent v) (E.parent_lt v hv)))

 theorem propagate_root : propagate E S root step r = root := by
  rw [propagate,WellFounded.fix_eq]
  simp

 theorem propagate_child (v : I) (hv : v≠r) :
    propagate E S root step v = step v hv (propagate E S root step (E.parent v)) := by
  rw [propagate,WellFounded.fix_eq]
  simp only [dif_neg hv]

/-- Dependent local choices produce one global consistent assignment. The
relation may include literal bridge distances, bands, and endpoint margins. -/
 theorem exists_propagation (R : ∀ v, S (E.parent v) → S v → Prop)
    (next : ∀ v (_hv : v≠r) (parent : S (E.parent v)), ∃ child, R v parent child) :
    ∃ state : ∀ v, S v, state r=root ∧
      ∀ v, v≠r → R v (state (E.parent v)) (state v) := by
  classical
  let step : ∀ v, v≠r → S (E.parent v) → S v :=
    fun v hv parent => Classical.choose (next v hv parent)
  refine ⟨propagate E S root step,propagate_root E S root step,?_⟩
  intro v hv
  rw [propagate_child E S root step v hv]
  exact Classical.choose_spec (next v hv (propagate E S root step (E.parent v)))

end ExactPath.QuotientPacket
