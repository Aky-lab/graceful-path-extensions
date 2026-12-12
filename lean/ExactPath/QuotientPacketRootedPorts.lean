import ExactPath.QuotientPacketBands
import ExactPath.QuotientPacketGraph

namespace ExactPath.QuotientPacket

variable {I : Type*} {Q : SimpleGraph I} {r : I}
  (E : RootedEdgeEncoding Q r) (V : I → Type*)
  (entry : ∀ i, i≠r → V i) (exitPort : ∀ i, i≠r → V (E.parent i))

/-- All original edge identities retained, oriented from the actual rooted
parent. Reused endpoints require no special cases. -/
noncomputable def rootedPorts : Ports Q V where
  left e := let v := E.edgeEquiv.symm e; ⟨E.parent v.val,exitPort v.val v.property⟩
  right e := let v := E.edgeEquiv.symm e; ⟨v.val,entry v.val v.property⟩
  endpoints e := congrArg Subtype.val (E.edgeEquiv.apply_symm_apply e)

@[simp] theorem rootedPorts_left (v : {i : I // i≠r}) :
    (rootedPorts E V entry exitPort).left (E.edge v) =
      ⟨E.parent v.val,exitPort v.val v.property⟩ := by
  change (fun v : {i : I // i≠r} => (⟨E.parent v.val,exitPort v.val v.property⟩ : Σ i,V i))
    (E.edgeEquiv.symm (E.edgeEquiv v)) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem rootedPorts_right (v : {i : I // i≠r}) :
    (rootedPorts E V entry exitPort).right (E.edge v) =
      ⟨v.val,entry v.val v.property⟩ := by
  change (fun v : {i : I // i≠r} => (⟨v.val,entry v.val v.property⟩ : Σ i,V i))
    (E.edgeEquiv.symm (E.edgeEquiv v)) = _
  rw [Equiv.symm_apply_apply]

 theorem nat_dist_cast (a b : ℕ) :
    (Nat.dist a b : ℤ)=|(a : ℤ)-b| := by
  unfold Nat.dist
  rw [abs_eq_max_neg]
  omega

 theorem prefix_sum_mono (l : List ℕ) {i j : ℕ} (hij : i≤j) :
    (l.take i).sum≤(l.take j).sum := by
  have hh : (l.take j).sum=(l.take i).sum+((l.drop i).take (j-i)).sum := by
    conv_lhs => rw [show j=i+(j-i) by omega,List.take_add,List.sum_append]
  omega

end ExactPath.QuotientPacket
