import ExactPath.QuotientPacketPortMap

namespace ExactPath.QuotientPacket

universe u v w
variable {I : Type u} {J : Type v} {Q : SimpleGraph I} {r : I}
  (d : I ≃ J) (E : RootedEdgeEncoding Q r)
  (F : RootedEdgeEncoding (reindexedQuotient Q d) (d r))
  (hparent : ∀ j,d.symm (F.parent j)=E.parent (d.symm j))


/-- Universe-polymorphic transport of the actual parent structure. -/
def reindexedEncoding : RootedEdgeEncoding (reindexedQuotient Q d) (d r) where
  parent j := d (E.parent (d.symm j))
  rank j := E.rank (d.symm j)
  rank_injective := E.rank_injective.comp d.symm.injective
  root_rank := by simp [E.root_rank]
  parent_root := by simp [E.parent_root]
  parent_lt j hj := by
    simp only [Equiv.symm_apply_apply]
    apply E.parent_lt
    intro h
    apply hj
    simpa using congrArg d h
  adj_iff j k := by
    have hn (j : J) : d.symm j≠r ↔ j≠d r := by
      constructor
      · intro h h'; apply h; simpa using congrArg d.symm h'
      · intro h h'; apply h; simpa using congrArg d h'
    have he (i : I) (j : J) : i=d.symm j ↔ d i=j := by
      constructor
      · intro h; simpa using congrArg d h
      · intro h; simpa using congrArg d.symm h
    change Q.Adj (d.symm j) (d.symm k) ↔ _
    simpa only [hn,he] using E.adj_iff (d.symm j) (d.symm k)

 theorem reindex_nonroot (j : J) (hj : j≠d r) : d.symm j≠r := by
  intro h
  apply hj
  simpa using congrArg d h

variable (V : I → Type w) (G : ∀ i,SimpleGraph (V i))
  (entry : ∀ i,i≠r → V i) (exitPort : ∀ i,i≠r → V (E.parent i))

def reindexedEntry (j : J) (hj : j≠d r) : V (d.symm j) :=
  entry (d.symm j) (reindex_nonroot d j hj)

def reindexedExit (j : J) (hj : j≠d r) : V (d.symm (F.parent j)) :=
  (hparent j).symm ▸ exitPort (d.symm j) (reindex_nonroot d j hj)

 theorem reindexedExit_map {W : I → Type*} (f : ∀ i,V i → W i) (j : J) (hj : j≠d r) :
    reindexedExit d E F hparent W (fun i hi => f (E.parent i) (exitPort i hi)) j hj =
      f (d.symm (F.parent j)) (reindexedExit d E F hparent V exitPort j hj) := by
  have cast_apply {i k : I} (h : i=k) (x : V k) :
      (h.symm ▸ f k x)=f i (h.symm ▸ x) := by cases h; rfl
  exact cast_apply (hparent j) _

 theorem sigma_cast {i j : I} (h : i=j) (x : V j) :
    (⟨i,h.symm ▸ x⟩ : Σ i,V i)=⟨j,x⟩ := by cases h; rfl

 theorem reindexed_rooted_graph_eq :
    graph (reindexedQuotient Q d) (fun j => V (d.symm j)) (fun j => G (d.symm j))
      (rootedPorts F _ (reindexedEntry d V entry) (reindexedExit d E F hparent V exitPort)) =
    graph (reindexedQuotient Q d) (fun j => V (d.symm j)) (fun j => G (d.symm j))
      (reindexedPorts Q d V (rootedPorts E V entry exitPort)) := by
  apply ports_graph_eq
  intro e
  obtain ⟨⟨j,hj⟩,rfl⟩ := F.edge_surjective e
  have he : (quotientIso Q d).mapEdgeSet (F.edge ⟨j,hj⟩)=
      E.edge ⟨d.symm j,reindex_nonroot d j hj⟩ := by
    apply Subtype.ext
    change s(d.symm (F.parent j),d.symm j)=s(E.parent (d.symm j),d.symm j)
    rw [hparent j]
  apply Sym2.map.injective (Equiv.sigmaCongrLeft (β := V) d.symm).injective
  rw [Sym2.map_mk,Sym2.map_mk,rootedPorts_left,rootedPorts_right]
  simp only [reindexedPorts,Equiv.apply_symm_apply,he,rootedPorts_left,rootedPorts_right]
  change s((⟨d.symm (F.parent j),reindexedExit d E F hparent V exitPort j hj⟩ : Σ i,V i),
    ⟨d.symm j,reindexedEntry d V entry j hj⟩)=_
  rw [show (⟨d.symm (F.parent j),reindexedExit d E F hparent V exitPort j hj⟩ : Σ i,V i)=
    ⟨E.parent (d.symm j),exitPort (d.symm j) (reindex_nonroot d j hj)⟩ from
      sigma_cast V (hparent j) _]
  rfl

/-- Named rooted packet transport preserving incoming and outgoing identities. -/
noncomputable def rootedReindexedGraphIso :
    graph (reindexedQuotient Q d) (fun j => V (d.symm j)) (fun j => G (d.symm j))
      (rootedPorts F _ (reindexedEntry d V entry) (reindexedExit d E F hparent V exitPort)) ≃g
    graph Q V G (rootedPorts E V entry exitPort) :=
  (reindexed_rooted_graph_eq d E F hparent V G entry exitPort).symm ▸
    reindexedGraphIso Q d V G (rootedPorts E V entry exitPort)

end ExactPath.QuotientPacket
