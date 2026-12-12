import ExactPath.QuotientPacketReindex
import ExactPath.QuotientPacketRootedPorts

namespace ExactPath.QuotientPacket

universe u v w
variable {I : Type u} {Q : SimpleGraph I} {V : I → Type v} {W : I → Type w}

def sigmaMap (f : ∀ i,V i → W i) : (Σ i,V i) → Σ i,W i := fun ⟨i,x⟩ => ⟨i,f i x⟩

def Ports.map (p : Ports Q V) (f : ∀ i,V i → W i) : Ports Q W where
  left e := sigmaMap f (p.left e)
  right e := sigmaMap f (p.right e)
  endpoints e := p.endpoints e

 theorem ports_ext {p q : Ports Q V} (hl : p.left=q.left) (hr : p.right=q.right) : p=q := by
  cases p
  cases q
  cases hl
  cases hr
  rfl

 theorem ports_graph_eq (G : ∀ i,SimpleGraph (V i)) {p q : Ports Q V}
    (hp : ∀ e,s(p.left e,p.right e)=s(q.left e,q.right e)) :
    graph Q V G p=graph Q V G q := by
  have hh : endpoints Q V G p=endpoints Q V G q := by
    funext e
    cases e with
    | inl e => rfl
    | inr e => exact hp e
  unfold graph
  rw [hh]

/-- Any orientation of actual quotient edges can be presented by its rooted
parent incidences, without changing the unordered endpoints. -/
 theorem exists_rooted_ports {r : I} (E : RootedEdgeEncoding Q r) (p : Ports Q V) :
    ∃ entry : ∀ i,i≠r → V i, ∃ exitPort : ∀ i,i≠r → V (E.parent i),
      ∀ v : {i : I // i≠r},
        s(p.left (E.edge v),p.right (E.edge v))=
          s((⟨E.parent v.val,exitPort v.val v.property⟩ : Σ i,V i),⟨v.val,entry v.val v.property⟩) := by
  classical
  have localChoice (v : {i : I // i≠r}) : ∃ x : V (E.parent v.val), ∃ y : V v.val,
      s(p.left (E.edge v),p.right (E.edge v))=s((⟨E.parent v.val,x⟩ : Σ i,V i),⟨v.val,y⟩) := by
    have hh := p.endpoints (E.edge v)
    rcases hx : p.left (E.edge v) with ⟨i,x⟩
    rcases hy : p.right (E.edge v) with ⟨j,y⟩
    change s((p.left (E.edge v)).fst,(p.right (E.edge v)).fst)=s(E.parent v.val,v.val) at hh
    simp only [hx,hy,Sym2.eq_iff] at hh
    rcases hh with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · subst i; subst j
      exact ⟨x,y,rfl⟩
    · subst i; subst j
      exact ⟨y,x,Sym2.eq_swap⟩
  choose x y hxy using localChoice
  exact ⟨fun i hi => y ⟨i,hi⟩,fun i hi => x ⟨i,hi⟩,hxy⟩

 theorem map_rooted_ports_endpoints {r : I} (E : RootedEdgeEncoding Q r)
    (p : Ports Q V) (f : ∀ i,V i → W i)
    (entry : ∀ i,i≠r → V i) (exitPort : ∀ i,i≠r → V (E.parent i))
    (hp : ∀ v : {i : I // i≠r},
      s(p.left (E.edge v),p.right (E.edge v))=
        s((⟨E.parent v.val,exitPort v.val v.property⟩ : Σ i,V i),⟨v.val,entry v.val v.property⟩))
    (e : Q.edgeSet) :
    s((p.map f).left e,(p.map f).right e)=
      s((rootedPorts E W (fun i hi => f i (entry i hi))
          (fun i hi => f (E.parent i) (exitPort i hi))).left e,
        (rootedPorts E W (fun i hi => f i (entry i hi))
          (fun i hi => f (E.parent i) (exitPort i hi))).right e) := by
  obtain ⟨v,rfl⟩ := E.edge_surjective e
  rw [rootedPorts_left,rootedPorts_right]
  exact congrArg (Sym2.map (sigmaMap f)) (hp v)

variable {J : Type*} (d : I ≃ J)

 theorem sigmaMap_reindex (f : ∀ i,V i → W i) (x : Σ i,V i) :
    (Equiv.sigmaCongrLeft (β := W) d.symm).symm (sigmaMap f x) =
      sigmaMap (fun j => f (d.symm j)) ((Equiv.sigmaCongrLeft (β := V) d.symm).symm x) := by
  obtain ⟨⟨j,x⟩,rfl⟩ := (Equiv.sigmaCongrLeft (β := V) d.symm).surjective x
  rw [Equiv.symm_apply_apply]
  change (Equiv.sigmaCongrLeft (β := W) d.symm).symm
    ((Equiv.sigmaCongrLeft (β := W) d.symm) ⟨j,f (d.symm j) x⟩)=_
  rw [Equiv.symm_apply_apply]
  rfl

 theorem reindexedPorts_map (p : Ports Q V) (f : ∀ i,V i → W i) :
    reindexedPorts Q d W (p.map f)=
      (reindexedPorts Q d V p).map (fun j => f (d.symm j)) := by
  apply ports_ext
  · funext e
    exact sigmaMap_reindex d f (p.left ((quotientIso Q d).mapEdgeSet e))
  · funext e
    exact sigmaMap_reindex d f (p.right ((quotientIso Q d).mapEdgeSet e))

end ExactPath.QuotientPacket
