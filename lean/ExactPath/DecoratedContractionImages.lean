import ExactPath.DecoratedContractionLocations
import ExactPath.DecoratedContractionRanges

namespace ExactPath.DecoratedContraction
attribute [local instance] Classical.propDecidable
universe v
variable {I : Type} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (positive : ∀e,0<length e) (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ) (w : ∀e,Fin (k e) → ℕ)
    (hw : ∀e i,0<w e i)
    (hsum : ∀e,∑i,w e i=PacketContraction.centralLengths (packetData E length) central e)
    (V : I → Type v) (G : ∀i,SimpleGraph (V i))
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val)

def forgetSource : Vertex V length → SpineVertex length
  | .inl x => .inl ⟨x.1,PUnit.unit⟩
  | .inr x => .inr x

 theorem sourceVertexEquiv_forget (x : Σs,sourceFiber V length s) :
    forgetSource length V (sourceVertexEquiv V length x)=x.1 := by
  rcases x with ⟨s,x⟩
  cases s with
  | inl s => rcases s with ⟨i,u⟩; cases u; rfl
  | inr s => rfl

 theorem packetReassemble_forget (p : Piece k) (x : Fin (w p.1 p.2))
    (v : packetFiber E length positive central hc k w hw hsum V ⟨p,x⟩) :
    forgetSource length V (packetReassembleIso E length positive central hc k w hw hsum
      V G parentPort childPort ⟨p,⟨x,v⟩⟩)=
      packetSpineIso E length positive central hc k w hw hsum ⟨p,x⟩ := by
  exact sourceVertexEquiv_forget length V _

/-- Each computed component is an induced subgraph of the literal original
seed-and-connector graph, retaining its actual source vertex IDs. -/
noncomputable def componentEmbedding (p : Piece k) :
    packetPieceGraph E length positive central hc k w hw hsum V G parentPort childPort p ↪g
      graph E V G parentPort childPort length where
  toFun x := packetReassembleIso E length positive central hc k w hw hsum
    V G parentPort childPort ⟨p,x⟩
  inj' := by
    intro x y h
    have hh := (packetReassembleIso E length positive central hc k w hw hsum
      V G parentPort childPort).injective h
    exact eq_of_heq (Sigma.mk.inj hh).2
  map_rel_iff' := by
    intro x y
    change (graph E V G parentPort childPort length).Adj
      (packetReassembleIso E length positive central hc k w hw hsum V G parentPort childPort ⟨p,x⟩)
      (packetReassembleIso E length positive central hc k w hw hsum V G parentPort childPort ⟨p,y⟩) ↔ _
    rw [(packetReassembleIso E length positive central hc k w hw hsum
      V G parentPort childPort).map_adj_iff]
    exact QuotientPacket.graph_adj_same _ _ _ _ _ _ _

 theorem component_range_iff (p : Piece k) (z : Vertex V length) :
    z ∈ Set.range (componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort p) ↔
    ∃ x : Fin (w p.1 p.2),packetSpineIso E length positive central hc k w hw hsum ⟨p,x⟩=
      forgetSource length V z := by
  constructor
  · rintro ⟨⟨x,v⟩,rfl⟩
    exact ⟨x,(packetReassemble_forget E length positive central hc k w hw hsum V G parentPort childPort p x v).symm⟩
  · rintro ⟨x,hx⟩
    obtain ⟨⟨p',y,v⟩,rfl⟩ := (packetReassembleIso E length positive central hc k w hw hsum
      V G parentPort childPort).surjective z
    rw [packetReassemble_forget] at hx
    have he := (packetSpineIso E length positive central hc k w hw hsum).injective hx
    have hp := congrArg Sigma.fst he
    change p=p' at hp
    subst p'
    exact ⟨⟨y,v⟩,rfl⟩

 theorem component_range_root (e : {i : I // i≠root}) (i : Fin (k e)) (v : V root) :
    (.inl ⟨root,v⟩ : Vertex V length) ∈ Set.range
      (componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort ⟨e,i⟩) ↔
      e=central ∧ i.val=0 := by
  rw [component_range_iff]
  change (∃ x,packetSpineIso E length positive central hc k w hw hsum ⟨⟨e,i⟩,x⟩=
    .inl ⟨root,PUnit.unit⟩) ↔ _
  simp only [packetSpine_root_iff]
  constructor
  · rintro ⟨x,he,hi,_⟩; exact ⟨he,hi⟩
  · rintro ⟨he,hi⟩; exact ⟨⟨0,hw e i⟩,he,hi,rfl⟩

 theorem component_range_child (e f : {i : I // i≠root}) (i : Fin (k e)) (v : V f.val) :
    (.inl ⟨f.val,v⟩ : Vertex V length) ∈ Set.range
      (componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort ⟨e,i⟩) ↔
      e=f ∧ i.val+1=k e := by
  rw [component_range_iff]
  change (∃ x,packetSpineIso E length positive central hc k w hw hsum ⟨⟨e,i⟩,x⟩=
    .inl ⟨f.val,PUnit.unit⟩) ↔ _
  simp only [packetSpine_child_iff]
  constructor
  · rintro ⟨x,he,hi,_⟩; exact ⟨he,hi⟩
  · rintro ⟨he,hi⟩
    exact ⟨⟨w e i-1,by have := hw e i; omega⟩,he,hi,by dsimp only; have := hw e i; omega⟩

 theorem component_range_internal (e f : {i : I // i≠root}) (i : Fin (k e)) (j : Fin (length f)) :
    (.inr ⟨f,j⟩ : Vertex V length) ∈ Set.range
      (componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort ⟨e,i⟩) ↔
      e=f ∧ PacketContraction.packetPrefix (w e) i≤j.val+(if f=central then 1 else 0) ∧
        j.val+(if f=central then 1 else 0)<PacketContraction.packetPrefix (w e) i+w e i := by
  classical
  rw [component_range_iff]
  change (∃ x,packetSpineIso E length positive central hc k w hw hsum ⟨⟨e,i⟩,x⟩=.inr ⟨f,j⟩) ↔ _
  simp only [packetSpine_internal_iff]
  constructor
  · rintro ⟨x,he,hx⟩
    have hb := x.isLt
    exact ⟨he,by omega,by omega⟩
  · rintro ⟨he,hl,hu⟩
    refine ⟨⟨j.val+(if f=central then 1 else 0)-PacketContraction.packetPrefix (w e) i,by omega⟩,he,?_⟩
    dsimp only
    omega

end ExactPath.DecoratedContraction
