import ExactPath.DecoratedSparsePath
import ExactPath.DecoratedSparseParentKinds

namespace ExactPath.DecoratedSparse
open PacketContraction DecoratedContraction
attribute [local instance] Classical.propDecidable

structure SeedData where
  Vertex : Type
  graph : SimpleGraph Vertex
  edges : ℕ
  alpha : AlphaLabeling graph edges
  connected : graph.Connected
  mark : Vertex

def smallOrder (b : Bool) : ℕ := if b then 1 else 2

 theorem smallOrder_pos (b : Bool) : 0<smallOrder b := by cases b <;> decide
 theorem smallOrder_le (b : Bool) : smallOrder b≤2 := by cases b <;> decide

noncomputable def smallSeed (b : Bool) : SeedData := by
  let n := smallOrder b
  have hn : 0<n := smallOrder_pos b
  have he : AllowedPathEndpoint n 0 := by
    dsimp [n,smallOrder,AllowedPathEndpoint]
    cases b <;> simp
  exact ⟨Fin n,SimpleGraph.pathGraph n,n-1,
    (exists_alpha_labeling_path n 0 he).choose,(pathGraph_isTree n hn).connected,⟨0,hn⟩⟩

noncomputable def originalSeed {I : Type} (V : I → Type) (G : ∀i,SimpleGraph (V i))
    (m : I → ℕ) (a : ∀i,AlphaLabeling (G i) (m i)) (conn : ∀i,(G i).Connected)
    (i : I) (r : V i) : SeedData := ⟨V i,G i,m i,a i,conn i,r⟩

variable {I : Type} [DecidableEq I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ) (hk : ∀e,3≤k e)
    (V : I → Type) (G : ∀i,SimpleGraph (V i)) (m : I → ℕ)
    (a : ∀i,AlphaLabeling (G i) (m i)) (conn : ∀i,(G i).Connected)
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val) (bit : Piece k → Bool)

/-- Seed choices depend only on original components, fixed piece locations,
and parity. They are independent of all future tail lengths. -/
noncomputable def pieceSeed (p : Piece k) : SeedData :=
  if p.2.val+1=k p.1 then originalSeed V G m a conn p.1.val (childPort p.1)
  else if p.1=central ∧ p.2.val=0 then
    originalSeed V G m a conn (E.parent central.val) (parentPort central)
  else smallSeed (bit p)

noncomputable def ordinarySeedLast (p : Piece k) (hl : p.2.val+1≠k p.1)
    (hf : ¬(p.1=central ∧ p.2.val=0)) :
    (pieceSeed E central k V G m a conn parentPort childPort bit p).Vertex :=
  Eq.mp (congrArg SeedData.Vertex (show smallSeed (bit p)=
    pieceSeed E central k V G m a conn parentPort childPort bit p by
      simp only [pieceSeed,hl,ite_false,hf]))
    (pathLast (smallOrder_pos (bit p)))

noncomputable def childSeedVertex (e : {i : I // i≠root}) (i : Fin (k e))
    (hi : i.val+1=k e) (v : V e.val) :
    (pieceSeed E central k V G m a conn parentPort childPort bit ⟨e,i⟩).Vertex :=
  Eq.mp (congrArg SeedData.Vertex (show originalSeed V G m a conn e.val (childPort e)=
    pieceSeed E central k V G m a conn parentPort childPort bit ⟨e,i⟩ by
      simp only [pieceSeed,hi,ite_true])) v

noncomputable def rootSeedVertex (i : Fin (k central)) (hi : i.val=0)
    (v : V (E.parent central.val)) :
    (pieceSeed E central k V G m a conn parentPort childPort bit ⟨central,i⟩).Vertex := by
  have hl : i.val+1≠k central := by have := hk central; omega
  exact Eq.mp (congrArg SeedData.Vertex (show originalSeed V G m a conn (E.parent central.val) (parentPort central)=
    pieceSeed E central k V G m a conn parentPort childPort bit ⟨central,i⟩ by
      simp only [pieceSeed,hl,ite_false]
      simp only [hi,eq_self_iff_true,and_self,ite_true])) v

include hc in
/-- Every original seed vertex has a fixed embedding into the seed chosen at
its marked quotient location; no tail width participates. -/
noncomputable def seedVertex (i : I) (v : V i) :
    (pieceSeed E central k V G m a conn parentPort childPort bit (seedPiece central k hk i)).Vertex := by
  classical
  let F := fun p => (pieceSeed E central k V G m a conn parentPort childPort bit p).Vertex
  by_cases hi : i=root
  · have he : seedPiece central k hk i=⟨central,⟨0,by have := hk central; omega⟩⟩ := by
      rw [hi,seedPiece_root]
    exact Eq.mp (congrArg F he.symm)
      (rootSeedVertex E central k hk V G m a conn parentPort childPort bit _ rfl
        (Eq.mp (congrArg V (hi.trans hc.symm)) v))
  · have he := seedPiece_nonroot central k hk ⟨i,hi⟩
    exact Eq.mp (congrArg F he.symm)
      (childSeedVertex E central k V G m a conn parentPort childPort bit ⟨i,hi⟩ _
        (by change k ⟨i,hi⟩-1+1=k ⟨i,hi⟩; have := hk ⟨i,hi⟩; omega) v)

end ExactPath.DecoratedSparse
