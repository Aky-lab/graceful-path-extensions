import ExactPath.UniformTailSeedBound
import ExactPath.AlphaOffsets

/-! Bounded alpha stubs with prescribed parity, preserving the literal old graph. -/
namespace ExactPath.StarConnector
universe u

/-- The seed data used by the many-connector construction. The label count is
fixed by the actual vertex set rather than chosen independently. -/
structure Seed {V : Type u} [Fintype V] (G : SimpleGraph V) (r : V) (c : ℕ) where
  length : ℕ
  positive : 0<length
  order_le : Fintype.card V+length≤c
  labeling : AlphaLabeling (pendantGraph G r length) (Fintype.card V+length-1)
  tip_low : labeling.low (pendantTip length positive)

namespace Seed
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {r : V} {c : ℕ}

theorem length_lt (S : Seed G r c) : S.length<c := by
  have hv : 0<Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have := S.order_le
  omega

theorem order_positive (S : Seed G r c) : 0<Fintype.card V+S.length := by
  have := S.positive
  omega

theorem isTree (S : Seed G r c) (hG : G.IsTree) :
    (pendantGraph G r S.length).IsTree := pendantGraph_isTree G r S.length hG

theorem class_le (S : Seed G r c) (v : V ⊕ Fin S.length) :
    S.labeling.classSize v≤c := by
  have hc := S.labeling.cut_le
  have ho := S.order_le
  have hp := S.order_positive
  unfold AlphaLabeling.classSize
  split_ifs <;> omega

end Seed

/-- Every requested parity is available from the proved finite seed catalogue.
The tip is oriented low without changing the graph or either class size. -/
theorem exists_seed {V : Type u} [Fintype V] (G : SimpleGraph V) (r : V)
    (b p : ℕ) (hp : p<2) (hb : Fintype.card V≤b) (hG : G.IsTree) :
    ∃ S : Seed G r (UniformTailSeed.c b), S.length%2=p := by
  let q : Fin 2 := ⟨1-p,by omega⟩
  obtain ⟨l,hl,hpar,hcard,n,⟨f⟩⟩ := UniformTailSeed.c_parity b G r hb hG q
  have hnv : n+1=Fintype.card V+l := by
    have hh := f.toGracefulLabeling.card_vertices
    simpa using hh.symm
  have hn : n=Fintype.card V+l-1 := by omega
  subst n
  let t : V ⊕ Fin l := pendantTip l hl
  have hpar' : l%2=p := by dsimp [q] at hpar; omega
  have ho : Fintype.card V+l≤UniformTailSeed.c b := by simpa using hcard
  by_cases hlow : f.low t
  · exact ⟨⟨l,hl,ho,f,hlow⟩,hpar'⟩
  · exact ⟨⟨l,hl,ho,f.complement,by simpa using hlow⟩,hpar'⟩

/-- After an optional already fixed central stub, choose a peripheral stub
so that the remaining connector is positive and odd. -/
theorem exists_seed_odd_remainder {V : Type u} [Fintype V]
    (G : SimpleGraph V) (r : V) (b L a : ℕ)
    (hb : Fintype.card V≤b) (hG : G.IsTree)
    (ha : a≤UniformTailSeed.c b) (hL : 2*UniformTailSeed.c b≤L) :
    ∃ S : Seed G r (UniformTailSeed.c b),
      a+S.length<L ∧ (L-a-S.length)%2=1 := by
  obtain ⟨S,hS⟩ := exists_seed G r b ((L-a+1)%2) (Nat.mod_lt _ (by omega)) hb hG
  have hs := S.length_lt
  refine ⟨S,by omega,?_⟩
  omega

end ExactPath.StarConnector
