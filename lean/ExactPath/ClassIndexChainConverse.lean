import ExactPath.ClassIndexChainEndpointSum

namespace ExactPath
universe u v w
variable {V : Type u} {W : Type v} {U : Type w}
variable {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
variable {a b c d A B : ℕ}

/-- A local alpha indexing occupies consecutive intervals in the two classes
of an actual ambient graph indexing. -/
structure ClassIntervalEmbedding (f : AlphaIndexing G a b)
    (F : AlphaIndexing K A B) (lo hi : ℕ) where
  embed : G ↪g K
  color : ∀ x, (F.vertex (embed x)).isLeft = (f.vertex x).isLeft
  index : ∀ x, classIndex (F.vertex (embed x)) =
    (if (f.vertex x).isLeft then lo else hi) + classIndex (f.vertex x)

namespace ClassIntervalEmbedding

 theorem edge_sum (f : AlphaIndexing G a b) (F : AlphaIndexing K A B)
    {lo hi : ℕ} (I : ClassIntervalEmbedding f F lo hi) (e : G.edgeSet) :
    edgeSum (fun x => classIndex (F.vertex x)) (I.embed.mapEdgeSet e).val =
      lo+hi+(f.colors e).val := by
  rw [← f.edge_sum e]
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hc := f.cross (show G.Adj x y from he)
    change classIndex (F.vertex (I.embed x)) + classIndex (F.vertex (I.embed y)) = _
    rw [I.index, I.index]
    cases hx : f.vertex x <;> cases hy : f.vertex y <;>
      simp_all [edgeSum_mk, classIndex] <;> omega

end ClassIntervalEmbedding

/-- An inter-piece bridge is distinct from every internal edge of its first
piece, directly from disjointness of the embedded vertex sets. -/
theorem interval_bridge_ne_left (φ : G ↪g K) (ψ : H ↪g K)
    (disj : ∀ x y, φ x ≠ ψ y) (r : V) (s : W)
    (hb : K.Adj (φ r) (ψ s)) (e : G.edgeSet) :
    φ.mapEdgeSet e ≠ ⟨s(φ r, ψ s), hb⟩ := by
  intro hh
  have he := congrArg Subtype.val hh
  have hm : ψ s ∈ (φ.mapEdgeSet e).val := by rw [he]; simp
  obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hm
  exact disj x s hx

 theorem interval_bridge_ne_right (φ : G ↪g K) (ψ : H ↪g K)
    (disj : ∀ x y, φ x ≠ ψ y) (r : V) (s : W)
    (hb : K.Adj (φ r) (ψ s)) (e : H.edgeSet) :
    ψ.mapEdgeSet e ≠ ⟨s(φ r, ψ s), hb⟩ := by
  intro hh
  have he := congrArg Subtype.val hh
  have hm : φ r ∈ (ψ.mapEdgeSet e).val := by rw [he]; simp
  obtain ⟨y, _, hy⟩ := Sym2.mem_map.mp hm
  exact disj r y hy.symm

/-- Global necessity at any chain boundary. Only the two adjacent intervals
are used, so arbitrarily many other pieces and bridges may occur in `K`.
Singleton pieces are permitted: their internal edge intervals are empty. -/
theorem global_chain_boundary_necessary
    (f : AlphaIndexing G a b) (g : AlphaIndexing H c d) (F : AlphaIndexing K A B)
    (lo hi : ℕ) (I : ClassIntervalEmbedding f F lo hi)
    (J : ClassIntervalEmbedding g F (lo+a) (hi+b))
    (disj : ∀ x y, I.embed x ≠ J.embed y)
    (r : V) (s : W) (i : Fin a) (j : Fin d)
    (hr : f.vertex r = .inl i) (hs : g.vertex s = .inr j)
    (hb : K.Adj (I.embed r) (J.embed s)) : a-1-i.val = j.val := by
  let bridge : K.edgeSet := ⟨s(I.embed r, J.embed s), hb⟩
  let q := (F.colors bridge).val
  have hq : q = lo+hi+b+i.val+j.val := by
    have hh := F.edge_sum bridge
    simp only [bridge, edgeSum_mk] at hh
    rw [I.index, J.index] at hh
    simpa [hr, hs, classIndex, q, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh.symm
  have hp := f.nonempty
  have hp' := g.nonempty
  have ii := i.isLt
  have jj := j.isLt
  have lower : lo+hi ≤ q := by omega
  have upper : q < lo+hi+a+b+c+d-1 := by omega
  have left_exclusion : ¬ q < lo+hi+a+b-1 := by
    intro hlt
    let k : Fin (a+b-1) := ⟨q-(lo+hi), by omega⟩
    let e := f.colors.symm k
    have hsum := I.edge_sum f F e
    have hecolor : (f.colors e).val = q-(lo+hi) := by simp [e, k]
    rw [hecolor] at hsum
    have he : F.colors (I.embed.mapEdgeSet e) = F.colors bridge := by
      apply Fin.ext
      rw [← F.edge_sum, hsum]
      change lo+hi+(q-(lo+hi)) = q
      omega
    exact interval_bridge_ne_left I.embed J.embed disj r s hb e (F.colors.injective he)
  have right_exclusion : ¬ lo+hi+a+b-1 < q := by
    intro hgt
    let k : Fin (c+d-1) := ⟨q-(lo+hi+a+b), by omega⟩
    let e := g.colors.symm k
    have hsum := J.edge_sum g F e
    have hecolor : (g.colors e).val = q-(lo+hi+a+b) := by simp [e, k]
    rw [hecolor] at hsum
    have he : F.colors (J.embed.mapEdgeSet e) = F.colors bridge := by
      apply Fin.ext
      rw [← F.edge_sum, hsum]
      change (lo+a)+(hi+b)+(q-(lo+hi+a+b)) = q
      omega
    exact interval_bridge_ne_right I.embed J.embed disj r s hb e (F.colors.injective he)
  omega

/-- Swapping the ambient and local colors interchanges the interval offsets. -/
def ClassIntervalEmbedding.swapClasses
    (f : AlphaIndexing G a b) (F : AlphaIndexing K A B)
    {lo hi : ℕ} (I : ClassIntervalEmbedding f F lo hi) :
    ClassIntervalEmbedding f.swapClasses F.swapClasses hi lo where
  embed := I.embed
  color := by intro x; simp [I.color]
  index := by
    intro x
    simp only [swapClasses_index, swapClasses_color]
    rw [I.index]
    cases h : (f.vertex x).isLeft <;> simp

/-- The global converse is independent of which color contains the outgoing
port. Apply this at every prescribed link of a chain. -/
theorem global_chain_boundary_matching
    (f : AlphaIndexing G a b) (g : AlphaIndexing H c d) (F : AlphaIndexing K A B)
    (lo hi : ℕ) (I : ClassIntervalEmbedding f F lo hi)
    (J : ClassIntervalEmbedding g F (lo+a) (hi+b))
    (disj : ∀ x y, I.embed x ≠ J.embed y)
    (r : V) (s : W)
    (opposite : (f.vertex r).isLeft ≠ (g.vertex s).isLeft)
    (hb : K.Adj (I.embed r) (J.embed s)) :
    classDeficit (f.vertex r) = classIndex (g.vertex s) := by
  cases hr : f.vertex r with
  | inl i =>
    cases hs : g.vertex s with
    | inl j => simp [hr, hs] at opposite
    | inr j =>
      simpa [hr, hs, classDeficit, classIndex] using
        global_chain_boundary_necessary f g F lo hi I J disj r s i j hr hs hb
  | inr i =>
    cases hs : g.vertex s with
    | inl j =>
      have h := global_chain_boundary_necessary f.swapClasses g.swapClasses F.swapClasses
        hi lo (I.swapClasses f F) (J.swapClasses g F) disj r s i j
        (by simp [AlphaIndexing.swapClasses, hr])
        (by simp [AlphaIndexing.swapClasses, hs]) hb
      simpa [hr, hs, classDeficit, classIndex] using h
    | inr j => simp [hr, hs] at opposite

end ExactPath
