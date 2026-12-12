import ExactPath.TipGapExtremePorts

/-! General extreme-tip propagation. The proof follows actual edges of each
successive edge-sum color; no deletion-labeling oracle or finite enumeration is
assumed. -/
namespace ExactPath.TipGap

variable {V : Type*} {G : SimpleGraph V} {a b : ℕ}

/-- Interleave the two independent class indices, beginning with the class of
`base`. This map is injective even when the two class sizes differ. -/
def portPosition (f : AlphaIndexing G a b) (base v : V) : ℕ :=
  2 * classIndex (f.vertex v) +
    if (f.vertex v).isLeft = (f.vertex base).isLeft then 0 else 1

theorem portPosition_injective (f : AlphaIndexing G a b) (base : V) :
    Function.Injective (portPosition f base) := by
  intro x y h
  unfold portPosition at h
  by_cases hx : (f.vertex x).isLeft = (f.vertex base).isLeft <;>
    by_cases hy : (f.vertex y).isLeft = (f.vertex base).isLeft
  · rw [if_pos hx, if_pos hy] at h
    exact equal_vertex_of_color_index f (hx.trans hy.symm) (by omega)
  · rw [if_pos hx, if_neg hy] at h
    omega
  · rw [if_neg hx, if_pos hy] at h
    omega
  · rw [if_neg hx, if_neg hy] at h
    have hc : (f.vertex x).isLeft = (f.vertex y).isLeft := by
      cases hxx : (f.vertex x).isLeft <;> cases hyy : (f.vertex y).isLeft <;>
        cases hbb : (f.vertex base).isLeft <;> simp_all
    exact equal_vertex_of_color_index f hc (by omega)

theorem portPosition_edge_sum (f : AlphaIndexing G a b) (base : V)
    {x y : V} (hxy : G.Adj x y) :
    portPosition f base x + portPosition f base y =
      2 * (classIndex (f.vertex x) + classIndex (f.vertex y)) + 1 := by
  have hc := f.cross hxy
  unfold portPosition
  cases hxx : (f.vertex x).isLeft <;> cases hyy : (f.vertex y).isLeft <;>
    cases hbb : (f.vertex base).isLeft <;> simp_all <;> omega

/-- Every nonterminal vertex of the marked ray has no neighbors except its
preceding and following ray vertices; at its first vertex only the following
one is allowed. The terminal vertex may have arbitrary further branches. -/
def BareRay (G : SimpleGraph V) (p : ℕ → V) (L : ℕ) : Prop :=
  ∀ i, i < L → ∀ v, G.Adj (p i) v →
    v = p (i+1) ∨ (0 < i ∧ v = p (i-1))

/-- A ray starting at index zero is forced to occupy the consecutive
interleaved class positions `0,...,L`, regardless of the initial alpha order. -/
theorem extreme_ray_positions (f : AlphaIndexing G a b) (p : ℕ → V) (L : ℕ)
    (hL : L < a+b) (ray : BareRay G p L)
    (start : classIndex (f.vertex (p 0)) = 0) :
    ∀ i, i ≤ L → portPosition f (p 0) (p i) = i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => simp [portPosition, start]
    | succ k =>
      obtain ⟨⟨e,he⟩,hc⟩ := f.colors.surjective ⟨k, by omega⟩
      have hs := f.edge_sum ⟨e,he⟩
      rw [hc] at hs
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hxy : G.Adj x y := he
        have hsum := portPosition_edge_sum f (p 0) hxy
        simp only [edgeSum_mk] at hs
        rw [hs] at hsum
        have step (x y : V) (hxy : G.Adj x y)
            (hsum : portPosition f (p 0) x + portPosition f (p 0) y = 2*k+1)
            (hx : portPosition f (p 0) x ≤ k) :
            portPosition f (p 0) (p (k+1)) = k+1 := by
          let j := portPosition f (p 0) x
          have hj : j ≤ k := hx
          have hpj := ih j (by omega) (by omega)
          have heq : x = p j := portPosition_injective f (p 0) (by simpa [j] using hpj.symm)
          rw [heq] at hxy
          rcases ray j (by omega) y hxy with hy | ⟨hjpos,hy⟩
          · by_cases hjk : j < k
            · have hnext := ih (j+1) (by omega) (by omega)
              rw [hy, hnext] at hsum
              change j + (j+1) = 2*k+1 at hsum
              omega
            · have hjk : j = k := by omega
              rw [hjk] at hy
              rw [hy] at hsum
              dsimp [j] at hjk
              omega
          · have hprev := ih (j-1) (by omega) (by omega)
            rw [hy, hprev] at hsum
            change j + (j-1) = 2*k+1 at hsum
            omega
        by_cases hx : portPosition f (p 0) x ≤ k
        · exact step x y hxy hsum hx
        · apply step y x hxy.symm (by omega)
          omega

/-- All vertices whose interleaved position is below the terminal one already
belong to the forced marked ray. -/
theorem extreme_ray_covers (f : AlphaIndexing G a b) (p : ℕ → V) (L : ℕ)
    (hL : L < a+b) (ray : BareRay G p L)
    (start : classIndex (f.vertex (p 0)) = 0)
    (v : V) (hv : portPosition f (p 0) v ≤ L) :
    ∃ i, i ≤ L ∧ v = p i := by
  refine ⟨portPosition f (p 0) v, hv, ?_⟩
  apply portPosition_injective f (p 0)
  exact (extreme_ray_positions f p L hL ray start _ hv).symm

/-- The full two-extreme-tip obstruction, for arbitrary marked leg lengths.
A third vertex of the hub's color outside both bare marked rays is impossible.
In a three-leg spider a third leg of length at least two supplies exactly such
a vertex. All alpha orders and both orientations of the color classes are covered. -/
theorem two_extreme_rays_obstruction (f : AlphaIndexing G a b)
    (p q : ℕ → V) (L M : ℕ) (hL : L < a+b) (hM : M < a+b)
    (pray : BareRay G p L) (qray : BareRay G q M)
    (meet : p L = q M)
    (first : classIndex (f.vertex (p 0)) = 0)
    (last : classDeficit (f.vertex (q 0)) = 0)
    (v : V) (same : (f.vertex v).isLeft = (f.vertex (p L)).isLeft)
    (outsideP : ∀ i, i ≤ L → v ≠ p i)
    (outsideQ : ∀ i, i ≤ M → v ≠ q i) : False := by
  have hp := extreme_ray_positions f p L hL pray first L le_rfl
  have hq := extreme_ray_positions (reverseIndexing f) q M hM qray
    (by simpa using last) M le_rfl
  by_cases hlo : classIndex (f.vertex v) ≤ classIndex (f.vertex (p L))
  · have hv : portPosition f (p 0) v ≤ L := by
      rw [← hp]
      unfold portPosition
      rw [same]
      omega
    obtain ⟨i,hi,heq⟩ := extreme_ray_covers f p L hL pray first v hv
    exact outsideP i hi heq
  · have hdef : classDeficit (f.vertex v) ≤ classDeficit (f.vertex (p L)) := by
      cases hv : f.vertex v with
      | inl i =>
        cases hh : f.vertex (p L) with
        | inl j => simp [hv,hh,classIndex,classDeficit] at *; omega
        | inr j => simp [hv,hh] at same
      | inr i =>
        cases hh : f.vertex (p L) with
        | inl j => simp [hv,hh] at same
        | inr j => simp [hv,hh,classIndex,classDeficit] at *; omega
    have hcolor (w : V) : ((reverseIndexing f).vertex w).isLeft = (f.vertex w).isLeft := by
      cases hw : f.vertex w <;> simp [reverseIndexing,hw]
    have hv : portPosition (reverseIndexing f) (q 0) v ≤ M := by
      rw [← hq]
      unfold portPosition
      simp only [reverseIndexing_index, hcolor]
      rw [← meet, same]
      omega
    obtain ⟨i,hi,heq⟩ := extreme_ray_covers (reverseIndexing f) q M hM qray
      (by simpa using last) v hv
    exact outsideQ i hi heq

end ExactPath.TipGap
