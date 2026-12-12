import ExactPath.BlockJoinInterval
import ExactPath.PathOrdersGraph

namespace ExactPath

universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} {b m : ℕ}

/-- Outer edges retain their crossing status at the translated middle cut. -/
theorem interval_even_outer_crossing (f : GracefulLabeling G (2*b-1))
    (g : GracefulLabeling H m) (hb : 0<b) (h : ℕ) (hh : h≤m+1) (e : H.edgeSet) :
    edgeCrossesGap (fun x => (intervalLabel f g h hh x).val) (h+b) (e.val.map Sum.inr) ↔
      edgeCrossesGap (fun x => (g.label x).val) h e.val := by
  induction e.val using Sym2.inductionOn with
  | _ x y =>
    simp only [Sym2.map_mk, edgeCrossesGap_mk, intervalLabel_inr]
    split_ifs <;> omega

/-- Every inserted alpha edge crosses the translated alpha cut. -/
theorem interval_even_inner_crossing (f : AlphaLabeling G (2*b-1))
    (g : GracefulLabeling H m) (hf : f.cut=b) (h : ℕ) (hh : h≤m+1) (e : G.edgeSet) :
    edgeCrossesGap (fun x => (intervalLabel f.toGracefulLabeling g h hh x).val)
      (h+b) (e.val.map Sum.inl) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hc := f.cross (show G.Adj x y from he)
    rw [hf] at hc
    simp only [Sym2.map_mk, edgeCrossesGap_mk, intervalLabel_inl]
    omega

private theorem prefix_mono {k t t' d : ℕ} (htt : t≤t')
    (hd : IntervalPalette.InPrefix k t d) : IntervalPalette.InPrefix k t' d := by
  obtain ⟨j, hj, hjt, hd⟩ := hd
  exact ⟨j, hj, hjt.trans htt, hd⟩

private theorem prefix_shift_back {k t t' d : ℕ} (hd : 0<d)
    (htt : t'≤t+1) (hp : IntervalPalette.InPrefix k t' (d+k)) :
    IntervalPalette.InPrefix k t d := by
  obtain ⟨j, hj, hjt, he⟩ := hp
  have hj2 : 2≤j := by
    by_contra hn
    have : j=1 := by omega
    subst j
    simp only [one_mul] at he
    omega
  refine ⟨j-1, by omega, by omega, ?_⟩
  have : j-1+1=j := by omega
  nlinarith

/-- The updated prefix depends only on whether the chosen bridge crosses the new cut.
All statements are about actual edges, independent of endpoint selection. -/
theorem interval_even_prefix_update (f : AlphaLabeling G (2*b-1))
    (g : GracefulLabeling H m) (hb : 0<b) (hf : f.cut=b)
    (h : ℕ) (hh : h≤m+1) (r : V) (w : W) (t t' : ℕ)
    (ht : t*(2*b)≤m)
    (hc : ∀ e : H.edgeSet,
      ¬edgeCrossesGap (fun x => (g.label x).val) h e.val ↔
      IntervalPalette.InPrefix (2*b) t ((g.colors e).val+1))
    (hlen : intervalBridgeLength f.toGracefulLabeling g h hh r w = (t+1)*(2*b))
    (htt : t≤t') (htt' : t'≤t+1)
    (hbridge : (¬edgeCrossesGap
      (fun x => (intervalLabel f.toGracefulLabeling g h hh x).val) (h+b) s(Sum.inl r, Sum.inr w)) ↔
      t'=t+1) :
    t'*(2*b)≤2*b-1+m+1 ∧
    ∀ e : (bridgeGraph G H r w).edgeSet,
      ¬edgeCrossesGap (fun x => (intervalLabel f.toGracefulLabeling g h hh x).val) (h+b) e.val ↔
      IntervalPalette.InPrefix (2*b) t'
        (edgeLength (fun x => (intervalLabel f.toGracefulLabeling g h hh x).val) e.val) := by
  classical
  have hk : 2*b-1+1=2*b := by omega
  constructor
  · have := Nat.mul_le_mul_right (2*b) htt'
    nlinarith
  · intro e
    obtain ⟨e, rfl⟩ := (bridgeEdge_bijective G H r w).2 e
    cases e with
    | inl e =>
      change (¬edgeCrossesGap _ _ (e.val.map Sum.inl)) ↔
        IntervalPalette.InPrefix (2*b) t' (edgeLength _ (e.val.map Sum.inl))
      rw [interval_inner_length]
      have hcross := interval_even_inner_crossing f g hf h hh e
      have hcolor := (f.colors e).isLt
      constructor
      · exact fun hn => (hn hcross).elim
      · intro hp
        have := IntervalPalette.prefix_lower hp
        omega
    | inr e =>
      cases e with
      | none =>
        change (¬edgeCrossesGap _ _ s(Sum.inl r, Sum.inr w)) ↔
          IntervalPalette.InPrefix (2*b) t' (intervalBridgeLength f.toGracefulLabeling g h hh r w)
        rw [hlen, hbridge]
        constructor
        · intro he
          exact ⟨t+1, by omega, by omega, rfl⟩
        · intro hp
          have := IntervalPalette.prefix_le hp
          nlinarith
      | some e =>
        change (¬edgeCrossesGap _ _ (e.val.map Sum.inr)) ↔
          IntervalPalette.InPrefix (2*b) t' (edgeLength _ (e.val.map Sum.inr))
        rw [interval_even_outer_crossing _ _ hb, interval_outer_length, hk]
        by_cases he : edgeCrossesGap (fun x => (g.label x).val) h e.val
        · simp only [he, if_true, not_true_eq_false, false_iff]
          intro hp
          exact ((hc e).mpr (prefix_shift_back (by omega) htt' hp)) he
        · simp only [he, if_false, Nat.add_zero, not_false_eq_true, true_iff]
          exact prefix_mono htt ((hc e).mp he)

open scoped Classical in
/-- Length-based form with the next prefix computed directly from the actual bridge. -/
theorem interval_even_prefix_update_lengths (f : AlphaLabeling G (2*b-1))
    (g : GracefulLabeling H m) (hb : 0<b) (hf : f.cut=b)
    (h : ℕ) (hh : h≤m+1) (r : V) (w : W) (t : ℕ)
    (ht : t*(2*b)≤m)
    (hc : ∀ e : H.edgeSet,
      ¬edgeCrossesGap (fun x => (g.label x).val) h e.val ↔
      IntervalPalette.InPrefix (2*b) t (edgeLength (fun x => (g.label x).val) e.val))
    (hlen : intervalBridgeLength f.toGracefulLabeling g h hh r w = (t+1)*(2*b)) :
    let t' := if edgeCrossesGap
      (fun x => (intervalLabel f.toGracefulLabeling g h hh x).val) (h+b)
        s(Sum.inl r, Sum.inr w) then t else t+1
    t'*(2*b)≤2*b-1+m+1 ∧
    ∀ e : (bridgeGraph G H r w).edgeSet,
      ¬edgeCrossesGap (fun x => (intervalLabel f.toGracefulLabeling g h hh x).val) (h+b) e.val ↔
      IntervalPalette.InPrefix (2*b) t'
        (edgeLength (fun x => (intervalLabel f.toGracefulLabeling g h hh x).val) e.val) := by
  classical
  dsimp only
  apply interval_even_prefix_update f g hb hf h hh r w t _ ht
    (by simpa only [g.edge_length] using hc) hlen
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs with he
    · simp [he]
    · simp [he]

end ExactPath
