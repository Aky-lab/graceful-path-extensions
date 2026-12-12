import ExactPath.QuantitativeConnectorPreparation

namespace ExactPath
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} {n m : ℕ}

/-- The explicit connector bound, with exact preservation of the graceful core.
The parameter `C` dominates its order and the marked class size only. -/
theorem exists_graceful_connector_quantitative (f : GracefulLabeling G n)
    (g : AlphaLabeling H m) (r : V) (w : W) (C L : ℕ)
    (hn : n+1≤C) (hb : g.classSize w≤C) (hC : 2≤C)
    (hL : 14*C+24≤L) :
    ∃ F : GracefulLabeling (connectorGraph G H r w (L-1)) (n+m+L),
      ∃ d, (∀ v, (F.label (.inl (.inl v))).val=d+(f.label v).val) ∨
        (∀ v, (F.label (.inl (.inl v))).val+(f.label v).val=d) := by
  obtain ⟨h,hlo,hhi,hpar,hp,A,hs,hsmax,d,hold⟩ :=
    exists_quantitative_preparation f r C L (g.classSize w) hn hb hL
  let s := (A.label (pendantTip h hp)).val
  obtain ⟨p,hp0,hps,htail⟩ := exists_quantitative_connector_tail g w s hs
  let q := (L-h-1)/2-p
  have hq : s<q := by dsimp [q,s] at *; omega
  have hlen : h+(2*p+2*q)=L-1 := by dsimp [q]; omega
  obtain ⟨hk,B,hB⟩ := htail q hq
  let J := A.blockJoin B (pendantTip h hp) (pendantTip (2*p+2*q) hk) hB
  let i := pendantJoinConnectorIso G H r w h (2*p+2*q) hp hk
  let F := J.pullback i.symm
  have hlabel (v : V) : (F.label (.inl (.inl v))).val=B.cut+(A.label (.inl v)).val := by
    rfl
  have result : ∃ F : GracefulLabeling (connectorGraph G H r w (h+(2*p+2*q)))
      ((n+h)+(m+(2*p+2*q))+1),
      ∃ d, (∀ v, (F.label (.inl (.inl v))).val=d+(f.label v).val) ∨
        (∀ v, (F.label (.inl (.inl v))).val+(f.label v).val=d) := by
    refine ⟨F,B.cut+d,?_⟩
    rcases hold with hold | hold
    · left
      intro v
      rw [hlabel,hold]
      omega
    · right
      intro v
      rw [hlabel]
      have := hold v
      omega
  rw [show (n+h)+(m+(2*p+2*q))+1=n+m+L by omega,hlen] at result
  exact result

/-- The bound of the endpoint-offset connector lemma. -/
theorem graceful_connector_of_long (f : GracefulLabeling G n)
    (g : AlphaLabeling H m) (r : V) (w : W) (L : ℕ)
    (hL : 14*max (max (n+1) (g.classSize w)) 2+24≤L) :
    Graceful (connectorGraph G H r w (L-1)) := by
  obtain ⟨F,_⟩ := exists_graceful_connector_quantitative f g r w
    (max (max (n+1) (g.classSize w)) 2) L (by omega) (by omega) (by omega) hL
  exact ⟨n+m+L,⟨F⟩⟩

/-- The supplied core's entire distance matrix, hence every edge difference, survives. -/
theorem graceful_connector_preserves_core (f : GracefulLabeling G n)
    (g : AlphaLabeling H m) (r : V) (w : W) (L : ℕ)
    (hL : 14*max (max (n+1) (g.classSize w)) 2+24≤L) :
    ∃ F : GracefulLabeling (connectorGraph G H r w (L-1)) (n+m+L),
      (∃ d, (∀ v, (F.label (.inl (.inl v))).val=d+(f.label v).val) ∨
        (∀ v, (F.label (.inl (.inl v))).val+(f.label v).val=d)) ∧
      ∀ a b, Nat.dist (F.label (.inl (.inl a))).val (F.label (.inl (.inl b))).val =
        Nat.dist (f.label a).val (f.label b).val := by
  obtain ⟨F,d,hd⟩ := exists_graceful_connector_quantitative f g r w
    (max (max (n+1) (g.classSize w)) 2) L (by omega) (by omega) (by omega) hL
  refine ⟨F,⟨d,hd⟩,?_⟩
  intro a b
  rcases hd with hd | hd
  · rw [hd a,hd b]
    simp only [Nat.dist]
    omega
  · have ha := hd a
    have hb := hd b
    simp only [Nat.dist]
    omega

end ExactPath
