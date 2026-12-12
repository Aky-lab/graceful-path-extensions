import ExactPath.OrderedSchedulingOperationalPacket


namespace ExactPath.OrderedPattern.Scheduling.Operational
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

 theorem evaluate_packet_of_bound (hG : G.IsTree) (hdeg : ∀ r, G.degree r≤3)
    (M : BoolMatrix n) (hM : ∀ u v, M[u][v]=decide (G.Adj u v))
    (L : RatMatrix n) (a : G.edgeSet → ℕ)
    (hL : ∀ u v (h : G.Adj u v), L[u][v]=(a ⟨s(u,v),h⟩ : ℚ))
    (ha : ∀ e,0<a e) (B : ℚ) (hB : 0≤B) (hab : ∀ e,(a e : ℚ)≤B) :
    (evaluate M L (1/(B+1))).value=true ↔ ∃ D : Data G, PacketMargin D a := by
  have heta : (0:ℚ)<1+1/(B+1) := by positivity
  have hp : ∀ e,(0:ℚ)<a e := fun e => by exact_mod_cast ha e
  rw [evaluate_correct hG hdeg M hM L (fun e => (a e : ℚ)) hL hp (1/(B+1)) heta]
  exact exists_congr (fun D => integer_margin_equivalence (H := G) D a ha B hB hab)

/-- Exact natural packet inequalities from the two initial input matrices. -/
 theorem packetEvaluate_correct (hG : G.IsTree) (hdeg : ∀ r, G.degree r≤3)
    (M : BoolMatrix n) (hM : ∀ u v, M[u][v]=decide (G.Adj u v))
    (L : RatMatrix n) (a : G.edgeSet → ℕ)
    (hL : ∀ u v (h : G.Adj u v), L[u][v]=(a ⟨s(u,v),h⟩ : ℚ))
    (ha : ∀ e,0<a e) :
    (packetEvaluate M L).value=true ↔ ∃ D : Data G, PacketMargin D a := by
  let B := (packetBound L).value
  have hB : 0≤B := packetBound_nonneg L
  have hab : ∀ e,(a e : ℚ)≤B := by
    rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [← hL u v he]
      exact packetBound_entry L u v
  change (evaluate M L (1/(B+1))).value=true ↔ _
  exact evaluate_packet_of_bound hG hdeg M hM L a hL ha B hB hab

 theorem packetEvaluate_correct_and_cost (hG : G.IsTree) (hdeg : ∀ r, G.degree r≤3)
    (M : BoolMatrix n) (hM : ∀ u v, M[u][v]=decide (G.Adj u v))
    (L : RatMatrix n) (a : G.edgeSet → ℕ)
    (hL : ∀ u v (h : G.Adj u v), L[u][v]=(a ⟨s(u,v),h⟩ : ℚ))
    (ha : ∀ e,0<a e) :
    ((packetEvaluate M L).value=true ↔ ∃ D : Data G, PacketMargin D a) ∧
    (packetEvaluate M L).trace.length ≤ 30*n^6+10*n^5+16*n^4+152*n^3+161*n^2+76*n+53 :=
  ⟨packetEvaluate_correct hG hdeg M hM L a hL ha,packetEvaluate_cost M L⟩

end ExactPath.OrderedPattern.Scheduling.Operational
