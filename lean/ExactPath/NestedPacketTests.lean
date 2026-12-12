import ExactPath.NestedPacketPacking

namespace ExactPath.NestedPacket

/-- An unbalanced outer piece, a singleton middle piece, and an innermost edge. -/
private def lowWidths : Fin 3 → ℕ := ![1, 0, 1]
private def highWidths : Fin 3 → ℕ := ![3, 1, 1]

example : (rank lowWidths highWidths ⟨0, .inl ⟨0, by decide⟩⟩).val = 0 := by decide
example : (rank lowWidths highWidths ⟨0, .inr ⟨0, by decide⟩⟩).val = 6 := by decide
example : (rank lowWidths highWidths ⟨0, .inr ⟨2, by decide⟩⟩).val = 4 := by decide
example : (rank lowWidths highWidths ⟨1, .inr ⟨0, by decide⟩⟩).val = 3 := by decide
example : (rank lowWidths highWidths ⟨2, .inl ⟨0, by decide⟩⟩).val = 1 := by decide
example : (rank lowWidths highWidths ⟨2, .inr ⟨0, by decide⟩⟩).val = 2 := by decide

example : innerOrder (fun i => lowWidths i + highWidths i) 0 = 3 := by decide
example : innerOrder (fun i => lowWidths i + highWidths i) 1 = 2 := by decide
example : innerOrder (fun i => lowWidths i + highWidths i) 2 = 0 := by decide

/-- With one actual piece, the bridge tests are vacuous, even for a singleton. -/
noncomputable example {V : Fin 1 → Type*} {G : ∀ i, SimpleGraph (V i)}
    {a b : Fin 1 → ℕ} (f : ∀ i, AlphaIndexing (G i) (a i) (b i)) :
    GracefulLabeling
      (packetGraph V G (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0))
      ((∑ i, (a i + b i)) - 1) :=
  gracefulPacking f (fun i => i.elim0) (fun i => i.elim0) (Equiv.refl _)
    (fun i => i.elim0)

end ExactPath.NestedPacket
