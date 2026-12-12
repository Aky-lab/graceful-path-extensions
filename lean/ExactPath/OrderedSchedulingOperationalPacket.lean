import ExactPath.OrderedSchedulingOperationalCorrectness

/-! Strict integer widths via an exactly computed positive rational margin.
Integer-valued rational input entries require no conversion primitive. -/
namespace ExactPath.OrderedPattern.Scheduling.Operational
variable {n : ℕ}

def maximumScan (row : Vector ℚ n) : List (Fin n) → ℚ → Run ℚ
  | [], best => emit .loop best
  | w::ws, best => do
    let _ ← emit .loop ()
    let q ← read row w
    let lower ← leQ q best
    let next ← choose lower (fun _ => pure best) (fun _ => pure q)
    maximumScan row ws next

 theorem maximumScan_cost (row : Vector ℚ n) (l : List (Fin n)) (best : ℚ) :
    (maximumScan row l best).cost=4*l.length+1 := by
  induction l generalizing best with
  | nil => simp [maximumScan]
  | cons w ws ih => simp [maximumScan,read,leQ,ih];omega

 theorem maximumScan_initial (row : Vector ℚ n) (l : List (Fin n)) (best : ℚ) :
    best≤(maximumScan row l best).value := by
  induction l generalizing best with
  | nil => simp [maximumScan]
  | cons w ws ih =>
    simp only [maximumScan,Run.value_bind,emit_value,read,leQ,choose_value,Run.value_pure]
    apply le_trans _ (ih _)
    split_ifs <;> simp_all <;> linarith

 theorem maximumScan_entry (row : Vector ℚ n) (l : List (Fin n)) (best : ℚ)
    (w : Fin n) (hw : w∈l) : row[w]≤(maximumScan row l best).value := by
  induction l generalizing best with
  | nil => simp at hw
  | cons z zs ih =>
    simp only [maximumScan,Run.value_bind,emit_value,read,leQ,choose_value,Run.value_pure]
    rcases List.mem_cons.mp hw with he | ht
    · subst z
      apply le_trans _ (maximumScan_initial row zs _)
      split_ifs <;> simp_all <;> linarith
    · exact ih _ ht

def maximumRows (vertices : List (Fin n)) (L : RatMatrix n) : List (Fin n) → ℚ → Run ℚ
  | [], best => emit .loop best
  | u::us,best => do
    let _ ← emit .loop ()
    let row ← read L u
    let next ← maximumScan row vertices best
    maximumRows vertices L us next

 theorem maximumRows_cost (vertices : List (Fin n)) (L : RatMatrix n)
    (l : List (Fin n)) (best : ℚ) :
    (maximumRows vertices L l best).cost=(4*vertices.length+3)*l.length+1 := by
  induction l generalizing best with
  | nil => simp [maximumRows]
  | cons u us ih => simp [maximumRows,read,maximumScan_cost,ih];ring

 theorem maximumRows_initial (vertices : List (Fin n)) (L : RatMatrix n)
    (l : List (Fin n)) (best : ℚ) : best≤(maximumRows vertices L l best).value := by
  induction l generalizing best with
  | nil => simp [maximumRows]
  | cons u us ih =>
    exact (maximumScan_initial L[u] vertices best).trans (ih _)

 theorem maximumRows_entry (vertices : List (Fin n)) (L : RatMatrix n)
    (l : List (Fin n)) (best : ℚ) (u v : Fin n) (hu : u∈l) (hv : v∈vertices) :
    L[u][v]≤(maximumRows vertices L l best).value := by
  induction l generalizing best with
  | nil => simp at hu
  | cons w ws ih =>
    rcases List.mem_cons.mp hu with he | ht
    · subst w
      exact (maximumScan_entry L[u] vertices best v hv).trans
        (maximumRows_initial vertices L ws _)
    · exact ih _ ht

def packetBound (L : RatMatrix n) : Run ℚ := do
  let vertices ← indices n
  maximumRows vertices L vertices 0

 theorem packetBound_nonneg (L : RatMatrix n) : 0≤(packetBound L).value := by
  simp only [packetBound,Run.value_bind,indices_value]
  exact maximumRows_initial _ _ _ _

 theorem packetBound_entry (L : RatMatrix n) (u v : Fin n) : L[u][v]≤(packetBound L).value := by
  simp only [packetBound,Run.value_bind,indices_value]
  exact maximumRows_entry _ _ _ _ u v (by simp) (by simp)

 theorem packetBound_cost (L : RatMatrix n) : (packetBound L).cost≤7*n^2+9*n+4 := by
  have hi := indices_cost n
  simp only [packetBound,Run.cost_bind,indices_value,maximumRows_cost,List.length_finRange]
  nlinarith

def packetEvaluate (M : BoolMatrix n) (L : RatMatrix n) : Run Bool := do
  let bound ← packetBound L
  let denom ← addQ bound 1
  let eta ← divQ 1 denom
  evaluate M L eta

 theorem packetEvaluate_cost (M : BoolMatrix n) (L : RatMatrix n) :
    (packetEvaluate M L).cost ≤ 30*n^6+10*n^5+16*n^4+152*n^3+161*n^2+76*n+53 := by
  have hi := packetBound_cost L
  have he := evaluate_cost M L (1/((packetBound L).value+1))
  simp only [packetEvaluate,Run.cost_bind,addQ,divQ,emit_cost,emit_value]
  nlinarith

 theorem integer_margin_equivalence {V : Type} [Fintype V] {H : SimpleGraph V}
    [Fintype H.edgeSet] (D : Data H) (a : H.edgeSet → ℕ) (ha : ∀ e,0<a e)
    (B : ℚ) (hB : 0≤B) (hab : ∀ e,(a e : ℚ)≤B) :
    D.RelativeMargin ((1/(B+1) : ℚ) : ℝ) (fun e => ((a e : ℚ) : ℝ)) ↔ PacketMargin D a := by
  simp only [Rat.cast_natCast]
  classical
  have hb : (0:ℝ)≤B := by exact_mod_cast hB
  have hden : (0:ℝ)<B+1 := by linarith
  have heta : (0:ℝ)<1/(B+1) := div_pos zero_lt_one hden
  simp only [Data.RelativeMargin,PacketMargin,Rat.cast_div,Rat.cast_one,Rat.cast_add]
  constructor
  · intro h e
    have he := h e
    have hp : (0:ℝ)<a e := by exact_mod_cast ha e
    have hs : (∑ f∈D.earlier e,(a f:ℝ)) = ((∑ f∈D.earlier e,a f : ℕ):ℝ) := by simp
    rw [hs] at he
    have sn : (0:ℝ)≤(∑ f∈D.earlier e,a f : ℕ) := Nat.cast_nonneg _
    have hlt : ((∑ f∈D.earlier e,a f : ℕ):ℝ)<a e := by nlinarith
    exact_mod_cast hlt
  · intro h e
    have hs : ((∑ f∈D.earlier e,a f : ℕ):ℝ)+1≤a e := by exact_mod_cast h e
    have he : (a e:ℝ)≤B := by exact_mod_cast hab e
    have hsum : (∑ f∈D.earlier e,(a f:ℝ)) = ((∑ f∈D.earlier e,a f : ℕ):ℝ) := by simp
    rw [hsum]
    have hfrac : ((∑ f∈D.earlier e,a f : ℕ):ℝ)/(B+1)≤1 := by
      apply (div_le_iff₀ hden).mpr
      linarith
    simp only [div_eq_mul_inv,one_mul] at *
    nlinarith

end ExactPath.OrderedPattern.Scheduling.Operational
