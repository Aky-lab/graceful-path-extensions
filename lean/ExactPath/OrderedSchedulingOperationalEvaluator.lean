import ExactPath.OrderedSchedulingOperationalBridge
import ExactPath.OrderedSchedulingOperationalSideBridge

/-! Complete first-order evaluator over initial adjacency and rational-length
matrices. Root and mask enumeration, all derived tables, and every numeric
scan are part of the primitive trace. Arithmetic is unit-cost; neither bit
complexity nor actual Lean runtime is asserted. -/
namespace ExactPath.OrderedPattern.Scheduling.Operational
variable {n : ℕ}

def maskBatch (vertices : List (Fin n)) (I : Vector ℕ n) (P Q : Vector ℚ n)
    (r : Fin n) : List (Vector Bool 3) → Run Bool
  | [] => emit .loop false
  | mask::rest => do
    let _ ← emit .loop ()
    let S ← sideArray vertices I mask
    let good ← allThresholds vertices S P Q r vertices
    let more ← maskBatch vertices I P Q r rest
    orB good more

 theorem maskBatch_cost (vertices : List (Fin n)) (hl : vertices.length=n)
    (I : Vector ℕ n) (P Q : Vector ℚ n) (r : Fin n) (ms : List (Vector Bool 3)) :
    (maskBatch vertices I P Q r ms).cost ≤ (13*n^2+14*n+5)*ms.length+1 := by
  induction ms with
  | nil => simp [maskBatch]
  | cons m ms ih =>
    have hs := sideArray_cost vertices hl I m
    have hc := allThresholds_cost vertices (sideArray vertices I m).value P Q r vertices
    rw [hl] at hc
    simp only [maskBatch,Run.cost_bind,emit_cost,orB,List.length_cons]
    nlinarith

 theorem maskBatch_value (vertices : List (Fin n)) (I : Vector ℕ n) (P Q : Vector ℚ n)
    (r : Fin n) (ms : List (Vector Bool 3)) :
    (maskBatch vertices I P Q r ms).value=true ↔ ∃ m∈ms,
      (allThresholds vertices (sideArray vertices I m).value P Q r vertices).value=true := by
  induction ms with
  | nil => simp [maskBatch]
  | cons m ms ih => simp [maskBatch,orB,ih]

def rootCheck (vertices : List (Fin n)) (ms : List (Vector Bool 3))
    (M : BoolMatrix n) (L : RatMatrix n) (eta : ℚ) (fuel : ℕ) (r : Fin n) : Run Bool := do
  let setup ← prepare vertices M r
  let P ← lengths vertices L setup.1 r
  let D ← deadlines vertices setup.2 P r eta
  let Q ← effectives vertices setup.2 D
  let I ← branchIndices vertices M setup.1 r fuel
  maskBatch vertices I P Q r ms

 theorem rootCheck_cost (vertices : List (Fin n)) (hl : vertices.length=n)
    (ms : List (Vector Bool 3)) (hm : ms.length=8) (M : BoolMatrix n)
    (L : RatMatrix n) (eta : ℚ) (r : Fin n) :
    (rootCheck vertices ms M L eta (n*n+n+1) r).cost ≤
      30*n^5+10*n^4+16*n^3+152*n^2+151*n+57 := by
  let setup := (prepare vertices M r).value
  let P := (lengths vertices L setup.1 r).value
  let D := (deadlines vertices setup.2 P r eta).value
  let Q := (effectives vertices setup.2 D).value
  let I := (branchIndices vertices M setup.1 r (n*n+n+1)).value
  have h0 := prepare_cost vertices hl M r
  have h1 := lengths_cost vertices hl L setup.1 r
  have h2 := deadlines_cost vertices hl setup.2 P r eta
  have h3 := effectives_cost vertices hl setup.2 D
  have h4 := branchIndices_cost vertices hl M setup.1 r
  have h5 := maskBatch_cost vertices hl I P Q r ms
  rw [hm] at h5
  simp only [rootCheck,Run.cost_bind]
  change (prepare vertices M r).cost + ((lengths vertices L setup.1 r).cost +
    ((deadlines vertices setup.2 P r eta).cost + ((effectives vertices setup.2 D).cost +
    ((branchIndices vertices M setup.1 r (n*n+n+1)).cost +
    (maskBatch vertices I P Q r ms).cost)))) ≤ _
  omega

def rootBatch (vertices : List (Fin n)) (ms : List (Vector Bool 3))
    (M : BoolMatrix n) (L : RatMatrix n) (eta : ℚ) (fuel : ℕ) : List (Fin n) → Run Bool
  | [] => emit .loop false
  | r::rs => do
    let _ ← emit .loop ()
    let good ← rootCheck vertices ms M L eta fuel r
    let more ← rootBatch vertices ms M L eta fuel rs
    orB good more

 theorem rootBatch_cost (vertices : List (Fin n)) (hl : vertices.length=n)
    (ms : List (Vector Bool 3)) (hm : ms.length=8) (M : BoolMatrix n)
    (L : RatMatrix n) (eta : ℚ) (rs : List (Fin n)) :
    (rootBatch vertices ms M L eta (n*n+n+1) rs).cost ≤
      (30*n^5+10*n^4+16*n^3+152*n^2+151*n+59)*rs.length+1 := by
  induction rs with
  | nil => simp [rootBatch]
  | cons r rs ih =>
    have h := rootCheck_cost vertices hl ms hm M L eta r
    simp only [rootBatch,Run.cost_bind,emit_cost,orB,List.length_cons]
    nlinarith

 theorem rootBatch_value (vertices : List (Fin n)) (ms : List (Vector Bool 3))
    (M : BoolMatrix n) (L : RatMatrix n) (eta : ℚ) (fuel : ℕ) (rs : List (Fin n)) :
    (rootBatch vertices ms M L eta fuel rs).value=true ↔
      ∃ r∈rs, (rootCheck vertices ms M L eta fuel r).value=true := by
  induction rs with
  | nil => simp [rootBatch]
  | cons r rs ih => simp [rootBatch,orB,ih]

def evaluate (M : BoolMatrix n) (L : RatMatrix n) (eta : ℚ) : Run Bool := do
  let vertices ← indices n
  let ms ← masks
  let fuel ← branchFuel n
  rootBatch vertices ms M L eta fuel vertices

/-- Bound on this evaluator's actual emitted primitive trace, with all finite
candidate construction included. This is a rational unit-operation model. -/
 theorem evaluate_cost (M : BoolMatrix n) (L : RatMatrix n) (eta : ℚ) :
    (evaluate M L eta).cost ≤ 30*n^6+10*n^5+16*n^4+152*n^3+154*n^2+67*n+47 := by
  have hi := indices_cost n
  have hb := rootBatch_cost (List.finRange n) (by simp) masks.value masks_length M L eta (List.finRange n)
  simp only [List.length_finRange] at hb
  simp only [evaluate,Run.cost_bind,indices_value,masks_cost,branchFuel_cost,branchFuel_value]
  nlinarith

end ExactPath.OrderedPattern.Scheduling.Operational
