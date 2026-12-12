import ExactPath.ValleyTransferPerturbation
import ExactPath.ValleyTransferScaling

namespace ExactPath

theorem rounded_half_error (D c k : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (he : |(D:ℝ)*a-k| ≤ c) :
    |(⌊(D:ℝ)*a+1/2⌋₊ : ℤ)-(k:ℤ)| ≤ (c+1:ℕ) := by
  have hp : 0 ≤ (D:ℝ)*a+1/2 := by positivity
  have hlo := Nat.floor_le hp
  have hhi := Nat.lt_floor_add_one ((D:ℝ)*a+1/2)
  obtain ⟨he1,he2⟩ := abs_le.mp he
  have hb : |(⌊(D:ℝ)*a+1/2⌋₊ : ℝ)-(k:ℝ)| ≤ (c:ℝ)+1 := by
    apply abs_le.mpr
    constructor <;> linarith
  exact_mod_cast hb

theorem rounded_half_errors (D c : ℕ) (as : List ℝ) (ks : List ℕ)
    (he : List.Forall₂ (fun (a : ℝ) (k : ℕ) => 0 ≤ a ∧ |(D:ℝ)*a-k| ≤ c) as ks) :
    List.Forall₂ (fun (h k : ℕ) => |(h:ℤ)-(k:ℤ)| ≤ (c+1:ℕ))
      (as.map (fun a => ⌊(D:ℝ)*a+1/2⌋₊)) ks := by
  apply List.forall₂_map_left_iff.mpr
  exact he.imp (fun a k hh => rounded_half_error D c k a hh.1 hh.2)

theorem trunkPieces_length_le (ss : List TrunkArmStep) : (trunkPieces ss).length ≤ 2*ss.length := by
  induction ss with
  | nil => simp [trunkPieces]
  | cons s ss ih =>
    by_cases he : s.trunkLength=1 <;>
      simp [trunkPieces,TrunkArmStep.pieces,trunkConnectorPieces,he] <;> omega

/-- Uniform bounded-error real-to-integer quotient construction. Actual arm
half-widths may fail the valley inequalities, including at equal limit widths.
A single sufficiently large scale threshold works for every such rounding.
Only numerical connector guard slack is supplied; endpoint exclusions and
all alpha indexing data are constructed by the theorem. -/
theorem real_valley_eventual_robust_trunk (h : ℝ) (hs : List ℝ) (m c : ℕ)
    (hv : RealValleyWidths h hs) (hp : ∀ a ∈ h :: hs, 0 < a) :
    ∃ N : ℕ, ∀ D ≥ N, ∀ (d : ℕ) (ss : List TrunkArmStep),
      List.Forall₂ (fun (a : ℝ) (k : ℕ) => 0 ≤ a ∧ |(D:ℝ)*a-k| ≤ c)
        (h :: hs) (d/2 :: ss.map (fun s => s.sideLength/2)) →
      TrunkHalfSlackGuards m ss →
      Alpha (prescribedTrunk (initialSideArm d) ss).graph := by
  let B := 2*hs.length+1+2*(m+(hs.length+1)*(c+1))+2
  obtain ⟨N,hN⟩ := eventually_large_rounded_halves (h :: hs) hp B
  refine ⟨N,?_⟩
  intro D hD d ss he hg
  have hlen : ss.length=hs.length := by
    have hh := he.length_eq
    simpa using hh.symm
  have hround := hv.round_scaled h hs D
  have herr := rounded_half_errors D c (h :: hs) (d/2 :: ss.map (fun s => s.sideLength/2)) he
  apply perturbed_valley_trunk_alpha m (c+1) d _ ss _ hround herr hg
  intro a ha
  have ha' : a ∈ (h :: hs).map (fun x => ⌊(D:ℝ)*x+1/2⌋₊) := ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha'
  have hb := hN D hD x hx
  have hl := trunkPieces_length_le ss
  dsimp [B] at hb
  rw [hlen] at hl ⊢
  omega

/-- Relative guard inequalities become uniform integer guard slack under
bounded approximation errors. This also allows a bounded central-edge loss. -/
theorem approximated_half_guard (D c k q : ℕ) (a g : ℝ) (hag : a ≤ g)
    (ha : |(D:ℝ)*a-k| ≤ c) (hg : |(D:ℝ)*g-q| ≤ c) : k ≤ q+2*c := by
  have hmul := mul_le_mul_of_nonneg_left hag (Nat.cast_nonneg D)
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨hg1,hg2⟩ := abs_le.mp hg
  have hh : (k:ℝ) ≤ (q:ℝ)+2*c := by linarith
  exact_mod_cast hh

end ExactPath
