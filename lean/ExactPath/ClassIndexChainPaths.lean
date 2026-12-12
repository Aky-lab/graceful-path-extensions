import ExactPath.ClassIndexChain
import ExactPath.PathOrdersGraph

namespace ExactPath

/-- Actual path indexing with precisely specified input and outgoing deficit,
including the singleton case. The midpoint exclusion is exactly the supplied
positive endpoint theorem, with no completeness claim about forbidden indices. -/
theorem exists_transmitting_path (n t : ℕ) (ht : AllowedPathEndpoint n t) :
    ∃ F : AlphaIndexing (SimpleGraph.pathGraph n) ((n+1)/2) (n/2),
      classIndex (F.vertex (pathFirst ht.pos)) = t ∧
      (n+1)/2-1-classIndex (F.vertex (pathLast ht.pos)) = t := by
  obtain ⟨F, hin, hout, _⟩ := exists_alpha_indexing_path n t ht
  refine ⟨F, hin, ?_⟩
  rw [hout]
  have := ht.1
  omega

/-- Both trunk links at the root of a side arm use the same actual endpoint. -/
theorem exists_reflecting_sideArm (d t : ℕ) (ht : AllowedPathEndpoint (d+1) t) :
    ∃ F : AlphaIndexing (SimpleGraph.pathGraph (d+1)) ((d+2)/2) ((d+1)/2),
      classIndex (F.vertex (pathFirst ht.pos)) = t ∧
      ((d+2)/2)-1-classIndex (F.vertex (pathFirst ht.pos)) = d/2-t := by
  obtain ⟨F, hin, _⟩ := exists_alpha_indexing_path (d+1) t ht
  refine ⟨F, hin, ?_⟩
  rw [hin]
  omega

/-- The endpoint theorem expressed using the actual endpoint's color class,
so it can be fed directly to the graph joining operation. -/
theorem exists_path_ports (n t : ℕ) (ht : AllowedPathEndpoint n t) :
    ∃ F : AlphaIndexing (SimpleGraph.pathGraph n) ((n+1)/2) (n/2),
      classIndex (F.vertex (pathFirst ht.pos)) = t ∧
      classDeficit (F.vertex (pathFirst ht.pos)) = (n+1)/2-1-t ∧
      classDeficit (F.vertex (pathLast ht.pos)) = t := by
  obtain ⟨F, hin, hout, hfirst, hlast⟩ := exists_alpha_indexing_path n t ht
  refine ⟨F, hin, ?_, ?_⟩
  · cases h : F.vertex (pathFirst ht.pos) with
    | inl i => simpa [classDeficit, h, classIndex] using congrArg (fun x => (n+1)/2-1-x) hin
    | inr i => simp [h] at hfirst
  · have ht' := ht.1
    cases h : F.vertex (pathLast ht.pos) with
    | inl i =>
      simp [h, classIndex] at hout
      simp [classDeficit]
      omega
    | inr i =>
      simp [h] at hlast
      have hn : n%2 ≠ 1 := by simpa using hlast
      simp [h, classIndex] at hout
      simp [classDeficit]
      omega

universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
variable {a b c d : ℕ}

/-- Any piece can be oriented to accept a prescribed preceding deficit.
The output is an indexing of the actual bridged graph, and its output deficit
is the piece's local deficit. -/
theorem append_oriented_piece (f : AlphaIndexing G a b) (g : AlphaIndexing H c d)
    (r : V) (w z : W)
    (hm : classDeficit (f.vertex r) = classIndex (g.vertex w)) :
    ∃ A B, ∃ F : AlphaIndexing (bridgeGraph G H r w) A B,
      classDeficit (F.vertex (.inr z)) = classDeficit (g.vertex z) := by
  by_cases hc : (f.vertex r).isLeft ≠ (g.vertex w).isLeft
  · exact ⟨a+c, b+d, f.append g r w hc hm, f.append_deficit g r w z hc hm⟩
  · have hc' : (f.vertex r).isLeft ≠ (g.swapClasses.vertex w).isLeft := by
      rw [swapClasses_color]
      cases h1 : (f.vertex r).isLeft <;> cases h2 : (g.vertex w).isLeft <;> simp_all
    have hm' : classDeficit (f.vertex r) = classIndex (g.swapClasses.vertex w) := by
      simpa using hm
    refine ⟨a+d, b+c, f.append g.swapClasses r w hc' hm', ?_⟩
    rw [AlphaIndexing.append_deficit, swapClasses_deficit]

/-- A nonempty connector path transmits the attachment index through its two
actual tips, regardless of its parity or the previous piece's orientation. -/
theorem append_transmitting_path (f : AlphaIndexing G a b) (r : V)
    (n t : ℕ) (ht : AllowedPathEndpoint n t)
    (hm : classDeficit (f.vertex r) = t) :
    ∃ A B, ∃ F : AlphaIndexing
      (bridgeGraph G (SimpleGraph.pathGraph n) r (pathFirst ht.pos)) A B,
      classDeficit (F.vertex (.inr (pathLast ht.pos))) = t := by
  obtain ⟨g, hin, _, hout⟩ := exists_path_ports n t ht
  obtain ⟨A, B, F, hF⟩ := append_oriented_piece f g r (pathFirst ht.pos)
    (pathLast ht.pos) (hm.trans hin.symm)
  exact ⟨A, B, F, hF.trans hout⟩

/-- Attaching the next junction and its side arm reflects the index at that
same junction, on the actual bridge graph. -/
theorem append_reflecting_sideArm (f : AlphaIndexing G a b) (r : V)
    (d t : ℕ) (ht : AllowedPathEndpoint (d+1) t)
    (hm : classDeficit (f.vertex r) = t) :
    ∃ A B, ∃ F : AlphaIndexing
      (bridgeGraph G (SimpleGraph.pathGraph (d+1)) r (pathFirst ht.pos)) A B,
      classDeficit (F.vertex (.inr (pathFirst ht.pos))) = d/2-t := by
  obtain ⟨g, hin, hroot, _⟩ := exists_path_ports (d+1) t ht
  obtain ⟨A, B, F, hF⟩ := append_oriented_piece f g r (pathFirst ht.pos)
    (pathFirst ht.pos) (hm.trans hin.symm)
  refine ⟨A, B, F, ?_⟩
  rw [hF, hroot]
  omega

/-- The finite recurrence for the trunk attachment indices. -/
def sideArmOrbit (h : ℕ → ℕ) (initial : ℕ) : ℕ → ℕ
  | 0 => initial
  | i+1 => h i - sideArmOrbit h initial i

@[simp] theorem sideArmOrbit_zero (h : ℕ → ℕ) (initial : ℕ) :
    sideArmOrbit h initial 0 = initial := rfl
@[simp] theorem sideArmOrbit_succ (h : ℕ → ℕ) (initial i : ℕ) :
    sideArmOrbit h initial (i+1) = h i - sideArmOrbit h initial i := rfl

/-- Monotone half-lengths make the zero-start recurrence stay feasible at
arbitrarily many junctions, with no bound on their size or count. -/
theorem sideArmOrbit_monotone_bound (h : ℕ → ℕ) (hm : Monotone h) (i : ℕ) :
    sideArmOrbit h 0 i ≤ h i := by
  cases i with
  | zero => simp
  | succ i =>
    exact (Nat.sub_le _ _).trans (hm (by omega))

theorem sideArmOrbit_previous_bound (h : ℕ → ℕ) (i : ℕ) :
    sideArmOrbit h 0 (i+1) ≤ h i := Nat.sub_le _ _

/-- For odd arms every index in the required interval is allowed. -/
theorem oddArm_allowed (h t : ℕ) (ht : t ≤ h) :
    AllowedPathEndpoint ((2*h+1)+1) t := by
  constructor <;> omega

/-- Even connector/exterior orders at least twice `h+1` support every
index in `[0,h]`. -/
theorem evenConnector_allowed (width h t : ℕ) (hw : h+1 ≤ width) (ht : t ≤ h) :
    AllowedPathEndpoint (2*width) t := by
  constructor <;> omega

/-- The monotone odd-arm example satisfies all junction endpoint tests. -/
theorem monotone_oddArms_pass (h : ℕ → ℕ) (hm : Monotone h) (i : ℕ) :
    AllowedPathEndpoint ((2*h i+1)+1) (sideArmOrbit h 0 i) :=
  oddArm_allowed _ _ (sideArmOrbit_monotone_bound h hm i)

/-- The corresponding interior connectors pass the same index unchanged. -/
theorem monotone_connectors_pass (h : ℕ → ℕ) (width i : ℕ)
    (hw : h i+1 ≤ width) :
    AllowedPathEndpoint (2*width) (sideArmOrbit h 0 (i+1)) :=
  evenConnector_allowed _ _ _ hw (sideArmOrbit_previous_bound h i)

end ExactPath
