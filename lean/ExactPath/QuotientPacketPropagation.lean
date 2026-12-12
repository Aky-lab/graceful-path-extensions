import ExactPath.QuotientPacketRecursion

namespace ExactPath.QuotientPacket

universe u v w

/-- Rooted robust propagation from actual local endpoint realizers. The states
can be complete alpha indexings: the theorem makes one consistent choice per
packet and proves every bridge equation, including reused exit ports. -/
theorem exists_robust_port_states
    {I : Type u} {Q : SimpleGraph I} {r : I} (E : RootedEdgeEncoding Q r)
    (Port : I → Type v) (State : I → Type w)
    (coord : ∀ i, State i → Port i → ℕ) (width start : ∀ i, Port i → ℕ)
    (rootPort : Port r)
    (entry : ∀ i, i≠r → Port i)
    (exitPort : ∀ i, i≠r → Port (E.parent i))
    (P : ∀ i, i≠r → ℕ) (forward : ∀ i, i≠r → Bool)
    (n A D : ℕ) (hrank : ∀ i, E.rank i<n)
    (hlarge : 8*n*(2*n+1)*D+16≤A)
    (hw : ∀ i p, A≤width i p ∧ width i p≤A+D)
    (realize : ∀ i p t, t<width i p → 2*t≠width i p-1 →
      ∃ F : State i, coord i F p=t ∧
        ∀ q, margin (width i q) (coord i F q)=margin (width i p) t)
    (drift : ∀ i (hi : i≠r) (t : ℤ),
      |trial t (start (E.parent i) (exitPort i hi)) (start i (entry i hi))
          (P i hi) (forward i hi)-t| ≤ 2*n*D) :
    ∃ F : ∀ i, State i,
      coord r (F r) rootPort=A/4 ∧
      (∀ i p, 0 < margin (width i p) (coord i (F i) p) ∧
        2*margin (width i p) (coord i (F i) p)<(width i p : ℤ)-1) ∧
      ∀ i (hi : i≠r),
        |((start i (entry i hi) : ℤ)+coord i (F i) (entry i hi))-
          ((start (E.parent i) (exitPort i hi) : ℤ)+
            coord (E.parent i) (F (E.parent i)) (exitPort i hi))|=P i hi := by
  classical
  let R : ℤ := (A/4 : ℕ)
  let C : ℤ := (2*n+1)*D
  let B : ℤ := n*C
  have hC : 0≤C := by dsimp [C]; positivity
  have hwindow : 0<R-B ∧ 2*(R+B)<(A : ℤ)-1 := by
    have hh := robust_margin_window n A D hlarge
    dsimp [R,B,C]
    simp only [mul_assoc] at hh ⊢
    omega
  have hwidth (i : I) (p : Port i) : 0<R-B ∧ 2*(R+B)<(width i p : ℤ)-1 := by
    have hh := hw i p
    constructor <;> omega
  let Good (i : I) (F : State i) : Prop := ∀ p,
    R-(E.rank i : ℤ)*C ≤ margin (width i p) (coord i F p) ∧
    margin (width i p) (coord i F p) ≤ R+(E.rank i : ℤ)*C
  let S (i : I) := {F : State i // Good i F}
  have hbound (i : I) : (E.rank i : ℤ)*C≤B := by
    have hh := hrank i
    dsimp [B]
    exact mul_le_mul_of_nonneg_right (by omega) hC
  have feasible (i : I) (p : Port i) (t : ℤ)
      (ht : R-B≤margin (width i p) t ∧ margin (width i p) t≤R+B) :
      0≤t ∧ t<width i p ∧ 2*t≠(width i p : ℤ)-1 := by
    have hh := hwidth i p
    exact margin_bounds ht.1 ht.2 (by omega) hh.2
  have hrootMargin : margin (width r rootPort) (A/4 : ℕ)=R := by
    have hh := hw r rootPort
    have hA : 16≤A := by omega
    dsimp [margin,R]
    omega
  have hrootFeasible := feasible r rootPort (A/4 : ℕ) (by rw [hrootMargin]; dsimp [B]; constructor <;> nlinarith)
  obtain ⟨Froot,hrootCoord,hrootAll⟩ := realize r rootPort (A/4)
    (by omega) (by omega)
  have hrootGood : Good r Froot := by
    intro p
    rw [hrootAll p,hrootMargin,E.root_rank]
    simp
  let rootState : S r := ⟨Froot,hrootGood⟩
  let Rel (i : I) (parent : S (E.parent i)) (child : S i) : Prop :=
    ∀ hi : i≠r,
      |((start i (entry i hi) : ℤ)+coord i child.val (entry i hi))-
        ((start (E.parent i) (exitPort i hi) : ℤ)+
          coord (E.parent i) parent.val (exitPort i hi))|=P i hi
  have next (i : I) (hi : i≠r) (parent : S (E.parent i)) : ∃ child : S i, Rel i parent child := by
    let p := exitPort i hi
    let q := entry i hi
    let t : ℤ := coord (E.parent i) parent.val p
    let s := trial t (start (E.parent i) p) (start i q) (P i hi) (forward i hi)
    have hd : |s-t|≤(2*n*D : ℕ) := drift i hi t
    have hwp := hw (E.parent i) p
    have hwq := hw i q
    have hdw : |(width i q : ℤ)-width (E.parent i) p|≤D := by rw [abs_le]; constructor <;> omega
    have hm : |margin (width i q) s-margin (width (E.parent i) p) t|≤C := by
      have hh := margin_drift hd hdw
      dsimp [C]
      push_cast at hh ⊢
      nlinarith
    have hp := parent.property p
    have hstep := E.parent_lt i hi
    have hlevel : (E.rank (E.parent i) : ℤ)*C+C≤(E.rank i : ℤ)*C := by
      have hh : (E.rank (E.parent i) : ℤ)+1≤E.rank i := by omega
      nlinarith
    have hnew : R-(E.rank i : ℤ)*C≤margin (width i q) s ∧
        margin (width i q) s≤R+(E.rank i : ℤ)*C := by
      rw [abs_le] at hm
      change R-(E.rank (E.parent i) : ℤ)*C≤margin (width (E.parent i) p) t ∧
        margin (width (E.parent i) p) t≤R+(E.rank (E.parent i) : ℤ)*C at hp
      constructor <;> omega
    have hs := feasible i q s (by have hh := hbound i; constructor <;> omega)
    have hnat : (s.toNat : ℤ)=s := Int.toNat_of_nonneg hs.1
    obtain ⟨F,hcoord,hall⟩ := realize i q s.toNat (by omega) (by omega)
    have hgood : Good i F := by
      intro z
      rw [hall z,hnat]
      exact hnew
    refine ⟨⟨F,hgood⟩,?_⟩
    intro hi'
    have hh := trial_realizes t (start (E.parent i) p) (start i q) (P i hi) (forward i hi)
    change |((start i q : ℤ)+coord i F q)-((start (E.parent i) p : ℤ)+t)|=P i hi
    rw [hcoord,hnat]
    exact hh
  obtain ⟨states,hroot,hrel⟩ := exists_propagation E S rootState Rel next
  refine ⟨fun i => (states i).val,?_,?_,?_⟩
  · dsimp only
    rw [hroot]
    exact hrootCoord
  · intro i p
    dsimp only
    have hh := (states i).property p
    have hb := hbound i
    have hw' := hwidth i p
    change R-(E.rank i : ℤ)*C≤margin (width i p) (coord i (states i).val p) ∧
      margin (width i p) (coord i (states i).val p)≤R+(E.rank i : ℤ)*C at hh
    constructor <;> omega
  · intro i hi
    dsimp only
    exact hrel i hi hi

end ExactPath.QuotientPacket
