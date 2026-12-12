import ExactPath.QuotientPacketRecursion

namespace ExactPath.QuotientPacket

/-- Quarter-width arithmetic allowing an additive local exit-port error. -/
theorem tolerant_margin_window (A B c : ℕ) (h : 8*(B+c)+16≤A) :
    (c : ℤ)<(A/4 : ℕ)-(B : ℤ) ∧
      2*((A/4 : ℕ)+(B : ℤ))+2*c<(A : ℤ)-1 := by omega

universe u v w

/-- Robust rooted assembly when a component's old exit ports may drift by `c`
from its prescribed entry margin. Only the designated entry must be realizable;
exit ports can be arbitrary named vertices and may be reused. -/
theorem exists_tolerant_port_states
    {I : Type u} {Q : SimpleGraph I} {r : I} (E : RootedEdgeEncoding Q r)
    (Port : I → Type v) (State : I → Type w)
    (coord : ∀ i, State i → Port i → ℕ) (width start : ∀ i, Port i → ℕ)
    (entry : ∀ i, Port i) (exitPort : ∀ i, i≠r → Port (E.parent i))
    (P : ∀ i, i≠r → ℕ) (forward : ∀ i, i≠r → Bool)
    (n A D c K : ℕ) (hrank : ∀ i,E.rank i<n)
    (hlarge : 8*(n*(K+D+c)+c)+16≤A)
    (hw : ∀ i p,A≤width i p ∧ width i p≤A+D)
    (realize : ∀ i t, t<width i (entry i) →
      (c : ℤ)≤margin (width i (entry i)) t →
      2*margin (width i (entry i)) t+2*c<(width i (entry i) : ℤ)-1 →
      ∃ F : State i,coord i F (entry i)=t ∧
        ∀ q,|margin (width i q) (coord i F q)-margin (width i (entry i)) t|≤c)
    (drift : ∀ i (hi : i≠r) (t : ℤ),
      |trial t (start (E.parent i) (exitPort i hi)) (start i (entry i))
          (P i hi) (forward i hi)-t|≤K) :
    ∃ F : ∀ i, State i,
      coord r (F r) (entry r)=A/4 ∧
      (∀ i p,(c : ℤ)<margin (width i p) (coord i (F i) p) ∧
        2*margin (width i p) (coord i (F i) p)+2*c<(width i p : ℤ)-1) ∧
      ∀ i (hi : i≠r),
        |((start i (entry i) : ℤ)+coord i (F i) (entry i))-
          ((start (E.parent i) (exitPort i hi) : ℤ)+
            coord (E.parent i) (F (E.parent i)) (exitPort i hi))|=P i hi := by
  classical
  let R : ℤ := (A/4 : ℕ)
  let C : ℤ := K+D
  let S : ℤ := K+D+c
  let B : ℤ := n*S
  let level (i : I) : ℤ := c+(E.rank i : ℤ)*S
  have hC : 0≤C := by dsimp [C]; positivity
  have hS : 0≤S := by dsimp [S]; positivity
  have hcS : (c : ℤ)≤S := by dsimp [S]; omega
  have hwindow : (c : ℤ)<R-B ∧ 2*(R+B)+2*c<(A : ℤ)-1 := by
    have hh := tolerant_margin_window A (n*(K+D+c)) c hlarge
    dsimp [R,B,S]
    push_cast at hh
    exact hh
  have hwidth (i : I) (p : Port i) : (c : ℤ)<R-B ∧ 2*(R+B)+2*c<(width i p : ℤ)-1 := by
    have hh := hw i p
    constructor <;> omega
  have hbound (i : I) : level i≤B := by
    have hh : (E.rank i : ℤ)+1≤n := by have := hrank i; omega
    dsimp [level,B]
    nlinarith
  let Good (i : I) (F : State i) : Prop := ∀ p,
    R-level i≤margin (width i p) (coord i F p) ∧
    margin (width i p) (coord i F p)≤R+level i
  let States (i : I) := {F : State i // Good i F}
  have feasible (i : I) (p : Port i) (t : ℤ)
      (ht : R-B≤margin (width i p) t ∧ margin (width i p) t≤R+B) :
      0≤t ∧ t<width i p ∧ (c : ℤ)≤margin (width i p) t ∧
        2*margin (width i p) t+2*c<(width i p : ℤ)-1 := by
    have hh := hwidth i p
    have hm := margin_bounds ht.1 ht.2 (by omega) (by omega)
    exact ⟨hm.1,hm.2.1,by omega,by omega⟩
  have hrootMargin : margin (width r (entry r)) (A/4 : ℕ)=R := by
    have hh := hw r (entry r)
    have hA : 16≤A := by omega
    dsimp [margin,R]
    omega
  have hB : 0≤B := by dsimp [B]; positivity
  have hrootFeasible := feasible r (entry r) (A/4 : ℕ) (by rw [hrootMargin]; constructor <;> omega)
  obtain ⟨Froot,hrootCoord,hrootAll⟩ := realize r (A/4) (by omega)
    hrootFeasible.2.2.1 hrootFeasible.2.2.2
  have hrootGood : Good r Froot := by
    intro p
    have hh := hrootAll p
    rw [hrootMargin,abs_le] at hh
    change R-level r≤_ ∧ _≤R+level r
    simp only [level,E.root_rank,Nat.cast_zero,zero_mul,add_zero]
    constructor <;> omega
  let rootState : States r := ⟨Froot,hrootGood⟩
  let Rel (i : I) (parent : States (E.parent i)) (child : States i) : Prop :=
    ∀ hi : i≠r,
      |((start i (entry i) : ℤ)+coord i child.val (entry i))-
        ((start (E.parent i) (exitPort i hi) : ℤ)+
          coord (E.parent i) parent.val (exitPort i hi))|=P i hi
  have next (i : I) (hi : i≠r) (parent : States (E.parent i)) :
      ∃ child : States i,Rel i parent child := by
    let p := exitPort i hi
    let q := entry i
    let t : ℤ := coord (E.parent i) parent.val p
    let s := trial t (start (E.parent i) p) (start i q) (P i hi) (forward i hi)
    have hd : |s-t|≤K := drift i hi t
    have hwp := hw (E.parent i) p
    have hwq := hw i q
    have hdw : |(width i q : ℤ)-width (E.parent i) p|≤D := by rw [abs_le]; constructor <;> omega
    have hm : |margin (width i q) s-margin (width (E.parent i) p) t|≤C := margin_drift hd hdw
    have hp := parent.property p
    change R-level (E.parent i)≤margin (width (E.parent i) p) t ∧
      margin (width (E.parent i) p) t≤R+level (E.parent i) at hp
    have hstep : (E.rank (E.parent i) : ℤ)+1≤E.rank i := by have := E.parent_lt i hi; omega
    have hlevel : level (E.parent i)+C+c≤level i := by
      dsimp [level,C,S]
      nlinarith
    rw [abs_le] at hm
    have hnew : R-(level (E.parent i)+C)≤margin (width i q) s ∧
        margin (width i q) s≤R+(level (E.parent i)+C) := by constructor <;> omega
    have hs := feasible i q s (by have hh := hbound i; constructor <;> omega)
    dsimp only [q] at hs hnew
    have hnat : (s.toNat : ℤ)=s := Int.toNat_of_nonneg hs.1
    obtain ⟨F,hcoord,hall⟩ := realize i s.toNat (by omega)
      (by rw [hnat]; exact hs.2.2.1) (by rw [hnat]; exact hs.2.2.2)
    have hgood : Good i F := by
      intro z
      have hh := hall z
      rw [hnat,abs_le] at hh
      change R-level i≤_ ∧ _≤R+level i
      constructor <;> omega
    refine ⟨⟨F,hgood⟩,?_⟩
    intro hi'
    have hh := trial_realizes t (start (E.parent i) p) (start i q) (P i hi) (forward i hi)
    change |((start i q : ℤ)+coord i F q)-((start (E.parent i) p : ℤ)+t)|=P i hi
    rw [hcoord,hnat]
    exact hh
  obtain ⟨states,hroot,hrel⟩ := exists_propagation E States rootState Rel next
  refine ⟨fun i => (states i).val,?_,?_,?_⟩
  · dsimp only
    rw [hroot]
    exact hrootCoord
  · intro i p
    dsimp only
    have hh := (states i).property p
    have hb := hbound i
    have hw' := hwidth i p
    change R-level i≤margin (width i p) (coord i (states i).val p) ∧
      margin (width i p) (coord i (states i).val p)≤R+level i at hh
    constructor <;> omega
  · intro i hi
    exact hrel i hi hi

end ExactPath.QuotientPacket
