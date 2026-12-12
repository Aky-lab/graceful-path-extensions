import ExactPath.RegularGapInsertion

namespace ExactPath.RegularGap

universe u v
variable {U : Type u} {V : Type v} {K : SimpleGraph U} {G : SimpleGraph V} {n : ℕ}

/-- The prescribed gap for an attachment at rank r in an n+1-vertex order. -/
def ruleGap (f : GracefulLabeling G n) (parent : V) : ℕ := n+1-(f.label parent).val

theorem ruleGap_le (f : GracefulLabeling G n) (parent : V) : ruleGap f parent ≤ n+1 :=
  Nat.sub_le _ _

/-- The distance demanded at the new tip is exactly the first inserted distance. -/
theorem tip_distance_repeats (h r : ℕ) : leafDistance (r+1) h = leafDistance h r := by
  simp only [leafDistance, openRank, Nat.dist]
  split_ifs <;> omega

/-- The prescribed second cut is a suffix with the required missing length if
and only if that length is one. This is on the literal enlarged graph. -/
theorem tip_threshold_iff_one (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (hG : G.Connected) (h : ℕ) (hh : h ≤ n+1) (tip : U) (parent : V) {D : ℕ}
    (hrule : h = ruleGap f parent)
    (hc : HasThreshold G (fun x => (f.label x).val) h D)
    (hd : leafDistance h (f.label parent).val = D) :
    HasThreshold (LeafGraph K G tip parent) (leafRanks s f h hh)
      ((f.label parent).val+1) D ↔ D = 1 := by
  have hr := (f.label parent).isLt
  have hpos : 0 < h := by dsimp [ruleGap] at hrule; omega
  have hp : 0 < projectGap h ((f.label parent).val+1) := by
    dsimp [projectGap]; split_ifs <;> omega
  have hpn : projectGap h ((f.label parent).val+1) ≤ n+1 := by
    dsimp [projectGap]; split_ifs <;> omega
  constructor
  · intro hnext
    have hc' := threshold_projects s f h hh tip parent hc hnext
    have hproj : projectThreshold D D = D := by simp [projectThreshold]
    rw [hproj] at hc'
    have heq := gap_eq_of_threshold f hG hpos hh hp hpn hc hc'
    dsimp [projectGap] at heq
    dsimp [leafDistance, openRank, Nat.dist] at hd
    split_ifs at * <;> omega
  · intro hD
    have hDs : 1 ≤ D := by omega
    have ha := adjacent_thresholds s f h hh tip parent hDs hc hd
    by_cases hlo : (f.label parent).val < h
    · have hq : (f.label parent).val+1 = h := by
        dsimp [leafDistance, openRank, Nat.dist] at hd
        rw [if_pos hlo] at hd
        omega
      rw [hq]
      simpa only [if_pos hlo] using ha.1
    · have hq : (f.label parent).val+1 = h+1 := by
        dsimp [leafDistance, openRank, Nat.dist] at hd
        rw [if_neg hlo] at hd
        omega
      rw [hq]
      simpa only [if_neg hlo] using ha.2

/-- At the new tip, the same rule chooses the old parent's rank plus one. -/
theorem next_ruleGap (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (h : ℕ) (hh : h ≤ n+1) (tip : U) (parent : V)
    (f' : GracefulLabeling (LeafGraph K G tip parent) (0+n+1))
    (hf' : f'.label = intervalLabel s f h hh) (hrule : h = ruleGap f parent) :
    ruleGap f' (.inl tip) = (f.label parent).val+1 := by
  have ht : (f'.label (.inl tip)).val = h := by
    rw [hf']
    exact leafRanks_new s f h hh tip
  have hr := (f.label parent).isLt
  dsimp [ruleGap] at hrule ⊢
  rw [ht]
  omega

/-- Exact two-step obstruction: after a successful prescribed insertion, the same
rule can extend its new tip exactly when the first inserted length is one. -/
theorem tip_rule_continues_iff_one (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (hG : G.Connected) (h : ℕ) (hh : h ≤ n+1) (tip : U) (parent : V)
    (f' : GracefulLabeling (LeafGraph K G tip parent) (0+n+1))
    (hf' : f'.label = intervalLabel s f h hh) (hrule : h = ruleGap f parent) :
    IsGracefulOrder (LeafGraph K (LeafGraph K G tip parent) tip (.inl tip))
      (intervalLabel s f' (ruleGap f' (.inl tip)) (ruleGap_le f' (.inl tip))) ↔
      leafDistance h (f.label parent).val = 1 := by
  obtain ⟨D, hD, hDn, hc, hd⟩ := (leaf_graceful_iff s f h hh tip parent).mp ⟨f', hf'⟩
  have hq := next_ruleGap s f h hh tip parent f' hf' hrule
  have ht : (f'.label (.inl tip)).val = h := by
    rw [hf']; exact leafRanks_new s f h hh tip
  have hdist : leafDistance (ruleGap f' (.inl tip)) (f'.label (.inl tip)).val = D := by
    rw [hq, ht, tip_distance_repeats, hd]
  rw [leaf_graceful_iff]
  constructor
  · rintro ⟨A, hA, hAn, ha, hdistA⟩
    have hAD : A = D := by omega
    rw [hAD] at ha
    have hnext : HasThreshold (LeafGraph K G tip parent) (leafRanks s f h hh)
        ((f.label parent).val+1) D := by simpa only [hq, hf'] using ha
    have := (tip_threshold_iff_one s f hG h hh tip parent hrule hc hd).mp hnext
    omega
  · intro hone
    have hD1 : D = 1 := by omega
    refine ⟨D, hD, by omega, ?_, hdist⟩
    have hnext := (tip_threshold_iff_one s f hG h hh tip parent hrule hc hd).mpr hD1
    simpa only [hq, hf'] using hnext

/-- The inductive invariant for continuing with difference one at the marked tip. -/
def TipReady (f : GracefulLabeling G n) (parent : V) : Prop :=
  HasThreshold G (fun x => (f.label x).val) (ruleGap f parent) 1 ∧
    leafDistance (ruleGap f parent) (f.label parent).val = 1

/-- A ready tip has a literal successful successor which is ready again. No
existence of a ready first insertion is asserted. -/
theorem ready_successor (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (hG : G.Connected) (tip : U) (parent : V) (hready : TipReady f parent) :
    ∃ f' : GracefulLabeling (LeafGraph K G tip parent) (0+n+1),
      f'.label = intervalLabel s f (ruleGap f parent) (ruleGap_le f parent) ∧
      (LeafGraph K G tip parent).Connected ∧ TipReady f' (.inl tip) := by
  obtain ⟨f', hf'⟩ := (leaf_graceful_iff s f (ruleGap f parent) (ruleGap_le f parent) tip parent).mpr
    ⟨1, by omega, by omega, hready.1, hready.2⟩
  have hq := next_ruleGap s f (ruleGap f parent) (ruleGap_le f parent) tip parent f' hf' rfl
  have ht : (f'.label (.inl tip)).val = ruleGap f parent := by
    rw [hf']; exact leafRanks_new s f (ruleGap f parent) (ruleGap_le f parent) tip
  refine ⟨f', hf', ?_, ?_⟩
  · letI : Subsingleton U := ⟨fun x y => s.label.injective (Fin.ext (by
      have hx := (s.label x).isLt
      have hy := (s.label y).isLt
      omega))⟩
    letI : Nonempty U := ⟨tip⟩
    exact bridgeGraph_connected K G tip parent SimpleGraph.Connected.of_subsingleton hG
  · constructor
    · have hn := (tip_threshold_iff_one s f hG (ruleGap f parent) (ruleGap_le f parent)
        tip parent rfl hready.1 hready.2).mpr rfl
      simpa only [hq, hf'] using hn
    · rw [hq, ht, tip_distance_repeats]
      exact hready.2

/-- A finite chain of literal one-leaf insertions, each at the newly added tip,
each using the prescribed rule and preserving its entire predecessor vertex order. -/
inductive RuleChain {U : Type u} {K : SimpleGraph U} (s : GracefulLabeling K 0) (tip : U) :
    {V : Type u} → {G : SimpleGraph V} → {n : ℕ} → GracefulLabeling G n → V → ℕ → Prop
  | nil {V : Type u} {G : SimpleGraph V} {n : ℕ} (f : GracefulLabeling G n) (parent : V) :
      RuleChain s tip f parent 0
  | cons {V : Type u} {G : SimpleGraph V} {n k : ℕ} {f : GracefulLabeling G n} {parent : V}
      (f' : GracefulLabeling (LeafGraph K G tip parent) (0+n+1))
      (hf' : f'.label = intervalLabel s f (ruleGap f parent) (ruleGap_le f parent))
      (tail : RuleChain s tip f' (.inl tip) k) : RuleChain s tip f parent (k+1)

/-- Difference-one readiness yields chains of every finite length. The chain type
records actual graph growth and all intermediate graceful orders. -/
theorem ready_arbitrarily_many {U : Type u} {K : SimpleGraph U}
    (s : GracefulLabeling K 0) (tip : U) (k : ℕ) :
    ∀ {V : Type u} {G : SimpleGraph V} {n : ℕ} (f : GracefulLabeling G n) (parent : V),
      G.Connected → TipReady f parent → RuleChain s tip f parent k := by
  induction k with
  | zero => intro V G n f parent _ _; exact RuleChain.nil f parent
  | succ k ih =>
    intro V G n f parent hG hr
    obtain ⟨f', hf', hG', hr'⟩ := ready_successor s f hG tip parent hr
    exact RuleChain.cons f' hf' (ih f' (.inl tip) hG' hr')

/-- A successful first step of length one supplies the invariant needed for
arbitrarily many further prescribed steps at its tip. -/
theorem successful_one_tip_ready (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (hG : G.Connected) (tip : U) (parent : V)
    (f' : GracefulLabeling (LeafGraph K G tip parent) (0+n+1))
    (hf' : f'.label = intervalLabel s f (ruleGap f parent) (ruleGap_le f parent))
    (hone : leafDistance (ruleGap f parent) (f.label parent).val = 1) :
    TipReady f' (.inl tip) := by
  obtain ⟨D, _, _, hc, hd⟩ :=
    (leaf_graceful_iff s f (ruleGap f parent) (ruleGap_le f parent) tip parent).mp ⟨f', hf'⟩
  have hD : D = 1 := by omega
  rw [hD] at hc hd
  have hq := next_ruleGap s f (ruleGap f parent) (ruleGap_le f parent) tip parent f' hf' rfl
  have ht : (f'.label (.inl tip)).val = ruleGap f parent := by
    rw [hf']; exact leafRanks_new s f (ruleGap f parent) (ruleGap_le f parent) tip
  constructor
  · have hn := (tip_threshold_iff_one s f hG (ruleGap f parent) (ruleGap_le f parent)
      tip parent rfl hc hd).mpr rfl
    simpa only [hq, hf'] using hn
  · rw [hq, ht, tip_distance_repeats]
    exact hone

/-- The length-one converse really repeats indefinitely: for each requested
finite number of further steps there is a chain of actual graceful graph extensions. -/
theorem successful_one_arbitrarily_many {U V : Type u} {K : SimpleGraph U}
    {G : SimpleGraph V} {n : ℕ} (s : GracefulLabeling K 0) (f : GracefulLabeling G n)
    (hG : G.Connected) (tip : U) (parent : V)
    (f' : GracefulLabeling (LeafGraph K G tip parent) (0+n+1))
    (hf' : f'.label = intervalLabel s f (ruleGap f parent) (ruleGap_le f parent))
    (hone : leafDistance (ruleGap f parent) (f.label parent).val = 1) (k : ℕ) :
    RuleChain s tip f' (.inl tip) k := by
  have hr := successful_one_tip_ready s f hG tip parent f' hf' hone
  letI : Subsingleton U := ⟨fun x y => s.label.injective (Fin.ext (by
    have hx := (s.label x).isLt
    have hy := (s.label y).isLt
    omega))⟩
  letI : Nonempty U := ⟨tip⟩
  exact ready_arbitrarily_many s tip k f' (.inl tip)
    (bridgeGraph_connected K G tip parent SimpleGraph.Connected.of_subsingleton hG) hr

end ExactPath.RegularGap
