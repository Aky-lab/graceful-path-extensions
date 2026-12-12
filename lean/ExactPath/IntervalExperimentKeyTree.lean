import ExactPath.IntervalExperimentEncoding

namespace ExactPath.IntervalExperiment

/-- An exact, immutable search tree of integer serialization keys. There is no
hashing. Search soundness below needs no external balancing or ordering claim. -/
inductive KeyTree where
  | nil
  | node (left : KeyTree) (key : ℕ) (right : KeyTree)
  deriving Inhabited

def KeyTree.keys : KeyTree → List ℕ
  | .nil => []
  | .node l k r => l.keys ++ k :: r.keys

def KeyTree.size : KeyTree → ℕ
  | .nil => 0
  | .node l _ r => l.size+r.size+1

def KeyTree.contains (key : ℕ) : KeyTree → Bool
  | .nil => false
  | .node l k r => if key<k then l.contains key else if k<key then r.contains key else true

def KeyTree.all (p : ℕ → Bool) : KeyTree → Bool
  | .nil => true
  | .node l k r => l.all p && p k && r.all p

/-- Linear certificate of strict ordering and therefore uniqueness. -/
def KeyTree.check : KeyTree → ℕ → ℕ → Bool
  | .nil, _, _ => true
  | .node l k r, lo, hi => decide (lo≤k ∧ k<hi) && l.check lo k && r.check (k+1) hi

@[simp] theorem KeyTree.keys_length (t : KeyTree) : t.keys.length=t.size := by
  induction t with
  | nil => rfl
  | node l k r ihl ihr => simp [keys, size, ihl, ihr]; omega

theorem KeyTree.contains_sound {t : KeyTree} {key : ℕ} (h : t.contains key=true) :
    key ∈ t.keys := by
  induction t with
  | nil => simp [contains] at h
  | node l k r ihl ihr =>
    simp only [contains] at h
    split_ifs at h with hlt hgt
    · simp [keys, ihl h]
    · simp [keys, ihr h]
    · have he : key=k := by omega
      simp [keys, he]

@[simp] theorem KeyTree.all_iff (t : KeyTree) (p : ℕ → Bool) :
    t.all p=true ↔ ∀ k∈t.keys, p k=true := by
  induction t with
  | nil => simp [all, keys]
  | node l k r ihl ihr => simp [all, keys, ihl, ihr, and_assoc, or_imp, forall_and]

theorem KeyTree.check_sound {t : KeyTree} {lo hi : ℕ} (h : t.check lo hi=true) :
    t.keys.Nodup ∧ ∀ k∈t.keys, lo≤k ∧ k<hi := by
  induction t generalizing lo hi with
  | nil => simp [keys]
  | node l k r ihl ihr =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hk,hl⟩,hr⟩ := h
    obtain ⟨hnl,hbl⟩ := ihl hl
    obtain ⟨hnr,hbr⟩ := ihr hr
    constructor
    · apply List.nodup_append.mpr
      refine ⟨hnl,?_,?_⟩
      · apply List.nodup_cons.mpr
        exact ⟨fun hm => by have := hbr k hm; omega,hnr⟩
      · intro x hx y hy hxy
        subst y
        change x ∈ k :: r.keys at hy
        have hxl := hbl x hx
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · omega
        · have := hbr x hy; omega
    · intro x hx
      simp only [keys, List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · have := hbl x hx; omega
      · exact hk
      · have := hbr x hx; omega

end ExactPath.IntervalExperiment
