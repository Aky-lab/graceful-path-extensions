import ExactPath.NestedDepthSearchData
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.RCases

namespace ExactPath.NestedDepth
open FiniteReport
set_option maxHeartbeats 0

/-- The assigned vertex identities are in bounds and have their target ranks. -/
def Agrees (n : Nat) (f : Nat → Nat) (s : Assignment) : Prop :=
  ∀ p∈s, p.1<n ∧ f p.1=p.2

def BoundedInjective (n : Nat) (f : Nat → Nat) : Prop :=
  ∀ u v, u<n → v<n → f u=f v → u=v

def HasLengths (f : Nat → Nat) (d : Nat) (es : List (Nat × Nat)) : Prop :=
  ∀ k, 1≤k → k≤d → ∃ e∈es, distance (f e.1) (f e.2)=k

def InBounds (n : Nat) (es : List (Nat × Nat)) : Prop :=
  ∀ e∈es, e.1<n ∧ e.2<n

theorem agrees_cons {n f s u} (hs : Agrees n f s) (hu : u<n) :
    Agrees n f ((u,f u)::s) := by
  intro p hp
  rcases List.mem_cons.mp hp with h | h
  · subst p; exact ⟨hu,rfl⟩
  · exact hs p h

theorem fits_target {n f s u} (hi : BoundedInjective n f)
    (hs : Agrees n f s) (hu : u<n) : fits s u (f u)=true := by
  unfold fits
  split <;> rename_i he
  · rename_i p
    have hm := List.mem_of_find?_eq_some he
    have hp : p.1=u := by simpa using List.find?_some he
    have ha := (hs p hm).2
    simp only [hp] at ha
    simpa only [beq_iff_eq] using ha.symm
  · have hn : (s.any fun p => p.2==f u)=false := by
      apply List.any_eq_false.mpr
      intro p hp
      have hneq : p.1≠u := by
        have hh := List.find?_eq_none.mp he p hp
        simpa using hh
      have ha := hs p hp
      have hrank : p.2≠f u := by
        intro hr
        exact hneq (hi p.1 u ha.1 hu (ha.2.trans hr))
      simpa using hrank
    rw [hn]
    rfl

theorem choices_target {n f s u} (hs : Agrees n f s) (hb : f u<n) :
    f u∈choices n u s := by
  unfold choices
  split <;> rename_i he
  · rename_i p
    have hm := List.mem_of_find?_eq_some he
    have hu : p.1=u := by simpa using List.find?_some he
    have ha := (hs p hm).2
    simp only [hu] at ha
    simp [ha]
  · exact List.mem_range.mpr hb

theorem finish_complete {n f} (hi : BoundedInjective n f)
    (hb : ∀u,u<n → f u<n) :
    ∀ k u s, u+k≤n → Agrees n f s →
      (List.range' u k).map f ∈ finish n k u s := by
  intro k
  induction k with
  | zero => intro u s _ _; simp [finish]
  | succ k ih =>
    intro u s hk hs
    have hu : u<n := by omega
    apply List.mem_flatMap.mpr
    refine ⟨f u,choices_target hs (hb u hu),?_⟩
    rw [if_pos (fits_target hi hs hu)]
    apply List.mem_map.mpr
    refine ⟨(List.range' (u+1) k).map f,ih (u+1) ((u,f u)::s) (by omega)
      (agrees_cons hs hu),?_⟩
    rfl

/-- Every target's edge of the next length has one of the two enumerated
orientations, with a lower endpoint in the full legal placement range. -/
theorem next_complete {n d f s} (hd : 0<d)
    (hi : BoundedInjective n f) (hb : ∀u,u<n → f u<n)
    (hs : Agrees n f s.assignment) (he : InBounds n s.remaining)
    (hl : HasLengths f d s.remaining) :
    ∃ t∈next n d s, Agrees n f t.assignment ∧
      InBounds n t.remaining ∧ HasLengths f (d-1) t.remaining := by
  obtain ⟨e,hem,hed⟩ := hl d hd (Nat.le_refl d)
  have heb := he e hem
  have hu := hb e.1 heb.1
  have hv := hb e.2 heb.2
  have orient : ∃ p∈[e,(e.2,e.1)], p.1<n ∧ p.2<n ∧
      f p.1<n-d ∧ f p.2=f p.1+d := by
    by_cases h : f e.1≤f e.2
    · refine ⟨e,by simp,heb.1,heb.2,?_,?_⟩ <;> unfold distance at hed <;> omega
    · refine ⟨(e.2,e.1),by simp,heb.2,heb.1,?_,?_⟩ <;> unfold distance at hed <;> dsimp <;> omega
  obtain ⟨p,hpm,hp1,hp2,hpa,hpd⟩ := orient
  let t : SearchState := ⟨s.remaining.erase e,(p.2,f p.2)::(p.1,f p.1)::s.assignment⟩
  refine ⟨t,?_,agrees_cons (agrees_cons hs hp1) hp2,?_,?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨e,hem,List.mem_flatMap.mpr ⟨p,hpm,List.mem_flatMap.mpr ⟨f p.1,
      List.mem_range.mpr hpa,?_⟩⟩⟩
    have ha : addPair s.assignment p.1 (f p.1) p.2 (f p.1+d)=some t.assignment := by
      rw [←hpd]
      simp only [addPair,fits_target hi hs hp1,
        fits_target hi (agrees_cons hs hp1) hp2,Bool.true_and,ite_true]
      rfl
    rw [ha]
    exact List.mem_cons_self
  · intro q hq
    exact he q (List.mem_of_mem_erase hq)
  · intro k hk hkd
    obtain ⟨q,hqm,hqk⟩ := hl k hk (by omega)
    refine ⟨q,?_,hqk⟩
    apply (List.mem_erase_of_ne (show q≠e from ?_)).mpr hqm
    intro hq; subst q; omega

theorem search_complete {n f} (hi : BoundedInjective n f)
    (hb : ∀u,u<n → f u<n) :
    ∀ d s, Agrees n f s.assignment → InBounds n s.remaining →
      HasLengths f d s.remaining →
      (List.range n).map f ∈ search n d s := by
  intro d
  induction d with
  | zero =>
    intro s hs _ _
    simpa only [search,List.range_eq_range'] using finish_complete hi hb n 0 s.assignment
      (by omega) hs
  | succ d ih =>
    intro s hs he hl
    obtain ⟨t,ht,hta,htb,htl⟩ := next_complete (by omega : 0<d+1) hi hb hs he hl
    exact List.mem_flatMap.mpr ⟨t,ht,ih t hta htb (by simpa using htl)⟩

theorem namedOrders_sound {n es r} (h : r∈namedOrders n es) :
    namedGood n es r=true := (List.mem_filter.mp h).2

/-- Completeness is independent of the candidate generator and its inventory. -/
theorem namedOrders_complete {n es f} (hi : BoundedInjective n f)
    (hb : ∀u,u<n → f u<n) (he : InBounds n es)
    (hl : HasLengths f (n-1) es) (hg : namedGood n es ((List.range n).map f)=true) :
    (List.range n).map f ∈ namedOrders n es := by
  apply List.mem_filter.mpr
  exact ⟨search_complete hi hb (n-1) ⟨es,[]⟩ (by intro p hp; cases hp) he hl,hg⟩

#print axioms namedOrders_complete
#print axioms namedOrders_sound
end ExactPath.NestedDepth
