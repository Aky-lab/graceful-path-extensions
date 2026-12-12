import ExactPath.RegressionDomainCounts
import ExactPath.SixArmTransportShort
import Mathlib.Data.Multiset.Sort

/-! Exact correspondence between the 10,707 coded inputs and literal sorted
six-tuples in the reported short-cone test. -/
namespace ExactPath.RegressionClaims

def sixList (x : SixArmInputs) : List ℕ :=
  (x.1.val+2) :: (x.1.val+2+x.2.1.val) ::
    ((x.2.2.map (fun z => x.1.val+2+x.2.1.val+z.val) : Sym ℕ 4) : Multiset ℕ).sort (·≤·)

theorem sixList_injective : Function.Injective sixList := by
  rintro ⟨a,b,t⟩ ⟨a',b',t'⟩ h
  simp only [sixList,List.cons.injEq] at h
  have ha : a=a' := Fin.ext (by omega)
  cases ha
  have hb : b=b' := Fin.ext (by omega)
  cases hb
  have ht : t=t' := by
    apply Sym.map_injective (f := fun z : Fin (min (a.val+2) (17-a.val-b.val)) =>
      a.val+2+b.val+z.val) (fun z z' hz => Fin.ext (by
        change a.val+2+b.val+z.val=a.val+2+b.val+z'.val at hz
        omega)) 4
    apply Sym.coe_injective
    have he := congrArg (fun l : List ℕ => (l : Multiset ℕ)) h.2.2
    simpa using he
  cases ht
  rfl

 theorem sixList_length (x : SixArmInputs) : (sixList x).length=6 := by
  simp [sixList]

 theorem sixList_sorted (x : SixArmInputs) : (sixList x).Pairwise (·≤·) := by
  rcases x with ⟨a,b,t⟩
  simp only [sixList,List.pairwise_cons]
  refine ⟨?_,?_,Multiset.pairwise_sort _ _⟩
  · intro z hz
    simp only [List.mem_cons,Multiset.mem_sort,Sym.mem_coe,Sym.mem_map] at hz
    rcases hz with rfl | ⟨v,hv,rfl⟩ <;> omega
  · intro z hz
    simp only [Multiset.mem_sort,Sym.mem_coe,Sym.mem_map] at hz
    obtain ⟨v,hv,rfl⟩ := hz
    omega

 theorem sixList_bound (x : SixArmInputs) (z : ℕ) (hz : z ∈ sixList x) :
    2≤z ∧ z≤18 ∧ z<x.1.val+2+(x.1.val+2+x.2.1.val) := by
  rcases x with ⟨a,b,t⟩
  simp only [sixList,List.mem_cons,Multiset.mem_sort,Sym.mem_coe,Sym.mem_map] at hz
  dsimp only at ⊢
  have ha := a.isLt
  have hb := b.isLt
  rcases hz with rfl | rfl | ⟨v,hv,rfl⟩
  · omega
  · omega
  · have hv' := v.isLt
    simp only [lt_min_iff] at hv'
    omega

/-- The literal input set used by combinations-with-replacement: six ordered
widths in 2..18 and strict largest < first+second. The universal last condition
is equivalent to the largest condition because the list is sorted. -/
def SixTestList (l : List ℕ) : Prop :=
  ∃ a b c d e f : ℕ, l=[a,b,c,d,e,f] ∧
    2≤a ∧ a≤b ∧ b≤c ∧ c≤d ∧ d≤e ∧ e≤f ∧ f≤18 ∧ f<a+b

 theorem sixList_exact (l : List ℕ) : (∃ x : SixArmInputs, sixList x=l) ↔ SixTestList l := by
  constructor
  · rintro ⟨x,rfl⟩
    have hl := sixList_length x
    have hs := sixList_sorted x
    have hb := sixList_bound x
    have h0 : (sixList x).head? = some (x.1.val+2) := rfl
    have h1 : (sixList x).tail.head? = some (x.1.val+2+x.2.1.val) := rfl
    generalize he : sixList x=l at hl hs hb h0 h1 ⊢
    rcases l with _ | ⟨a,l⟩ <;> simp only [List.length_nil,List.length_cons] at hl
    · omega
    rcases l with _ | ⟨b,l⟩ <;> simp only [List.length_nil,List.length_cons] at hl
    · omega
    rcases l with _ | ⟨c,l⟩ <;> simp only [List.length_nil,List.length_cons] at hl
    · omega
    rcases l with _ | ⟨d,l⟩ <;> simp only [List.length_nil,List.length_cons] at hl
    · omega
    rcases l with _ | ⟨e,l⟩ <;> simp only [List.length_nil,List.length_cons] at hl
    · omega
    rcases l with _ | ⟨f,l⟩ <;> simp only [List.length_nil,List.length_cons] at hl
    · omega
    have hn : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp only [List.head?_cons,List.tail_cons,Option.some.injEq] at h0 h1
    simp [List.pairwise_cons] at hs
    have ha := hb a (by simp)
    have hf := hb f (by simp)
    exact ⟨a,b,c,d,e,f,rfl,ha.1,hs.1.1,hs.2.1.1,hs.2.2.1.1,
      hs.2.2.2.1.1,hs.2.2.2.2,hf.2.1,by omega⟩
  · rintro ⟨a,b,c,d,e,f,rfl,ha,hab,hbc,hcd,hde,hef,hf,hcone⟩
    let A : Fin 17 := ⟨a-2,by omega⟩
    let B : Fin (17-A.val) := ⟨b-a,by dsimp [A];omega⟩
    have hbound (z : ℕ) (hlo : b≤z) (hhi : z≤f) :
        z-b < min (A.val+2) (17-A.val-B.val) := by
      dsimp [A,B]
      apply lt_min <;> omega
    let C : Fin (min (A.val+2) (17-A.val-B.val)) := ⟨c-b,hbound c hbc (by omega)⟩
    let D : Fin (min (A.val+2) (17-A.val-B.val)) := ⟨d-b,hbound d (by omega) (by omega)⟩
    let E : Fin (min (A.val+2) (17-A.val-B.val)) := ⟨e-b,hbound e (by omega) hef⟩
    let F : Fin (min (A.val+2) (17-A.val-B.val)) := ⟨f-b,hbound f (by omega) le_rfl⟩
    let T : Sym (Fin (min (A.val+2) (17-A.val-B.val))) 4 := ⟨[C,D,E,F],rfl⟩
    refine ⟨⟨A,B,T⟩,?_⟩
    have heq : (T.map (fun z => A.val+2+B.val+z.val) : Multiset ℕ) = [c,d,e,f] := by
      change ([A.val+2+B.val+C.val,A.val+2+B.val+D.val,
        A.val+2+B.val+E.val,A.val+2+B.val+F.val] : Multiset ℕ)=_
      have hc' : A.val+2+B.val+C.val=c := by dsimp [A,B,C];omega
      have hd' : A.val+2+B.val+D.val=d := by dsimp [A,B,D];omega
      have he' : A.val+2+B.val+E.val=e := by dsimp [A,B,E];omega
      have hf' : A.val+2+B.val+F.val=f := by dsimp [A,B,F];omega
      rw [hc',hd',he',hf']
    simp only [sixList,heq,Multiset.coe_sort]
    rw [List.mergeSort_eq_self]
    · have ha' : A.val+2=a := by dsimp [A];omega
      have hb' : A.val+2+B.val=b := by dsimp [A,B];omega
      rw [hb',ha']
    · simp [List.pairwise_cons]
      omega

noncomputable def sixTestListEquiv : SixArmInputs ≃ {l : List ℕ // SixTestList l} :=
  Equiv.ofBijective (fun x => ⟨sixList x,(sixList_exact _).mp ⟨x,rfl⟩⟩) (by
    constructor
    · intro x y h
      exact sixList_injective (congrArg Subtype.val h)
    · rintro ⟨l,hl⟩
      obtain ⟨x,hx⟩ := (sixList_exact l).mpr hl
      exact ⟨x,Subtype.ext hx⟩)

noncomputable instance : Fintype {l : List ℕ // SixTestList l} :=
  Fintype.ofEquiv SixArmInputs sixTestListEquiv

/-- Exact number of literal sorted vectors in the source's six-arm test,
proved through an injective and exhaustive input encoding. -/
theorem six_test_lists_card : Fintype.card {l : List ℕ // SixTestList l}=10707 := by
  rw [← Fintype.card_congr sixTestListEquiv]
  exact six_arm_inputs_card

def sixWidths (x : SixArmInputs) (i : Fin 6) : ℕ :=
  (sixList x).get ⟨i.val, by rw [sixList_length];exact i.isLt⟩

theorem sixWidths_monotone (x : SixArmInputs) : Monotone (sixWidths x) := by
  intro i j hij
  exact (sixList_sorted x).sortedLE.monotone_get (show
    (⟨i.val,by rw [sixList_length];exact i.isLt⟩ : Fin (sixList x).length) ≤
    ⟨j.val,by rw [sixList_length];exact j.isLt⟩ from hij)

@[simp] theorem sixWidths_zero (x : SixArmInputs) : sixWidths x 0=x.1.val+2 := rfl
@[simp] theorem sixWidths_one (x : SixArmInputs) :
    sixWidths x 1=x.1.val+2+x.2.1.val := rfl

theorem sixWidths_positive (x : SixArmInputs) : 0<sixWidths x 0 := by simp

theorem sixWidths_cone (x : SixArmInputs) :
    sixWidths x 5<sixWidths x 0+sixWidths x 1 := by
  have h := sixList_bound x (sixWidths x 5) (List.get_mem _ _)
  simpa only [sixWidths_zero,sixWidths_one] using h.2.2

/-- Every one of the 10,707 inputs has the actual graceful packet tree claimed
by the short-cone construction; this is a universal proof, not a sampled check. -/
theorem six_test_graceful (x : SixArmInputs) :
    (SixArmShortCone.graph (sixWidths x) (sixWidths_monotone x)
      (sixWidths_positive x)).IsTree ∧
    Graceful (SixArmShortCone.graph (sixWidths x) (sixWidths_monotone x)
      (sixWidths_positive x)) :=
  SixArmShortCone.graceful_tree _ (sixWidths_monotone x)
    (sixWidths_positive x) (sixWidths_cone x)

theorem sixWidths_all_positive (x : SixArmInputs) (i : Fin 6) : 0<sixWidths x i :=
  lt_of_lt_of_le (sixWidths_positive x) (sixWidths_monotone x (Fin.zero_le i))

/-- Canonical source graph with actual leg lengths 2u₀−1,2u₁,…,2u₅,
including all graph expansion tests through width six. -/
theorem six_test_canonical (x : SixArmInputs) :
    (SpiderCanonical.sixGraph (sixWidths x) (sixWidths_all_positive x)).IsTree ∧
    ∃ f : GracefulLabeling
      (SpiderCanonical.sixGraph (sixWidths x) (sixWidths_all_positive x))
      (2*(∑ i,sixWidths x i)-1),
      (f.label (SpiderCanonical.sixHub (sixWidths x) (sixWidths_all_positive x))).val=0 :=
  ⟨SixArmTransport.short_tree _ (sixWidths_monotone x) (sixWidths_all_positive x)
    (sixWidths_cone x),
   SixArmTransport.short_graceful_zero _ (sixWidths_monotone x) (sixWidths_all_positive x)
    (sixWidths_cone x)⟩

end ExactPath.RegressionClaims
