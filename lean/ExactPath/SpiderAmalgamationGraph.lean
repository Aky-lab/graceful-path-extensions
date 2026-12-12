import ExactPath.Basic
import ExactPath.Transform

/-! # Literal vertex amalgamation with complete edge identities

The shared vertex is retained from the left graph; precisely the marked
vertex is removed from the right summand. No other vertices are identified.
-/
namespace ExactPath.SpiderAmalgamation
universe u v
variable {V : Type u} {W : Type v}

abbrev Vertex (V : Type u) (W : Type v) (w : W) := V ⊕ {y : W // y≠w}

noncomputable def right (r : V) (w : W) (y : W) : Vertex V W w := by
  classical
  exact if h : y=w then Sum.inl r else Sum.inr ⟨y,h⟩

@[simp] theorem right_mark (r : V) (w : W) : right r w w=Sum.inl r := by
  simp [right]

 theorem right_injective (r : V) (w : W) : Function.Injective (right r w) := by
  classical
  intro x y h
  unfold right at h
  split_ifs at h <;> simp_all

abbrev Edge (G : SimpleGraph V) (H : SimpleGraph W) := G.edgeSet ⊕ H.edgeSet
noncomputable def endpoints (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W) :
    Edge G H → Sym2 (Vertex V W w)
  | .inl e => e.val.map Sum.inl
  | .inr e => e.val.map (right r w)

noncomputable def graph (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W) :=
  SimpleGraph.fromEdgeSet (Set.range (endpoints G H r w))

 theorem endpoints_injective (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W) :
    Function.Injective (endpoints G H r w) := by
  classical
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      apply congrArg Sum.inl
      apply Subtype.ext
      exact Sym2.map.injective Sum.inl_injective hab
    | inr b =>
      rcases a with ⟨a,ha⟩
      rcases b with ⟨b,hb⟩
      induction a using Sym2.inductionOn with
      | _ x y =>
        induction b using Sym2.inductionOn with
        | _ z t =>
          change s(Sum.inl x,Sum.inl y)=s(right r w z,right r w t) at hab
          have hzt : z≠t := H.ne_of_adj hb
          simp only [Sym2.eq_iff] at hab
          unfold right at hab
          split_ifs at hab <;> simp_all
  | inr a =>
    cases b with
    | inl b =>
      rcases a with ⟨a,ha⟩
      rcases b with ⟨b,hb⟩
      induction a using Sym2.inductionOn with
      | _ z t =>
        induction b using Sym2.inductionOn with
        | _ x y =>
          change s(right r w z,right r w t)=s(Sum.inl x,Sum.inl y) at hab
          have hzt : z≠t := H.ne_of_adj ha
          simp only [Sym2.eq_iff] at hab
          unfold right at hab
          split_ifs at hab <;> simp_all
    | inr b =>
      apply congrArg Sum.inr
      apply Subtype.ext
      exact Sym2.map.injective (right_injective r w) hab

 theorem endpoints_not_diag (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W)
    (e : Edge G H) : ¬(endpoints G H r w e).IsDiag := by
  cases e with
  | inl e =>
    rcases e with ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y => simpa [endpoints] using G.ne_of_adj he
  | inr e =>
    rcases e with ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [endpoints,Sym2.map_mk,Sym2.mk_isDiag_iff]
      intro h
      exact H.ne_of_adj he ((right_injective r w) h)

 theorem edgeSet (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W) :
    (graph G H r w).edgeSet=Set.range (endpoints G H r w) := by
  rw [graph,SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact fun h => h.1
  · rintro ⟨a,rfl⟩
    exact ⟨⟨a,rfl⟩,endpoints_not_diag G H r w a⟩

noncomputable def edge (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W)
    (e : Edge G H) : (graph G H r w).edgeSet :=
  ⟨endpoints G H r w e,by rw [edgeSet]; exact ⟨e,rfl⟩⟩

noncomputable def edgeEquiv (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W) :
    Edge G H ≃ (graph G H r w).edgeSet :=
  Equiv.ofBijective (edge G H r w) ⟨
    fun _ _ h => endpoints_injective G H r w (congrArg Subtype.val h),by
      rintro ⟨e,he⟩
      rw [edgeSet] at he
      obtain ⟨a,rfl⟩ := he
      exact ⟨a,rfl⟩⟩

end ExactPath.SpiderAmalgamation
