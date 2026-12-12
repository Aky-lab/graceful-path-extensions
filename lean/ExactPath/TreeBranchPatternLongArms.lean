import ExactPath.TreeBranchPatternMatchedPath
import ExactPath.TreeBranchPatternSpineDegree

/-! # Transfer actual leaf-to-junction separation to model arm lengths -/
namespace ExactPath.TreeBranchPattern
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A metric condition on actual walks, with no supplied shape decomposition. -/
def LeafJunctionSeparated (L : ℕ) : Prop :=
  ∀ {a b : V} (p : G.Walk a b), IsLeaf G a → 3 ≤ G.degree b → L ≤ p.length

variable {G}

 theorem marked_path_endpoint_leaf {m : ℕ} (f : Fin m ↪ V) (r x : Fin m)
    (hf : IsMarkedPath (G:=G) f r) (hx : x ≠ r)
    (hd : (SimpleGraph.pathGraph m).degree x = 1) : IsLeaf G (f x) := by
  obtain ⟨y,hy,hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hd
  refine ⟨f y,(hf.1 x y).mpr hy,?_⟩
  intro z hz
  obtain ⟨w,rfl⟩ := hf.2 x hx z hz
  exact congrArg f (hu w ((hf.1 x w).mp hz))

 theorem path_degree_two_internal {m : ℕ} (r : Fin m)
    (hd : (SimpleGraph.pathGraph m).degree r = 2) :
    0<r.val ∧ r.val+1<m := by
  have hcard := (SimpleGraph.pathGraph m).degree_lt_card_verts r
  simp only [Fintype.card_fin] at hcard
  have hm : 1<m := by omega
  constructor
  · by_contra h
    have he : r=pathFirst (show 0<m by omega) := Fin.ext (by dsimp [pathFirst]; omega)
    rw [he,pathFirst_degree m hm] at hd
    omega
  · by_contra h
    have he : r=pathLast (show 0<m by omega) := Fin.ext (by dsimp [pathLast]; have := r.isLt; omega)
    rw [he,pathLast_degree m hm] at hd
    omega

/-- A marked path's first endpoint witnesses its exact initial-arm length. -/
theorem marked_path_initial_bound {L m : ℕ} (hL : LeafJunctionSeparated G L)
    (f : Fin m ↪ V) (r : Fin m) (hf : IsMarkedPath (G:=G) f r)
    (hr : 0<r.val) (hb : 3≤G.degree (f r)) : L≤r.val := by
  let a : Fin m := ⟨0,by have := r.isLt; omega⟩
  have ha : IsLeaf G (f a) := marked_path_endpoint_leaf f r a hf
    (by intro h; have hh := congrArg Fin.val h; dsimp [a] at hh; omega)
    (by exact pathFirst_degree m (by have := r.isLt; omega))
  let F : SimpleGraph.pathGraph (r.val+1) →g G := {
    toFun := fun i => f ⟨i.val,by have := i.isLt; have := r.isLt; omega⟩
    map_rel' := by
      intro x y hxy
      apply (hf.1 _ _).mpr
      simpa only [SimpleGraph.pathGraph_adj] using hxy }
  let z : Fin (r.val+1) := ⟨0,by omega⟩
  let t : Fin (r.val+1) := ⟨r.val,by omega⟩
  obtain ⟨p,hp⟩ := SimpleGraph.pathGraph_preconnected (r.val+1) |>.exists_isPath z t
  have hh := hL (p.map F) ha (by simpa [F,t] using hb)
  rw [SimpleGraph.Walk.length_map] at hh
  have hn := hp.length_lt
  simp only [Fintype.card_fin] at hn
  omega

/-- Both exact outer coordinates inherit the actual leaf-to-junction bound. -/
theorem marked_path_exterior_bounds {L m : ℕ} (hL : LeafJunctionSeparated G L)
    (f : Fin m ↪ V) (r : Fin m) (hf : IsMarkedPath (G:=G) f r)
    (hr : 0<r.val) (hr' : r.val+1<m) (hb : 3≤G.degree (f r)) :
    L≤r.val ∧ L≤m-1-r.val := by
  refine ⟨marked_path_initial_bound hL f r hf hr hb,?_⟩
  have hh := marked_path_initial_bound hL
    ((PathZero.reversal m).toEquiv.toEmbedding.trans f) (Fin.revPerm r)
    (hf.reverse f r) (by simp only [Fin.revPerm_apply,Fin.val_rev]; omega)
    (by
      have he : ((PathZero.reversal m).toEquiv.toEmbedding.trans f) (Fin.revPerm r)=f r := by
        simp [PathZero.reversal]
      simpa only [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,he] using hb)
  simp only [Fin.revPerm_apply,Fin.val_rev] at hh
  omega

end ExactPath.TreeBranchPattern
