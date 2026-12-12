import ExactPath.ComponentAbsorptionData

/-! # Every absorbed path segment has its exact original endpoints -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (O : Orientation G)
  (b n : G.edgeSet → ℕ) (hG : G.IsTree) (hd : ∀ e,b e=0 ∨ n e=0)

 theorem left_endpoint (f : (Host G O b).edgeSet)
    (j : Fin (freshCount G O b n hG f+1)) :
    vertexEquiv G O b n hG hd
      (tokenLeft (Host G O b) (hostOrientation G O b hG) (freshCount G O b n hG) ⟨f,j⟩) =
    tokenLeft G O (fun e => b e+n e) (tokenEquiv G O b n hG hd ⟨f,j⟩) := by
  classical
  rw [tokenEquiv_apply]
  have hi := (origin G O b hG f).2.isLt
  have hj := j.isLt
  change j.val<n (origin G O b hG f).1+1 at hj
  by_cases hj0 : j.val=0
  · by_cases hi0 : (origin G O b hG f).2.val=0
    · simp only [tokenLeft,hostOrientation,segmentEquiv_val,hj0,hi0,add_zero,
        dif_pos,vertexEquiv_original]
    · simp only [tokenLeft,hostOrientation,segmentEquiv_val,
        hj0,add_zero,dif_pos,dif_neg hi0,vertexEquiv_fixed]
      rfl
  · have hb : b (origin G O b hG f).1=0 := (hd (origin G O b hG f).1).resolve_right (by omega)
    have hi0 : (origin G O b hG f).2.val=0 := by omega
    simp only [tokenLeft,hostOrientation,segmentEquiv_val,
      hi0,zero_add,dif_neg hj0,vertexEquiv_fresh]
    apply congrArg Sum.inr
    apply congrArg (Sigma.mk ((origin G O b hG f).1))
    apply Fin.ext
    simp [hb]

 theorem right_endpoint (f : (Host G O b).edgeSet)
    (j : Fin (freshCount G O b n hG f+1)) :
    vertexEquiv G O b n hG hd
      (tokenRight (Host G O b) (hostOrientation G O b hG) (freshCount G O b n hG) ⟨f,j⟩) =
    tokenRight G O (fun e => b e+n e) (tokenEquiv G O b n hG hd ⟨f,j⟩) := by
  classical
  rw [tokenEquiv_apply]
  have hi := (origin G O b hG f).2.isLt
  have hj := j.isLt
  change j.val<n (origin G O b hG f).1+1 at hj
  dsimp only [tokenRight]
  by_cases hjn : j.val=n (origin G O b hG f).1
  · have hjn' : j.val=freshCount G O b n hG f := hjn
    rw [dif_pos hjn']
    by_cases hib : (origin G O b hG f).2.val=b (origin G O b hG f).1
    · simp only [hostOrientation,tokenRight,segmentEquiv_val,hjn,hib,dif_pos,
        vertexEquiv_original]
    · have hn : n (origin G O b hG f).1=0 := (hd (origin G O b hG f).1).resolve_left (by omega)
      simp only [hostOrientation,tokenRight,segmentEquiv_val,hjn,hn,add_zero,
        dif_neg hib,vertexEquiv_fixed]
      rfl
  · have hjn' : j.val≠freshCount G O b n hG f := hjn
    rw [dif_neg hjn',vertexEquiv_fresh]
    have hb : b (origin G O b hG f).1=0 := (hd (origin G O b hG f).1).resolve_right (by omega)
    have hi0 : (origin G O b hG f).2.val=0 := by omega
    have hsum : (origin G O b hG f).2.val+j.val ≠ b (origin G O b hG f).1+n (origin G O b hG f).1 := by omega
    simp only [segmentEquiv_val,dif_neg hsum]
    apply congrArg Sum.inr
    apply congrArg (Sigma.mk ((origin G O b hG f).1))
    apply Fin.ext
    simp [hb,hi0]

end ExactPath.ComponentAbsorption
