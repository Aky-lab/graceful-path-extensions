import ExactPath.TipGapNineMoveFastCheck

namespace ExactPath.TipGap.Finite
open RegularGap

theorem distinctNat_perm {l r : List ℕ} (h : l.Perm r) :
    distinctNat l=distinctNat r := by
  simp only [distinctNat_correct,h.nodup_iff]

/-- Vertices 2, 3 and 4 are twin leaves. Permuting their ranks only permutes
three old edge lengths, even after an arbitrary opening map. -/
theorem nineFinalB_leaf_perm (a b c d e f g h i c' d' e' : Fin 9)
    (hp : [c,d,e].Perm [c',d',e']) (φ : ℕ → ℕ) (x y : ℕ) :
    nineFinalB [a,b,c,d,e,f,g,h,i] φ x y =
      nineFinalB [a,b,c',d',e',f,g,h,i] φ x y := by
  apply distinctNat_perm
  exact ((hp.map (fun q : Fin 9 => Nat.dist (φ a) (φ q))).append_right
    [Nat.dist (φ b) (φ f),Nat.dist (φ b) (φ g),Nat.dist (φ f) (φ h),
     Nat.dist (φ g) (φ i),Nat.dist (φ i) x,Nat.dist x y]).cons (Nat.dist (φ a) (φ b))

theorem nineFirstB_leaf_perm (a b c d e f g h i c' d' e' : Fin 9)
    (hp : [c,d,e].Perm [c',d',e']) (q : ℕ) :
    nineFirstB [a,b,c,d,e,f,g,h,i] q =
      nineFirstB [a,b,c',d',e',f,g,h,i] q := by
  apply distinctNat_perm
  exact ((hp.map (fun v : Fin 9 => Nat.dist (openRank q a) (openRank q v))).append_right
    [Nat.dist (openRank q b) (openRank q f),Nat.dist (openRank q b) (openRank q g),
     Nat.dist (openRank q f) (openRank q h),Nat.dist (openRank q g) (openRank q i),
     Nat.dist (openRank q i) q]).cons (Nat.dist (openRank q a) (openRank q b))

theorem nineJointPossible_leaf_perm (a b c d e f g h i c' d' e' : Fin 9)
    (hp : [c,d,e].Perm [c',d',e']) :
    nineJointPossible [a,b,c,d,e,f,g,h,i] =
      nineJointPossible [a,b,c',d',e',f,g,h,i] := by
  simp only [nineJointPossible,nineFinalB_leaf_perm a b c d e f g h i c' d' e' hp]

theorem nineAdjacentPossible_leaf_perm (a b c d e f g h i c' d' e' : Fin 9)
    (hp : [c,d,e].Perm [c',d',e']) :
    nineAdjacentPossible [a,b,c,d,e,f,g,h,i] =
      nineAdjacentPossible [a,b,c',d',e',f,g,h,i] := by
  simp only [nineAdjacentPossible,nineFinalB_leaf_perm a b c d e f g h i c' d' e' hp]

theorem nineSequentialPossible_leaf_perm (a b c d e f g h i c' d' e' : Fin 9)
    (hp : [c,d,e].Perm [c',d',e']) :
    nineSequentialPossible [a,b,c,d,e,f,g,h,i] =
      nineSequentialPossible [a,b,c',d',e',f,g,h,i] := by
  simp only [nineSequentialPossible,nineFirstB_leaf_perm a b c d e f g h i c' d' e' hp,
    nineFinalB_leaf_perm a b c d e f g h i c' d' e' hp]

end ExactPath.TipGap.Finite
