import ExactPath.TwoPointPathBounds

namespace ExactPath.TwoPointPath

example : (List.range 7).map (evenIndexSeed 1) = [2,0,0,1,3,2,1] := rfl
example : (List.range 12).map (oddIndexSeed 1) = [3,0,0,1,1,3,2,4,4,5,5,2] := rfl

example : IsAlphaPathOrder 4 3 (evenIndexSeed 1) := evenIndexSeed_alpha (k := 1) (by omega)
example : IsAlphaPathOrder 6 6 (oddIndexSeed 1) := oddIndexSeed_alpha 1

#print axioms exists_eventual
#print axioms exists_eventual_labeling
#print axioms exists_labeling_of_large

end ExactPath.TwoPointPath
