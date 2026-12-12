import ExactPath.NestedDepthSearchData
namespace ExactPath.NestedDepth.Reconstructed
/-- Used only to certify that no two listed vectors are equal. No injectivity
assumption for this encoding is needed to pull back duplicate-freeness. -/
def vectorKey (r : List Nat) : Nat := r.foldl (fun a b => 12*a+b) 0

def increasingKeys : List Nat → Bool
  | [] => true
  | [_] => true
  | a::b::xs => decide (a<b) && increasingKeys (b::xs)
end ExactPath.NestedDepth.Reconstructed
