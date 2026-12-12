import Init.Data.List.Sort.Impl
import Init.Data.Nat.Bitwise.Lemmas

/-! Pure, kernel-reducible data checks. The graph-level soundness proof is in
`FiniteReportGraphCertificates`, independently of this small checking module. -/
namespace ExactPath.FiniteReport

def distance (a b : Nat) := a-b+(b-a)


/-- Explicit structural fuel avoids opaque well-founded recursion in kernel checks. -/
def mergeFuel {α : Type} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0,xs,ys => xs++ys
  | _+1,[],ys => ys
  | _+1,xs,[] => xs
  | k+1,x::xs,y::ys => if le x y then x::mergeFuel le k xs (y::ys)
      else y::mergeFuel le k (x::xs) ys

def sortFuel {α : Type} (le : α → α → Bool) : Nat → List α → List α
  | 0,xs => xs
  | k+1,xs => if xs.length<2 then xs else
      let a := sortFuel le k (xs.take (xs.length/2))
      let b := sortFuel le k (xs.drop (xs.length/2))
      mergeFuel le (a.length+b.length) a b

def sort {α : Type} (le : α → α → Bool) (xs : List α) := sortFuel le 32 xs

structure GraphFixture where
  edges : List (Nat × Nat)
  deriving DecidableEq

namespace GraphFixture

def validRows : Nat → Nat → List (Nat × Nat) → Bool
  | _, _, [] => true
  | n, d, (a,b)::es => decide (a≤n ∧ b≤n ∧ distance a b=d) && validRows n (d+1) es

def valid (F : GraphFixture) : Bool := validRows F.edges.length 1 F.edges

def coverRun : Nat → Nat → List Nat → Bool
  | n, next, [] => decide (next=n)
  | n, next, x::xs => if x=next then coverRun n (next+1) xs
      else if x+1=next then coverRun n next xs else false

def endpoints (F : GraphFixture) : List Nat := F.edges.flatMap fun e => [e.1,e.2]

def vertexMask : List Nat → Nat
  | [] => 0
  | x::xs => (2^x) ||| vertexMask xs

def covered (F : GraphFixture) : Bool :=
  decide (vertexMask F.endpoints=2^(F.edges.length+1)-1)

def crossed (F : GraphFixture) (cut : Nat) : Bool :=
  decide (cut≤F.edges.length+1) && F.edges.all fun e => decide
    ((e.1<cut ∧ cut≤e.2) ∨ (e.2<cut ∧ cut≤e.1))

end GraphFixture
end ExactPath.FiniteReport
