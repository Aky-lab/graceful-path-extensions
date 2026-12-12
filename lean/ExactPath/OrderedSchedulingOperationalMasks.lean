import ExactPath.OrderedSchedulingOperationalMachine

/-! The eight root-incidence masks are materialized, not supplied by an
uncharged finite-universe enumeration. Every cell is written before use. -/
namespace ExactPath.OrderedPattern.Scheduling.Operational

/-- Materialize one constant three-bit mask: one allocation and three writes. -/
def makeMask (a b c : Bool) : Run (Vector Bool 3) := do
  let v ← allocate 3 false
  let v ← write v 0 a
  let v ← write v 1 b
  write v 2 c

@[simp] theorem makeMask_value (a b c : Bool) : (makeMask a b c).value = #v[a,b,c] := by
  cases a <;> cases b <;> cases c <;> rfl

@[simp] theorem makeMask_cost (a b c : Bool) : (makeMask a b c).cost = 4 := by
  simp [makeMask,allocate,write]

/-- Explicit unrolled materialization of all eight masks. The empty list and
literal booleans are constants; every vector and list cell is charged. -/
def masks : Run (List (Vector Bool 3)) := do
  let a ← makeMask false false false
  let b ← makeMask false false true
  let c ← makeMask false true false
  let d ← makeMask false true true
  let e ← makeMask true false false
  let f ← makeMask true false true
  let g ← makeMask true true false
  let h ← makeMask true true true
  let out ← emit .cons (h::[])
  let out ← emit .cons (g::out)
  let out ← emit .cons (f::out)
  let out ← emit .cons (e::out)
  let out ← emit .cons (d::out)
  let out ← emit .cons (c::out)
  let out ← emit .cons (b::out)
  emit .cons (a::out)

@[simp] theorem masks_value : masks.value =
    [#v[false,false,false],#v[false,false,true],#v[false,true,false],#v[false,true,true],
     #v[true,false,false],#v[true,false,true],#v[true,true,false],#v[true,true,true]] := by
  simp [masks]

@[simp] theorem masks_length : masks.value.length = 8 := by rw [masks_value];rfl
@[simp] theorem masks_cost : masks.cost = 40 := by simp [masks]

 theorem masks_complete (v : Vector Bool 3) : v ∈ masks.value := by
  have hv : v = #v[v[0],v[1],v[2]] := by
    apply Vector.ext
    intro i hi
    interval_cases i <;> rfl
  rw [hv,masks_value]
  generalize v[0]=a
  generalize v[1]=b
  generalize v[2]=c
  cases a <;> cases b <;> cases c <;> simp

 theorem masks_nodup : masks.value.Nodup := by rw [masks_value];decide

end ExactPath.OrderedPattern.Scheduling.Operational
