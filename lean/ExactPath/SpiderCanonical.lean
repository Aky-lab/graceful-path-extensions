import ExactPath.PathZeroEven
import ExactPath.StarConnectorTransportReindex

/-! # Canonical endpoint-rooted spider packets

The distinguished arm includes its hub; every other arm excludes it and
is attached at its first endpoint. Thus positive packet orders `n` describe
leg lengths `n 0-1` and `n i.succ`, with no orientation choices left.
-/
namespace ExactPath.SpiderCanonical
universe u

abbrev Vertex {h : ℕ} (n : Fin (h+1) → ℕ) (i : Fin (h+1)) := Fin (n i)
def pieces {h : ℕ} (n : Fin (h+1) → ℕ) (i : Fin (h+1)) :
    SimpleGraph (Vertex n i) := SimpleGraph.pathGraph (n i)
def roots {h : ℕ} (n : Fin (h+1) → ℕ) (hp : ∀ i,0<n i) : Fin h → Vertex n 0 :=
  fun _ => pathFirst (hp 0)
def ports {h : ℕ} (n : Fin (h+1) → ℕ) (hp : ∀ i,0<n i) (i : Fin h) : Vertex n i.succ :=
  pathFirst (hp i.succ)
def graph {h : ℕ} (n : Fin (h+1) → ℕ) (hp : ∀ i,0<n i) :=
  packetGraph (Vertex n) (pieces n) (roots n hp) (ports n hp)
def hub {h : ℕ} (n : Fin (h+1) → ℕ) (hp : ∀ i,0<n i) : Σ i,Vertex n i :=
  ⟨0,pathFirst (hp 0)⟩

def pathCastIso {n m : ℕ} (h : n=m) : SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph m :=
  by subst m; exact SimpleGraph.Iso.refl

@[simp] theorem pathCastIso_val {n m : ℕ} (h : n=m) (x : Fin n) :
    (pathCastIso h x).val=x.val := by subst m; rfl

/-- Componentwise casts preserve every first endpoint. -/
def castIso {h : ℕ} (n m : Fin (h+1) → ℕ) (hn : ∀ i,0<n i) (hm : ∀ i,0<m i)
    (he : ∀ i,n i=m i) : graph n hn ≃g graph m hm := by
  let F : ∀ i,pieces n i ≃g pieces m i := fun i => pathCastIso (he i)
  have E := packetCongrIso F (roots n hn) (ports n hn)
  have hr : (fun i => F 0 (roots n hn i))=roots m hm := by
    funext i; apply Fin.ext
    exact pathCastIso_val (he 0) (pathFirst (hn 0))
  have hs : (fun i => F i.succ (ports n hn i))=ports m hm := by
    funext i; apply Fin.ext
    exact pathCastIso_val (he i.succ) (pathFirst (hn i.succ))
  rw [hr,hs] at E
  exact E

@[simp] theorem castIso_hub {h : ℕ} (n m : Fin (h+1) → ℕ)
    (hn : ∀ i,0<n i) (hm : ∀ i,0<m i) (he : ∀ i,n i=m i) :
    castIso n m hn hm he (hub n hn)=hub m hm := by
  have hnm : n=m := funext he
  subst m
  rfl

/-- Canonical six-arm parity family, with leg lengths `2*u0-1,2*u1,...,2*u5`. -/
abbrev sixGraph (u : Fin 6 → ℕ) (hp : ∀ i,0<u i) :
    SimpleGraph (Σ i : Fin 6, Fin (2*u i)) :=
  graph (fun i => 2*u i) (fun i => by change 0<2*u i; have := hp i; omega)
abbrev sixHub (u : Fin 6 → ℕ) (hp : ∀ i,0<u i) : (Σ i : Fin 6, Fin (2*u i)) :=
  hub (fun i => 2*u i) (fun i => by change 0<2*u i; have := hp i; omega)

end ExactPath.SpiderCanonical
