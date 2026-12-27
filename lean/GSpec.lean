import Core61
namespace Uni61
open Finset
variable {V : Type} [DecidableEq V]
def Ring (G : V → V → Prop) (n : ℕ) (p : ℕ → V) : Prop :=
  3 ≤ n ∧ (∀ i j, p i = p j ↔ i % n = j % n) ∧ ∀ i, G (p i) (p (i+1))
def OnRing (n : ℕ) (p : ℕ → V) (v : V) : Prop := ∃ i : ℕ, i < n ∧ p i = v
def EdgeRing (p : ℕ → V) (v w : V) : Prop :=
  ∃ i, (p i = v ∧ p (i+1) = w) ∨ (p i = w ∧ p (i+1) = v)
def Only (G : V → V → Prop) (p : ℕ → V) : Prop :=
  ∀ m q, Ring G m q → ∀ v w, EdgeRing q v w → EdgeRing p v w
def Circ (m : ℕ) (a : ℕ → V) (k : ℕ) (x : V → ℕ) : Prop :=
  ∀ i < m, x (a i) ≤ k ∧ k ≤ x (a i) + x (a ((i+1)%m))
end Uni61
