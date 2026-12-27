import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

namespace Uni61
open Finset
variable {V : Type} [DecidableEq V]
def nb (G : V → V → Prop) [DecidableRel G] (C : Finset V) (r : V) := C.filter (G r)
def Good (G : V → V → Prop) [DecidableRel G] (R C : Finset V) (k : ℕ) (x : V → ℕ) : Prop :=
  (∀ c ∈ C, x c ≤ k) ∧ ∀ r ∈ R, k ≤ ∑ c ∈ nb G C r, x c
def Opt (G : V → V → Prop) [DecidableRel G] (R C : Finset V) (k w : ℕ) : Prop :=
  (∃ x, Good G R C k x ∧ ∑ c ∈ C, x c = w) ∧
  ∀ x, Good G R C k x → w ≤ ∑ c ∈ C, x c
def Dense (G : V → V → Prop) [DecidableRel G] (R C : Finset V) : Prop :=
  (∀ r ∈ R, 2 ≤ (nb G C r).card) ∧ (∀ c ∈ C, 2 ≤ (nb G R c).card)
end Uni61
