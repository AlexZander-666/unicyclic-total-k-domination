import Cycle61

namespace Uni61
open Finset

/-- All surviving components have the same number of columns. -/
def value (t d m k : ℕ) := t*k + d*((m*k+1)/2)
def qcount (d m : ℕ) := d*(m%2)

theorem value_split (t d m k : ℕ) :
    value t d m k + qcount d m * (k/2) = k * value t d m 1 := by
  unfold value qcount
  rw [Nat.add_assoc, Nat.mul_assoc d (m%2), ← Nat.mul_add, cost_split,
      Nat.mul_one t, Nat.mul_one m, Nat.mul_add k t, Nat.mul_comm t k,
      Nat.mul_left_comm d k]

theorem value_two (t d m : ℕ) :
    value t d m 2 + qcount d m = 2 * value t d m 1 := by
  simpa using value_split t d m 2

theorem qcount_le (d m : ℕ) (hd : d ≤ 2) : qcount d m ≤ 2 :=
  Nat.le_trans (Nat.mul_le_mul_left d (show m%2 ≤ 1 by omega)) (by simpa using hd)

theorem qcount_zero (d m : ℕ) : qcount d m = 0 ↔ d = 0 ∨ m%2 = 0 :=
  Nat.mul_eq_zero

theorem value_two_iff (t d m : ℕ) :
    value t d m 2 = 2 * value t d m 1 ↔ qcount d m = 0 := by
  have h := value_two t d m
  omega

theorem value_all_iff (t d m : ℕ) :
    (∀ k, 0 < k → value t d m k = k * value t d m 1) ↔ qcount d m = 0 := by
  constructor
  · exact fun h => (value_two_iff t d m).mp (h 2 (by decide))
  · intro h k _
    simpa only [h, Nat.zero_mul, Nat.add_zero] using value_split t d m k

theorem value_strict (t d m k : ℕ) (hq : 0 < qcount d m) (hk : 2 ≤ k) :
    value t d m k < k * value t d m 1 := by
  rw [← value_split]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hq (by omega))

variable {V : Type} [Fintype V]

private theorem min_weight_unique {G : V → V → Prop} [DecidableRel G] {k u v : ℕ}
    (hu : Opt G univ univ k u) (hv : Opt G univ univ k v) : u = v := by
  obtain ⟨x, hx, ex⟩ := hu.1
  obtain ⟨y, hy, ey⟩ := hv.1
  exact Nat.le_antisymm ((hu.2 y hy).trans_eq ey) ((hv.2 x hx).trans_eq ex)

/-- The first two minima determine the count regardless of the elimination choices. -/
theorem qcount_invariant (G : V → V → Prop) [DecidableRel G] (t d m t' d' m' : ℕ)
    (ho : ∀ k, 0 < k → Opt G univ univ k (value t d m k))
    (ho' : ∀ k, 0 < k → Opt G univ univ k (value t' d' m' k)) :
    qcount d m = qcount d' m' := by
  have h := value_two t d m
  rw [min_weight_unique (ho 1 (by decide)) (ho' 1 (by decide)),
      min_weight_unique (ho 2 (by decide)) (ho' 2 (by decide))] at h
  exact Nat.add_left_cancel (h.trans (value_two t' d' m').symm)

/-- Both labels live on the original graph. The last comparison uses their actual weights. -/
def Witnesses (G : V → V → Prop) [DecidableRel G] (t d m : ℕ) : Prop :=
  ∃ f g : V → ℕ,
    (∀ v, f v ≤ 1 ∧ g v ≤ 2) ∧
    (∀ r, 1 ≤ ∑ c ∈ nb G univ r, f c) ∧
    (∀ r, 2 ≤ ∑ c ∈ nb G univ r, g c) ∧
    (∑ c, f c) = value t d m 1 ∧ (∑ c, g c) = value t d m 2 ∧
    (∀ x, Good G univ univ 1 x → (∑ c, f c) ≤ ∑ c, x c) ∧
    (∀ x, Good G univ univ 2 x → (∑ c, g c) ≤ ∑ c, x c) ∧
    (∑ c, g c) + qcount d m = 2 * ∑ c, f c ∧
    (0 < qcount d m → (∑ c, g c) < 2 * ∑ c, f c)

theorem witnesses (G : V → V → Prop) [DecidableRel G] (t d m : ℕ)
    (ho : ∀ k, 0 < k → Opt G univ univ k (value t d m k)) :
    Witnesses G t d m := by
  have h₁ := ho 1 (by decide)
  have h₂ := ho 2 (by decide)
  obtain ⟨f, hf, ef⟩ := h₁.1
  obtain ⟨g, hg, eg⟩ := h₂.1
  refine ⟨f, g, fun v => ⟨hf.1 v (mem_univ v), hg.1 v (mem_univ v)⟩,
    fun r => hf.2 r (mem_univ r), fun r => hg.2 r (mem_univ r), ef, eg, ?_⟩
  rw [ef, eg]
  exact ⟨h₁.2, h₂.2, value_two t d m,
    fun hq => value_strict t d m 2 hq (by decide)⟩

/-- Consequences of a common structural certificate for every positive demand. -/
def Verdict {V : Type} [DecidableEq V] [Fintype V] (G : V → V → Prop)
    [DecidableRel G] (t d m : ℕ) : Prop :=
  (∀ k, 0 < k → Opt G univ univ k (value t d m k)) ∧
  qcount d m ≤ 2 ∧
  (∀ k, value t d m k + qcount d m * (k/2) = k * value t d m 1) ∧
  (qcount d m = 0 ↔ d = 0 ∨ m%2 = 0) ∧
  ((∀ k, 0 < k → value t d m k = k * value t d m 1) ↔ qcount d m = 0) ∧
  (qcount d m = 0 ↔ value t d m 2 = 2 * value t d m 1) ∧
  (0 < qcount d m → ∀ k, 2 ≤ k → value t d m k < k * value t d m 1) ∧
  Witnesses G t d m ∧
  ∀ t' d' m', (∀ k, 0 < k → Opt G univ univ k (value t' d' m' k)) →
    qcount d m = qcount d' m'

theorem verdict [DecidableEq V] (G : V → V → Prop) [DecidableRel G] (t d m : ℕ)
    (hd : d ≤ 2) (ho : ∀ k, 0 < k → Opt G univ univ k (value t d m k)) :
    Verdict G t d m :=
  ⟨ho, qcount_le d m hd, value_split t d m, qcount_zero d m, value_all_iff t d m,
    (value_two_iff t d m).symm, fun hq k => value_strict t d m k hq, witnesses G t d m ho,
    fun t' d' m' => qcount_invariant G t d m t' d' m' ho⟩

end Uni61
