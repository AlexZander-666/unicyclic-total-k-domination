import GSpec

namespace Uni61
open Finset

private def zig (k i : ℕ) := if i % 2 = 0 then (k+1)/2 else k/2

private theorem zig_pair (k i : ℕ) : zig k i + zig k (i+1) = k := by
  unfold zig
  split_ifs <;> omega

private theorem zig_bounds (k i : ℕ) : zig k i ≤ k ∧ k ≤ zig k i + zig k 0 := by
  unfold zig
  split_ifs <;> omega

private theorem zig_sum (m k : ℕ) : ∑ i ∈ range m, zig k i = (m*k+1)/2 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp [zig]
  | more m ih _ =>
    rw [sum_range_succ, sum_range_succ, ih, Nat.add_mul, Nat.two_mul]
    have hp := zig_pair k m
    omega

theorem cost_split (m k : ℕ) :
    (m*k+1)/2 + m%2*(k/2) = k*((m+1)/2) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp; omega
  | more m ih _ =>
    rw [show (m+2)%2 = m%2 by omega,
        show (m+2+1)/2 = (m+1)/2+1 by omega,
        Nat.mul_succ, Nat.add_mul, Nat.two_mul]
    omega

/-- Sum along the path first, leaving one copy of each endpoint for the closing row. -/
private theorem path_bound (n k : ℕ) (f : ℕ → ℕ)
    (h : ∀ i < n, k ≤ f i + f (i+1)) :
    n*k + f 0 + f n ≤ 2 * ∑ i ∈ range (n+1), f i := by
  induction n with
  | zero => simp [Nat.two_mul]
  | succ n ih =>
    have hp := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have ht := h n (Nat.lt_succ_self n)
    rw [sum_range_succ, Nat.succ_mul]
    omega

private theorem circ_bound (m k : ℕ) (f : ℕ → ℕ) (hm : 2 ≤ m)
    (h : ∀ i < m, k ≤ f i + f ((i+1)%m)) :
    (m*k+1)/2 ≤ ∑ i ∈ range m, f i := by
  cases m with
  | zero => omega
  | succ n =>
    have hp := path_bound n k f (fun i hi => by
      have hh := h i (Nat.lt_succ_of_lt hi)
      rwa [Nat.mod_eq_of_lt (Nat.succ_lt_succ hi)] at hh)
    have ht := h n (Nat.lt_succ_self n)
    rw [Nat.mod_self] at ht
    rw [Nat.succ_mul]
    omega

variable {V : Type} [DecidableEq V]

private theorem zig_extend (m : ℕ) (a : ℕ → V)
    (hi : ∀ i < m, ∀ j < m, a i = a j → i = j) (k : ℕ) :
    ∃ x : V → ℕ, ∀ i < m, x (a i) = zig k i := by
  classical
  refine ⟨fun c => if h : ∃ j < m, a j = c then zig k h.choose else 0, ?_⟩
  intro i h
  have e : ∃ j < m, a j = a i := ⟨i, h, rfl⟩
  simpa only [dif_pos e] using congrArg (zig k) (hi _ e.choose_spec.1 i h e.choose_spec.2)

omit [DecidableEq V] in
private theorem zig_works (m : ℕ) (a : ℕ → V) (hm : 2 ≤ m)
    (k : ℕ) (x : V → ℕ) (hx : ∀ i < m, x (a i) = zig k i) : Circ m a k x := by
  intro i h
  rw [hx i h, hx _ (Nat.mod_lt _ (by omega))]
  refine ⟨(zig_bounds k i).1, ?_⟩
  by_cases hl : i+1 < m
  · rw [Nat.mod_eq_of_lt hl, zig_pair]
  · rw [show i+1 = m by omega, Nat.mod_self]
    exact (zig_bounds k i).2

/-- Minimum on a single component, with a label on the original column type. -/
theorem cycleOpt (m : ℕ) (a : ℕ → V) (hm : 2 ≤ m)
    (hi : ∀ i < m, ∀ j < m, a i = a j → i = j) (k : ℕ) :
    (∃ x, Circ m a k x ∧ ∑ c ∈ (range m).image a, x c = (m*k+1)/2) ∧
    ∀ x, Circ m a k x → (m*k+1)/2 ≤ ∑ c ∈ (range m).image a, x c := by
  have inj : Set.InjOn a ↑(range m) :=
    fun i h j h' => hi i (mem_range.mp h) j (mem_range.mp h')
  constructor
  · obtain ⟨x, hx⟩ := zig_extend m a hi k
    refine ⟨x, zig_works m a hm k x hx, ?_⟩
    rw [sum_image inj, ← zig_sum]
    exact sum_congr rfl (fun i h => hx i (mem_range.mp h))
  · intro x hx
    rw [sum_image inj]
    exact circ_bound m k (fun i => x (a i)) hm (fun i h => (hx i h).2)

end Uni61
