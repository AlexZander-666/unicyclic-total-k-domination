import GSpec
namespace Uni61
open Finset
variable {V : Type} [DecidableEq V] {G : V → V → Prop} [DecidableRel G]
variable {n : ℕ} {p : ℕ → V} {R C : Finset V}

def Chain (p : ℕ → V) (C : Finset V) (k : ℕ) (x : V → ℕ) : Prop :=
  ∀ i, p i ∈ C → x (p i) ≤ k ∧ k ≤ x (p i) + x (p (i+2))

omit [DecidableEq V] [DecidableRel G] in
theorem shiftEq (hr : Ring G n p) {i j : ℕ} (h : p i = p j) (d : ℕ) :
    p (i+d) = p (j+d) := by
  apply (hr.2.1 _ _).mpr
  rw [Nat.add_mod i d, Nat.add_mod j d, (hr.2.1 i j).mp h]

omit [DecidableEq V] [DecidableRel G] in
theorem plusPeriod (hr : Ring G n p) (i : ℕ) : p (i+n) = p i :=
  (hr.2.1 _ _).mpr (Nat.add_mod_right _ _)

omit [DecidableEq V] [DecidableRel G] in
theorem noSkip (hr : Ring G n p) (i : ℕ) : p i ≠ p (i+2) := by
  intro h
  have hn := hr.1
  have e := shiftEq hr h (n - i % n)
  have hm := Nat.mod_lt i (show 0 < n by omega)
  rw [show i+2+(n-i%n) = i+(n-i%n)+2 by omega] at e
  have z : (i+(n-i%n))%n = 0 := by
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le hm.le, Nat.mod_self]
  have h' := (hr.2.1 _ _).mp e
  rw [Nat.add_mod (i+(n-i%n)) 2, z, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (show 2 < n by omega)] at h'
  contradiction

theorem twoNbr (hr : Ring G n p)
    (hedge : ∀ a ∈ R, ∀ b ∈ C, G a b → EdgeRing p a b)
    (hdeg : ∀ a ∈ R, 2 ≤ (nb G C a).card) (i : ℕ) (hi : p (i+1) ∈ R) :
    nb G C (p (i+1)) = {p i, p (i+2)} := by
  apply eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨bc,hg⟩ := mem_filter.mp hb
    obtain ⟨j, (⟨h1,h2⟩|⟨h1,h2⟩)⟩ := hedge _ hi _ bc hg
    · rw [← h2, shiftEq hr h1 1]
      exact mem_insert_of_mem (mem_singleton_self _)
    · have h := shiftEq hr h2 (n-1)
      have hn := hr.1
      rw [show j+1+(n-1) = j+n by omega, show i+1+(n-1) = i+n by omega,
          plusPeriod hr, plusPeriod hr] at h
      rw [← h1, h]
      exact mem_insert_self _ _
  · rw [card_pair (noSkip hr i)]
    exact hdeg _ hi

theorem proj (hr : Ring G n p)
    (hd : Dense G R C) (sub : ∀ a ∈ R ∪ C, OnRing n p a)
    (edge : ∀ a b, OnRing n p a → OnRing n p b → G a b → EdgeRing p a b) :
    (∀ i, p i ∈ C ↔ p (i+2) ∈ C) ∧
    ∀ k x, Good G R C k x ↔ Chain p C k x := by
  have hn := hr.1
  have ra := twoNbr hr (R := R) (C := C)
    (fun a ha b hb => edge a b (sub _ (mem_union_left _ ha)) (sub _ (mem_union_right _ hb))) hd.1
  have ca := twoNbr hr (R := C) (C := R)
    (fun a ha b hb => edge a b (sub _ (mem_union_right _ ha)) (sub _ (mem_union_left _ hb))) hd.2
  have next (i : ℕ) (hi : p i ∈ C) : p (i+1) ∈ R := by
    have eq : p (i+(n-1)+1) = p i := by
      rw [show i+(n-1)+1 = i+n by omega, plusPeriod hr]
    have h := ca (i+(n-1)) (eq.symm ▸ hi)
    rw [show i+(n-1)+2 = i+1+n by omega, plusPeriod hr (i+1)] at h
    exact (mem_filter.mp (h.symm ▸ (show p (i+1) ∈ {p (i+(n-1)), p (i+1)} by simp) :
      p (i+1) ∈ nb G R (p (i+(n-1)+1)))).1
  have left (i : ℕ) (hi : p (i+1) ∈ R) : p i ∈ C := by
    have h : p i ∈ nb G C (p (i+1)) := by rw [ra _ hi]; simp
    exact (mem_filter.mp h).1
  constructor
  · intro i
    constructor
    · intro h
      have e : p (i+2) ∈ nb G C (p (i+1)) := by rw [ra _ (next i h)]; simp
      exact (mem_filter.mp e).1
    · intro h
      have e : p (i+1) ∈ nb G R (p (i+2)) := by rw [ca (i+1) h]; simp
      exact left i (mem_filter.mp e).1
  intro k x
  constructor
  · intro hx i hi
    have hu := hx.2 _ (next i hi)
    rw [ra i (next i hi), sum_pair (noSkip hr i)] at hu
    exact ⟨hx.1 _ hi,hu⟩
  · intro hx
    constructor
    · intro c hc
      obtain ⟨i,_,rfl⟩ := sub c (mem_union_right _ hc)
      exact (hx i hc).1
    · intro a ha
      obtain ⟨i,_,rfl⟩ := sub a (mem_union_left _ ha)
      have he : p (i+(n-1)+1) = p i := by
        rw [show i+(n-1)+1 = i+n by omega, plusPeriod hr]
      have hm : p (i+(n-1)+1) ∈ R := he.symm ▸ ha
      rw [← he, ra _ hm, sum_pair (noSkip hr _)]
      exact (hx _ (left _ hm)).2

end Uni61
