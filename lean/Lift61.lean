import Orbit61
namespace Uni61
open Finset
variable {V : Type} [DecidableEq V] {G : V → V → Prop} [DecidableRel G]
variable {n m : ℕ} {p : ℕ → V} {R C : Finset V}

theorem wrap (i n : ℕ) (hi : i < 2*n) :
    i % n = i ∨ i % n = i-n ∧ n ≤ i := by
  by_cases h : i < n
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (show i ≥ n by omega),Nat.mod_eq_of_lt (by omega : i-n < n)]
    exact ⟨rfl,by omega⟩

omit [DecidableRel G] in
theorem oddLift (hr : Ring G n p) (odd : n%2 = 1)
    (jump : ∀ i, p i ∈ C ↔ p (i+2) ∈ C) (sub : ∀ a ∈ C, OnRing n p a) :
    ∃ d : ℕ, C.card = d*n ∧ d ≤ 1 ∧ (d = 0 ↔ C = ∅) ∧
      ∀ k, Exact p C k (d*((n*k+1)/2)) := by
  have hn := hr.1
  have per : p (0+2*n) = p 0 := by
    rw [show 0+2*n = (0+n)+n by omega,plusPeriod hr,plusPeriod hr]
  have inj : ∀ i < n, ∀ j < n, strand p 0 i = strand p 0 j → i = j := by
    intro i hi j hj h
    have e := (hr.2.1 _ _).mp h
    rcases wrap (0+2*i) n (by omega) with hh|⟨hh,hh'⟩ <;>
      rcases wrap (0+2*j) n (by omega) with hf|⟨hf,hf'⟩ <;> omega
  have cov : C ∩ strip p n 0 = C := by
    apply inter_eq_left.mpr
    intro a ha
    obtain ⟨i,hi,rfl⟩ := sub _ ha
    apply mem_image.mpr
    by_cases h : i%2 = 0
    · refine ⟨i/2,mem_range.mpr (by omega),?_⟩
      unfold strand
      rw [show 0 + 2*(i/2) = i by omega]
    · refine ⟨(i+n)/2,mem_range.mpr (by omega),?_⟩
      unfold strand
      rw [show 0 + 2*((i+n)/2) = i+n by omega,plusPeriod hr]
  obtain ⟨d,ds,hd,hz,_,he⟩ := splitExact hr jump 0 (by omega : 2 ≤ n) per inj
  rw [cov] at ds hz he
  exact ⟨d,ds,hd,hz,he⟩

omit [DecidableRel G] in
theorem evenLift (hr : Ring G n p) (even : n = 2*m)
    (jump : ∀ i, p i ∈ C ↔ p (i+2) ∈ C) (sub : ∀ a ∈ C, OnRing n p a) :
    ∃ d : ℕ, C.card = d*m ∧ d ≤ 2 ∧ (d = 0 ↔ C = ∅) ∧
      ∀ k, Exact p C k (d*((m*k+1)/2)) := by
  have hn := hr.1
  have inj (r : ℕ) (h : r ≤ 1) : ∀ i < m, ∀ j < m, strand p r i = strand p r j → i = j := by
    intro i hi j hj e
    have eq := (hr.2.1 _ _).mp e
    rw [Nat.mod_eq_of_lt (show r+2*i < n by omega), Nat.mod_eq_of_lt (show r+2*j < n by omega)] at eq
    omega
  have per (r : ℕ) : p (r+2*m) = p r := by rw [← even, plusPeriod hr]
  let S := C ∩ strip p m 0
  let T := C ∩ strip p m 1
  have dis : Disjoint S T := by
    apply disjoint_left.mpr
    intro c hc hc'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp hc).2
    obtain ⟨j,hj,e⟩ := mem_image.mp (mem_inter.mp hc').2
    have eq := (hr.2.1 _ _).mp e
    have il := mem_range.mp hi
    have jl := mem_range.mp hj
    rw [Nat.mod_eq_of_lt (show 1+2*j < n by omega), Nat.mod_eq_of_lt (show 0+2*i < n by omega)] at eq
    omega
  have cov : S ∪ T = C := by
    apply Subset.antisymm
    · intro c h
      rcases mem_union.mp h with h|h <;> exact (mem_inter.mp h).1
    intro c hc
    obtain ⟨i,hi,rfl⟩ := sub _ hc
    by_cases he : i%2 = 0
    · apply mem_union_left
      refine mem_inter.mpr ⟨hc,mem_image.mpr ⟨i/2,mem_range.mpr (by omega),?_⟩⟩
      unfold strand
      rw [show 0+2*(i/2) = i by omega]
    · apply mem_union_right
      refine mem_inter.mpr ⟨hc,mem_image.mpr ⟨i/2,mem_range.mpr (by omega),?_⟩⟩
      unfold strand
      rw [show 1+2*(i/2) = i by omega]
  obtain ⟨u,us,hu,zu,cu,eu⟩ := splitExact hr jump 0 (by omega : 2 ≤ m) (per 0) (inj 0 (by decide))
  obtain ⟨v,vs,hv,zv,cv,ev⟩ := splitExact hr jump 1 (by omega : 2 ≤ m) (per 1) (inj 1 le_rfl)
  refine ⟨u+v,?_,by omega,?_,?_⟩
  · have size := card_union_of_disjoint dis
    rw [cov] at size
    rw [size,us,vs,Nat.add_mul]
  · change u = 0 ↔ S = ∅ at zu
    change v = 0 ↔ T = ∅ at zv
    rw [Nat.add_eq_zero_iff,zu,zv,← cov,union_eq_empty]
  intro k
  have h := combine dis cu cv (eu k) (ev k)
  rw [cov] at h
  rw [Nat.add_mul]
  exact h

end Uni61
