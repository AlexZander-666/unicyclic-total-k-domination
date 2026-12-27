import Bridge61
import Cycle61
import Graph61
namespace Uni61
open Finset
variable {V : Type} [DecidableEq V] {G : V → V → Prop} [DecidableRel G]
variable {n m : ℕ} {p : ℕ → V} {R C : Finset V}

def Exact (p : ℕ → V) (S : Finset V) (k w : ℕ) : Prop :=
  (∃ x, Chain p S k x ∧ ∑ c ∈ S, x c = w) ∧
  ∀ x, Chain p S k x → w ≤ ∑ c ∈ S, x c

def Closed2 (p : ℕ → V) (S : Finset V) := ∀ i, p i ∈ S → p (i+2) ∈ S

theorem combine {S T : Finset V} {k u v : ℕ} (hd : Disjoint S T)
    (hs : Closed2 p S) (ht : Closed2 p T)
    (a : Exact p S k u) (b : Exact p T k v) : Exact p (S ∪ T) k (u+v) := by
  constructor
  · obtain ⟨x,hx,cx⟩ := a.1
    obtain ⟨y,hy,cy⟩ := b.1
    let z := fun c => if c ∈ S then x c else y c
    have ezs (c) (h : c ∈ S) : z c = x c := if_pos h
    have ezt (c) (h : c ∈ T) : z c = y c :=
      if_neg (fun hc => disjoint_left.mp hd hc h)
    refine ⟨z, ?_, ?_⟩
    · intro i hi
      rcases mem_union.mp hi with h|h
      · rw [ezs _ h,ezs _ (hs _ h)]
        exact hx i h
      · rw [ezt _ h,ezt _ (ht _ h)]
        exact hy i h
    · rw [sum_union hd, sum_congr rfl ezs, sum_congr rfl ezt, cx,cy]
  · intro x hx
    rw [sum_union hd]
    exact Nat.add_le_add (a.2 x (fun i h => hx i (mem_union_left _ h)))
      (b.2 x (fun i h => hx i (mem_union_right _ h)))

def strand (p : ℕ → V) (r i : ℕ) := p (r+2*i)
def strip (p : ℕ → V) (m r : ℕ) := (range m).image (strand p r)

omit [DecidableEq V] in
theorem stepEq (r : ℕ) (per : p (r+2*m) = p r)
    (i : ℕ) (hi : i < m) :
    strand p r ((i+1)%m) = p (r+2*i+2) := by
  unfold strand
  by_cases e : i+1 = m
  · rw [e,Nat.mod_self, Nat.mul_zero, Nat.add_zero,
      show r+2*i+2 = r+2*m by omega,per]
  · rw [Nat.mod_eq_of_lt (show i+1 < m by omega), show r+2*(i+1) = r+2*i+2 by omega]

omit [DecidableRel G] in
theorem stripExact (hr : Ring G n p) (r : ℕ) (hm : 2 ≤ m)
    (per : p (r+2*m) = p r)
    (hi : ∀ i < m, ∀ j < m, strand p r i = strand p r j → i = j) :
    Closed2 p (strip p m r) ∧ ∀ k, Exact p (strip p m r) k ((m*k+1)/2) := by
  have aux (i : ℕ) (h : p i ∈ strip p m r) :
      ∃ j < m, strand p r j = p i ∧ strand p r ((j+1)%m) = p (i+2) := by
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    refine ⟨j,mem_range.mp hj,he,?_⟩
    rw [stepEq r per _ (mem_range.mp hj)]
    exact shiftEq hr he 2
  constructor
  · intro i hi'
    obtain ⟨j,_,_,e⟩ := aux _ hi'
    exact mem_image.mpr ⟨_,mem_range.mpr (Nat.mod_lt _ (by omega : 0 < m)),e⟩
  intro k
  have eq (x : V → ℕ) : Chain p (strip p m r) k x ↔ Circ m (strand p r) k x := by
    constructor
    · intro h i il
      rw [stepEq _ per _ il]
      exact h (r+2*i) (mem_image.mpr ⟨i,mem_range.mpr il,rfl⟩)
    · intro h i hh
      obtain ⟨j,jl,e,f⟩ := aux _ hh
      have out := h j jl
      rwa [e,f] at out
  obtain ⟨⟨x,hx,hc⟩,lower⟩ := cycleOpt m (strand p r) hm hi k
  exact ⟨⟨x,(eq x).mpr hx,hc⟩,fun y hy => lower y ((eq y).mp hy)⟩

omit [DecidableEq V] in
theorem active (jump : ∀ i, p i ∈ C ↔ p (i+2) ∈ C) (r i : ℕ) :
    strand p r i ∈ C ↔ p r ∈ C := by
  unfold strand
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show r+2*(i+1) = r+2*i+2 by omega, ← jump]
    exact ih

omit [DecidableRel G] in
theorem splitExact (hr : Ring G n p) (jump : ∀ i, p i ∈ C ↔ p (i+2) ∈ C)
    (r : ℕ) (hm : 2 ≤ m) (per : p (r+2*m) = p r)
    (hi : ∀ i < m, ∀ j < m, strand p r i = strand p r j → i = j) :
    ∃ d : ℕ, (C ∩ strip p m r).card = d*m ∧ d ≤ 1 ∧ (d = 0 ↔ C ∩ strip p m r = ∅) ∧
      Closed2 p (C ∩ strip p m r) ∧
      ∀ k, Exact p (C ∩ strip p m r) k (d*((m*k+1)/2)) := by
  by_cases h : p r ∈ C
  · have sub : strip p m r ⊆ C := by
      intro c hc
      obtain ⟨i,_,rfl⟩ := mem_image.mp hc
      exact (active jump _ _).mpr h
    have ne : (strip p m r).Nonempty :=
      ⟨_,mem_image.mpr ⟨0,mem_range.mpr (by omega : 0 < m),rfl⟩⟩
    rw [inter_eq_right.mpr sub]
    obtain ⟨hc,he⟩ := stripExact hr r hm per hi
    have size : (strip p m r).card = m := by
      unfold strip
      rw [card_image_of_injOn,card_range]
      exact fun i h j l => hi i (mem_range.mp h) j (mem_range.mp l)
    exact ⟨1,by simp [size],le_rfl,by simp [ne.ne_empty],hc,fun k => by rw [one_mul]; exact he k⟩
  · have empty : C ∩ strip p m r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨h1,h2⟩ := mem_inter.mp hc
      obtain ⟨i,_,rfl⟩ := mem_image.mp h2
      exact h ((active jump _ _).mp h1)
    rw [empty]
    exact ⟨0,by simp,by decide,by simp,by simp [Closed2],fun k => by simp [Exact,Chain]⟩

end Uni61
