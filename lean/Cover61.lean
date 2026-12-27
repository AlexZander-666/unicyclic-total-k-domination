import Final61
open Uni61 Finset
namespace Geometry
variable {V : Type} [LinearOrder V] [Fintype V]
variable {G : V → V → Prop} [DecidableRel G] {n : ℕ} {p : ℕ → V}

-- Recover the entire terminal incidence structure for the actual ordered run.
theorem cover (hs : ∀ a b, G a b → G b a) (hl : ∀ a, ¬G a a)
    (hc : Connected G) (hr : UniqueRing G n p) :
    let z := Elim.plan G hs univ univ (liveGraph hc hr.1)
    let R := z.rows
    let C := z.cols
    (∀ a ∈ R ∪ C, OnRing n p a) ∧
    (∀ i, p i ∈ C ↔ p (i+1) ∈ R) ∧
    (∀ i, p i ∈ C ↔ p (i+2) ∈ C) ∧
    (∀ i, p (i+1) ∈ R → nb G C (p (i+1)) = {p i,p (i+2)}) ∧
    (∀ i, p (i+1) ∈ C → nb G R (p (i+1)) = {p i,p (i+2)}) ∧
    (R = ∅ ↔ C = ∅) := by
  intro z R C
  have hd : Dense G R C := z.valid.dense
  have hu : Only G p := fun m q h a b => (hr.2 m q h a b).mp
  have sub := core_subset G hs hl n p hr.1 hu (R ∪ C) (by
    intro a ha
    rcases mem_union.mp ha with h|h
    · exact (hd.1 _ h).trans (card_le_card (filter_subset_filter _ subset_union_right))
    · exact (hd.2 _ h).trans (card_le_card (filter_subset_filter _ subset_union_left)))
  have he := core_edge G hs hl n p hr.1 hu
  have ra := twoNbr hr.1 (R := R) (C := C)
    (fun a ha b hb => he a b (sub _ (mem_union_left _ ha)) (sub _ (mem_union_right _ hb))) hd.1
  have ca := twoNbr hr.1 (R := C) (C := R)
    (fun a ha b hb => he a b (sub _ (mem_union_right _ ha)) (sub _ (mem_union_left _ hb))) hd.2
  refine ⟨sub, ?_, (proj hr.1 hd sub he).1, ra, ca, ?_⟩
  · intro i
    constructor
    · intro hi
      have hn := hr.1.1
      have hprev : p (i+(n-1)+1) = p i := by
        rw [show i+(n-1)+1=i+n by omega,plusPeriod hr.1]
      have q := ca _ (hprev.symm ▸ hi : p (i+(n-1)+1) ∈ C)
      rw [hprev,show i+(n-1)+2=i+1+n by omega,plusPeriod hr.1] at q
      have hm : p (i+1) ∈ nb G R (p i) := by rw [q]; simp
      exact (mem_filter.mp hm).1
    · intro hi
      have hm : p i ∈ nb G C (p (i+1)) := by rw [ra _ hi]; simp
      exact (mem_filter.mp hm).1
  · constructor
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      have hh := hd.2 c hc
      simp [h,nb] at hh
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      have hh := hd.1 r hr
      simp [h,nb] at hh
end Geometry
