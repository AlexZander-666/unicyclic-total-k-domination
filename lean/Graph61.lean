import GSpec

namespace Uni61
open Finset

variable {V : Type} {G : V → V → Prop} {n : ℕ} {p : ℕ → V}

/-- Simple walk on the inclusive interval from zero to m. -/
private structure Segment (G : V → V → Prop) (m : ℕ) (q : ℕ → V) : Prop where
  inj : ∀ i ≤ m, ∀ j ≤ m, q i = q j → i = j
  step : ∀ i < m, G (q i) (q (i+1))

private theorem close_edge (hu : Only G p) {m : ℕ} {q : ℕ → V}
    (h : Segment G m q) {j : ℕ} (hj : j + 2 ≤ m) (he : G (q m) (q j)) :
    EdgeRing p (q m) (q j) := by
  let d := m + 1 - j
  let f := fun i : ℕ ↦ q (j + i % d)
  have hd : 3 ≤ d := by omega
  have hpos : 0 < d := by omega
  refine hu d f ⟨hd, ?_, ?_⟩ _ _ ⟨d-1, Or.inl ?_⟩
  · exact fun i k ↦
      ⟨fun e ↦ Nat.add_left_cancel (h.inj _ (by have := Nat.mod_lt i hpos; omega)
         _ (by have := Nat.mod_lt k hpos; omega) e),
       fun e ↦ congrArg (fun a ↦ q (j + a)) e⟩
  · intro i
    have hi := Nat.mod_lt i hpos
    dsimp [f]
    rw [← Nat.mod_add_mod]
    by_cases hnext : i % d + 1 < d
    · rw [Nat.mod_eq_of_lt hnext, ← Nat.add_assoc]
      exact h.step _ (by omega)
    · rw [show i % d + 1 = d by omega, Nat.mod_self, Nat.add_zero,
          show j + i % d = m by omega]
      exact he
  · dsimp [f]
    rw [Nat.mod_eq_of_lt (show d - 1 < d by omega), show j + (d - 1) = m by omega,
        show d - 1 + 1 = d by omega, Nat.mod_self, Nat.add_zero]
    exact ⟨rfl, rfl⟩

private theorem ring_segment (hr : Ring G n p) (s m : ℕ) (hs : s ≤ n) (hm : m < n) :
    Segment G m (fun i ↦ p (s + i)) := by
  refine ⟨?_, fun i _ ↦ hr.2.2 (s+i)⟩
  intro i hi j hj e
  have he := Nat.add_mod_eq_add_mod_left (n - s) ((hr.2.1 _ _).mp e)
  rw [← Nat.add_assoc, Nat.sub_add_cancel hs, Nat.add_mod_left, ← Nat.add_assoc,
      Nat.sub_add_cancel hs, Nat.add_mod_left, Nat.mod_eq_of_lt (hi.trans_lt hm),
      Nat.mod_eq_of_lt (hj.trans_lt hm)] at he
  exact he

private theorem edge_ordered (hr : Ring G n p) (hu : Only G p)
    {i j : ℕ} (hij : i < j) (hj : j < n) (he : G (p j) (p i)) : EdgeRing p (p j) (p i) := by
  by_cases hd : i + 2 ≤ j
  · have hseg : Segment G j p := by simpa using ring_segment hr 0 j (Nat.zero_le _) hj
    exact close_edge hu hseg hd he
  · exact ⟨i, Or.inr ⟨rfl, congrArg p (show i + 1 = j by omega)⟩⟩

theorem core_edge [DecidableEq V] (G : V → V → Prop) [DecidableRel G]
  (hs : ∀ a b, G a b → G b a) (hl : ∀ a, ¬ G a a)
  (n : ℕ) (p : ℕ → V) (hr : Ring G n p) (hu : Only G p)
  (a b : V) (ha : OnRing n p a) (hb : OnRing n p b) (hab : G a b) :
    EdgeRing p a b := by
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  rcases lt_trichotomy i j with h | rfl | h
  · obtain ⟨k, hk⟩ := edge_ordered hr hu h hj (hs _ _ hab)
    exact ⟨k, hk.symm⟩
  · exact (hl _ hab).elim
  · exact edge_ordered hr hu h hi hab

private theorem segment_push {m : ℕ} {q : ℕ → V} (h : Segment G m q) {v : V}
    (he : G (q m) v) (hf : ∀ i ≤ m, q i ≠ v) :
    ∃ f : ℕ → V, Segment G (m+1) f ∧ (∀ i ≤ m, f i = q i) ∧ f (m+1) = v := by
  let f := fun i ↦ if i ≤ m then q i else v
  have ho : ∀ i ≤ m, f i = q i := fun i hi ↦ if_pos hi
  have hn : f (m+1) = v := if_neg (Nat.not_succ_le_self m)
  refine ⟨f, ⟨?_, ?_⟩, ho, hn⟩
  · intro i hi j hj hij
    rcases Nat.lt_or_eq_of_le hi with hi | rfl <;>
      rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · rw [ho i (by omega), ho j (by omega)] at hij
      exact h.inj i (by omega) j (by omega) hij
    · rw [ho i (by omega), hn] at hij
      exact (hf i (by omega) hij).elim
    · rw [hn, ho j (by omega)] at hij
      exact (hf j (by omega) hij.symm).elim
    · rfl
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · rw [ho i hi.le, ho (i+1) hi]
      exact h.step i hi
    · rw [ho _ le_rfl, hn]
      exact he

private theorem ring_at (hr : Ring G n p) (i : ℕ) : OnRing n p (p i) :=
  ⟨i % n, Nat.mod_lt i (by have := hr.1; omega), (hr.2.1 _ _).mpr (Nat.mod_mod i n)⟩

private theorem ring_left (hr : Ring G n p) {a b : V} (he : EdgeRing p a b) :
    OnRing n p a := by
  obtain ⟨i, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ := he
  · exact ring_at hr _
  · exact ring_at hr _

/-- A neighbour other than the predecessor is fresh at any endpoint off the cycle. -/
private theorem fresh (hl : ∀ a, ¬ G a a) (hr : Ring G n p) (hu : Only G p)
    {m : ℕ} {q : ℕ → V} (h : Segment G m q) (hout : ¬OnRing n p (q m))
    {v : V} (he : G (q m) v) (hv : v ≠ q (m-1)) : ∀ i ≤ m, q i ≠ v := by
  intro i hi eq
  subst v
  by_cases hfar : i + 2 ≤ m
  · exact hout (ring_left hr (close_edge hu h hfar he))
  · rcases Nat.lt_or_eq_of_le hi with hlt | hEq
    · exact hv (congrArg q (show i = m - 1 by omega))
    · exact hl _ (hEq ▸ he)

/-- The path already visits every possible point of entry into the cycle. -/
private structure Escape [DecidableEq V] (G : V → V → Prop) (n : ℕ) (p : ℕ → V)
    (U : Finset V) (m : ℕ) (q : ℕ → V) : Prop extends Segment G m q where
  inside : ∀ i ≤ m, q i ∈ U ∨ OnRing n p (q i)
  tail : q m ∈ U
  outside : ¬OnRing n p (q m)
  covered : ∀ x ∈ U, ¬OnRing n p x → ∀ y, OnRing n p y → G x y → ∃ i ≤ m, q i = y

variable [DecidableEq V] {U : Finset V}

private theorem grow [DecidableRel G] (hl : ∀ a, ¬ G a a) (hr : Ring G n p) (hu : Only G p)
    (h : ∀ r ∈ U, 2 ≤ (nb G U r).card) {m : ℕ} {q : ℕ → V} (hq : Escape G n p U m q) :
    ∃ f, Escape G n p U (m+1) f := by
  obtain ⟨v, hv, hvne⟩ := exists_mem_ne (h _ hq.tail) (q (m-1))
  obtain ⟨hvu, he⟩ := mem_filter.mp hv
  have hf := fresh hl hr hu hq.toSegment hq.outside he hvne
  obtain ⟨f, fs, fo, fn⟩ := segment_push hq.toSegment he hf
  refine ⟨f, fs, ?_, fn.symm ▸ hvu, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · rw [fo _ (by omega)]
      exact hq.inside i (by omega)
    · rw [fn]
      exact Or.inl hvu
  · rw [fn]
    intro hvR
    obtain ⟨i, hi, ei⟩ := hq.covered _ hq.tail hq.outside _ hvR he
    exact hf i hi ei
  · intro x hx hxR y hy hexy
    obtain ⟨i, hi, ei⟩ := hq.covered x hx hxR y hy hexy
    exact ⟨i, by omega, (fo i hi).trans ei⟩

private theorem impossible_escape [DecidableRel G]
    (hl : ∀ a, ¬ G a a) (hr : Ring G n p) (hu : Only G p)
    (h : ∀ r ∈ U, 2 ≤ (nb G U r).card) {m : ℕ} {q : ℕ → V} (hq : Escape G n p U m q) :
    False := by
  have ext : ∀ k : ℕ, ∃ f, Escape G n p U (m+k) f := by
    intro k
    induction k with
    | zero => exact ⟨q, hq⟩
    | succ k ih =>
      obtain ⟨f, hf⟩ := ih
      exact grow hl hr hu h hf
  let S := U ∪ (range n).image p
  obtain ⟨f, hf⟩ := ext S.card
  have hb : m + S.card + 1 ≤ S.card := by
    refine le_card_of_inj_on_range f ?_ ?_
    · intro i hi
      apply mem_union.mpr
      rcases hf.inside i (by omega) with hiU | ⟨j, hj, ej⟩
      · exact Or.inl hiU
      · exact Or.inr (mem_image.mpr ⟨j, mem_range.mpr hj, ej⟩)
    · exact fun i hi j hj ↦ hf.inj i (Nat.le_of_lt_succ hi) j (Nat.le_of_lt_succ hj)
  omega

/-- Traverse the entire ring once, ending at a prescribed neighbour of an outside point. -/
private theorem escape_from_ring (hs : ∀ a b, G a b → G b a) (hr : Ring G n p)
    {x y : V} (hx : x ∈ U) (hxo : ¬OnRing n p x) (hy : OnRing n p y) (he : G x y) :
    ∃ f, Escape G n p U n f := by
  obtain ⟨i, hi, rfl⟩ := hy
  let s := i+1
  let q := fun j ↦ p (s + j)
  have hn := hr.1
  have hseg : Segment G (n-1) q := ring_segment hr s (n-1) hi (by omega)
  have hend : q (n-1) = p i :=
    (hr.2.1 _ _).mpr (by rw [show s + (n-1) = i + n by omega, Nat.add_mod_right])
  have hstep : G (q (n-1)) x := hend.symm ▸ hs _ _ he
  have hf : ∀ j ≤ n-1, q j ≠ x := fun j _ ej ↦ hxo (ej ▸ (show OnRing n p (q j) from ring_at hr _))
  obtain ⟨f, fs, fo, fn⟩ := segment_push hseg hstep hf
  rw [show n - 1 + 1 = n by omega] at fs fn
  refine ⟨f, fs, ?_, fn.symm ▸ hx, fn.symm ▸ hxo, ?_⟩
  · intro j hj
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · rw [fo j (by omega)]
      exact Or.inr (ring_at hr _)
    · rw [fn]
      exact Or.inl hx
  · rintro a _ _ b ⟨k, _, rfl⟩ _
    have hj := Nat.mod_lt (n-s+k) (show 0 < n by omega)
    refine ⟨(n-s+k) % n, hj.le, (fo _ (by omega)).trans ((hr.2.1 _ _).mpr ?_)⟩
    rw [Nat.add_mod_mod, show s + (n-s+k) = n + k by omega, Nat.add_mod_left]

theorem core_subset (G : V → V → Prop) [DecidableRel G]
    (hs : ∀ a b, G a b → G b a) (hl : ∀ a, ¬ G a a)
    (n : ℕ) (p : ℕ → V) (hr : Ring G n p) (hu : Only G p)
    (U : Finset V) (h : ∀ r ∈ U, 2 ≤ (nb G U r).card) : ∀ r ∈ U, OnRing n p r := by
  intro r hrU
  by_contra ho
  by_cases hc : ∃ x ∈ U, ¬OnRing n p x ∧ ∃ y, OnRing n p y ∧ G x y
  · obtain ⟨x, hx, hxo, y, hy, he⟩ := hc
    obtain ⟨f, hf⟩ := escape_from_ring hs hr hx hxo hy he
    exact impossible_escape hl hr hu h hf
  · have hq : Escape G n p U 0 (fun _ ↦ r) := by
      refine ⟨⟨fun i hi j hj _ ↦ by omega, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩,
        fun _ _ ↦ Or.inl hrU, hrU, ho, ?_⟩
      exact fun x hx hxo y hy he ↦ (hc ⟨x, hx, hxo, y, hy, he⟩).elim
    exact impossible_escape hl hr hu h hq

end Uni61
