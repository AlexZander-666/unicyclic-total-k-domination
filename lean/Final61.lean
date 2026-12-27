import Lift61
import Finish61
import Reduce61
namespace Uni61
open Finset
variable {V : Type} [LinearOrder V] [Fintype V]

/-- Every nonempty proper vertex set has an edge to its complement. -/
def Connected (G : V → V → Prop) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ univ → ∃ a ∈ S, ∃ b ∉ S, G a b

/-- The undirected edge set, independently of starting vertex and direction. -/
def UniqueRing (G : V → V → Prop) (n : ℕ) (p : ℕ → V) : Prop :=
  Ring G n p ∧ ∀ m q, Ring G m q → ∀ a b, EdgeRing q a b ↔ EdgeRing p a b

def width (n : ℕ) := if n%2 = 1 then n else n/2

variable {G : V → V → Prop} [DecidableRel G] {n : ℕ} {p : ℕ → V}

omit [LinearOrder V] in
theorem liveGraph (hc : Connected G) (hr : Ring G n p) :
    Elim.Live G univ univ := by
  intro a _
  have two : p 0 ≠ p 1 := by
    intro e
    have f := (hr.2.1 0 1).mp e
    have hn := hr.1
    rw [Nat.mod_eq_of_lt (by omega : 0 < n), Nat.mod_eq_of_lt (by omega : 1 < n)] at f
    contradiction
  have proper : ({a} : Finset V) ≠ univ := by
    intro e
    have all (b : V) : b = a := mem_singleton.mp (e.symm ▸ mem_univ b)
    exact two ((all _).trans (all _).symm)
  obtain ⟨c,hc',b,_,hb⟩ := hc _ (singleton_nonempty a) proper
  rw [mem_singleton] at hc'
  subst c
  exact ⟨b,mem_filter.mpr ⟨mem_univ b,hb⟩⟩

omit [Fintype V] in
theorem terminal (hs : ∀ a b, G a b → G b a) (hl : ∀ a, ¬ G a a)
    (hr : UniqueRing G n p) {R C : Finset V} (hd : Dense G R C) :
    ∃ d, C.card = d*width n ∧ d ≤ 2 ∧ (d = 0 ↔ C = ∅) ∧
      ∀ k, Opt G R C k (d*((width n*k+1)/2)) := by
  have hu : Only G p := fun m q h a b => (hr.2 m q h a b).mp
  have sub := core_subset G hs hl n p hr.1 hu (R ∪ C) (by
    intro a ha
    rcases mem_union.mp ha with h|h
    · exact (hd.1 _ h).trans (card_le_card (filter_subset_filter _ subset_union_right))
    · exact (hd.2 _ h).trans (card_le_card (filter_subset_filter _ subset_union_left)))
  obtain ⟨jump,bridge⟩ := proj hr.1 hd sub (core_edge G hs hl n p hr.1 hu)
  have sc (a) (ha : a ∈ C) := sub a (mem_union_right _ ha)
  have trans (k w : ℕ) (h : Exact p C k w) : Opt G R C k w := by
    obtain ⟨⟨x,hx,ex⟩,lo⟩ := h
    exact ⟨⟨x,(bridge _ _).mpr hx,ex⟩,fun y hy => lo y ((bridge _ _).mp hy)⟩
  unfold width
  split
  next odd =>
    obtain ⟨d,sz,le,hz,he⟩ := oddLift hr.1 odd jump sc
    exact ⟨d,sz,by omega,hz,fun k => trans _ _ (he k)⟩
  next even =>
    obtain ⟨d,sz,le,hz,he⟩ := evenLift hr.1 (show n = 2*(n/2) by omega) jump sc
    exact ⟨d,sz,le,hz,fun k => trans _ _ (he k)⟩

/-- A single graph-only plan determines the number of odd residual blocks. -/
def Claim : Prop :=
  ∀ {V : Type} [LinearOrder V] [Fintype V] (G : V → V → Prop) [DecidableRel G],
  (∀ a b, G a b → G b a) → (∀ a, ¬ G a a) → Connected G →
  ∀ (n : ℕ) (p : ℕ → V), UniqueRing G n p →
  ∃ (z : Elim.Plan G univ univ) (d : ℕ),
    2 ≤ width n ∧ z.steps.length ≤ (univ : Finset V).card ∧
    z.cols.card = d * width n ∧ d = z.cols.card / width n ∧ d ≤ 2 ∧
    (d = 0 ↔ z.cols = ∅) ∧
    (qcount d (width n) = 0 ↔ n%4 = 0 ∨ z.cols = ∅) ∧
    (∀ k, Opt G z.rows z.cols k (d*((width n*k+1)/2))) ∧
    Verdict G (Elim.charge z.steps) d (width n)

theorem unicyclic : Claim := by
  intro V ord fin G dec hs hl hc n p hr
  let z := Elim.plan G hs univ univ (liveGraph hc hr.1)
  obtain ⟨d,sz,le,hz,he⟩ := terminal hs hl hr z.valid.dense
  have hn := hr.1.1
  have hw : 2 ≤ width n := by unfold width; split <;> omega
  refine ⟨z,d,hw,?_,sz,?_,le,hz,?_,he,?_⟩
  · have h := z.valid.length
    omega
  · rw [sz,Nat.mul_div_cancel _ (by omega : 0 < width n)]
  · rw [qcount_zero,hz,or_comm]
    have h : width n % 2 = 0 ↔ n%4 = 0 := by unfold width; split <;> omega
    rw [h]
  · exact verdict _ _ _ _ le (fun k _ => z.valid.liftOpt (he k))

end Uni61
