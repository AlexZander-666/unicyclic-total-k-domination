import Final61
open Uni61 Finset
namespace Probe
abbrev V := Fin 6
def pt (i : ℕ) : V := ⟨i%6, by omega⟩
def adj (a b : V) := (a.val+1)%6 = b.val ∨ (b.val+1)%6 = a.val
instance : DecidableRel adj := fun a b => by unfold adj; infer_instance
theorem symm : ∀ a b, adj a b → adj b a := fun _ _ h => h.symm
theorem loopless : ∀ a, ¬adj a a := by decide +kernel
theorem cycle : Uni61.Ring adj 6 pt := by
  refine ⟨by decide, fun i j => ?_, fun i => ?_⟩
  · exact Fin.ext_iff
  · left
    exact Nat.mod_add_mod i 6 1
theorem conn : Connected adj := by
  intro S hne hproper
  by_contra h
  have closed (a : V) (ha : a ∈ S) (b : V) (hab : adj a b) : b ∈ S := by
    by_contra hnb
    exact h ⟨a,ha,b,hnb,hab⟩
  obtain ⟨v,hv⟩ := hne
  have step (i : ℕ) : pt (v.val+i) ∈ S := by
    induction i with
    | zero =>
      rw [Nat.add_zero,show pt v.val = v from Fin.ext (Nat.mod_eq_of_lt v.isLt)]
      exact hv
    | succ i ih => exact closed _ ih _ (cycle.2.2 (v.val+i))
  apply hproper
  apply Finset.eq_univ_of_forall
  intro a
  have he : pt (v.val + (6-v.val+a.val)) = a := by
    ext
    dsimp [pt]
    omega
  exact he ▸ step _
theorem two (a b c d : V) (ab : adj a b) (ac : adj a c) (ad : adj a d)
    (h : b ≠ c) : d = b ∨ d = c := by
  revert a b c d
  decide +kernel
def goodClosed (k : ℕ) (x : V → ℕ) :=
  (∀ c ∈ (univ : Finset V), x c ≤ k) ∧
  ∀ r ∈ (univ : Finset V), k ≤ ∑ c ∈ univ.filter (fun c => adj r c ∨ r = c), x c
def sparse (c : V) : ℕ := if c.val%3 = 0 then 1 else 0
def optimal (c : V) : ℕ := if c.val%3 = 2 then 0 else 1
theorem closed_error : goodClosed 1 sparse ∧ ¬Good adj univ univ 1 sparse := by
  unfold goodClosed Good
  decide +kernel
theorem positive : Good adj univ univ 1 optimal ∧ Good adj univ univ 2 (fun _ => 1) := by
  unfold Good
  decide +kernel
theorem dense : Dense adj univ univ := by
  unfold Dense
  decide +kernel
theorem allEdges {m : ℕ} {q : ℕ → V} (hr : Uni61.Ring adj m q) (a b : V) :
    EdgeRing q a b ↔ adj a b := by
  constructor
  · rintro ⟨i,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
    · exact hr.2.2 _
    · exact symm _ _ (hr.2.2 _)
  let S := (range m).image q
  have hm := hr.1
  have edge (a b : V) (ha : a ∈ S) (hab : adj a b) : EdgeRing q a b := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    let i := j+(m-1)
    have eq : q (i+1) = q j := by
      rw [show i+1 = j+m by unfold i; omega]
      exact plusPeriod hr _
    rw [← eq] at hab ⊢
    rcases two _ _ _ _ (symm _ _ (hr.2.2 i)) (hr.2.2 (i+1)) hab (noSkip hr i) with e|e
    · exact ⟨i,Or.inr ⟨e.symm,rfl⟩⟩
    · exact ⟨i+1,Or.inl ⟨rfl,e.symm⟩⟩
  have all (i : ℕ) : q i ∈ S :=
    mem_image.mpr ⟨i%m,mem_range.mpr (Nat.mod_lt i (by omega)),(hr.2.1 _ _).mpr (Nat.mod_mod i m)⟩
  have full : S = univ := by
    by_contra hn
    obtain ⟨u,hu,v,hv,h⟩ := conn S ⟨_,all 0⟩ hn
    obtain ⟨i, (⟨_,rfl⟩|⟨rfl,_⟩)⟩ := edge u v hu h
    · exact hv (all _)
    · exact hv (all _)
  exact edge a b (full.symm ▸ mem_univ _)
theorem unique : UniqueRing adj 6 pt :=
  ⟨cycle, fun _ _ hr a b => (allEdges hr a b).trans (allEdges cycle a b).symm⟩
def merged (t d m k : ℕ) := t*k + ((d*m*k+1)/2)
theorem sameRun :
    ∃ z : Elim.Plan adj univ univ,
      z.steps = [] ∧ z.cols = univ ∧ z.rows = univ ∧
      let t := Elim.charge z.steps
      let m := width 6
      let d := z.cols.card / m
      d = 2 ∧ m = 3 ∧ value t d m 1 = 4 ∧ merged t d m 1 = 3 ∧
      Opt adj univ univ 1 4 ∧ Opt adj univ univ 2 6 ∧ ¬Opt adj univ univ 1 3 := by
  obtain ⟨z,d,_,_,_,hd,_,_,_,_,ver⟩ := Uni61.unicyclic adj symm loopless conn 6 pt unique
  obtain ⟨hs,hr,hc⟩ := z.valid.unique (.done dense)
  refine ⟨z,hs,hc,hr,?_⟩
  rw [hs,hc]
  rw [hc] at hd
  subst d
  rw [hs] at ver
  have h1 : Opt adj univ univ 1 4 := ver.1 1 (by decide)
  have h2 : Opt adj univ univ 2 6 := ver.1 2 (by decide)
  refine ⟨rfl,rfl,rfl,rfl,h1,h2,?_⟩
  intro h
  obtain ⟨x,hx,hw⟩ := h.1
  have hlow := h1.2 x hx
  omega
end Probe
