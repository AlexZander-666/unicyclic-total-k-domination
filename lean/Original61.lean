import Final61
import Mathlib.Data.Fintype.Pi
open Uni61 Finset
namespace Original
variable {V : Type} [LinearOrder V] [Fintype V] (G : V → V → Prop) [DecidableRel G]

abbrev Label (V : Type) (k : ℕ) := V → Fin (k+1)
def Feasible (k : ℕ) (x : Label V k) : Prop :=
  ∀ v, k ≤ ∑ u ∈ univ.filter (fun u => G v u ∧ u ≠ v), (x u).val
def wt {k : ℕ} (x : Label V k) := ∑ v, (x v).val
def Minimum (k v : ℕ) :=
  (∃ f, Feasible G k f ∧ wt f = v) ∧ ∀ g, Feasible G k g → v ≤ wt g

theorem bounded (k : ℕ) :
    Finite {f : Label V k // Feasible G k f} := by infer_instance

variable {G}
theorem bridge (hl : ∀ a, ¬G a a) (k : ℕ) (x : Label V k) :
    Feasible G k x ↔ Good G univ univ k (fun v => (x v).val) := by
  have e (v : V) : univ.filter (fun u => G v u ∧ u ≠ v) = nb G univ v := by
    ext u
    simp only [nb,mem_filter,mem_univ,true_and]
    exact and_iff_left_of_imp fun h eq => hl _ (eq ▸ h)
  unfold Feasible
  simp only [e]
  exact ⟨fun h => ⟨fun c _ => Nat.le_of_lt_succ (x c).isLt, fun v _ => h v⟩,
    fun h v => h.2 v (mem_univ v)⟩

theorem minimum (hl : ∀ a, ¬G a a) {k w : ℕ} (h : Opt G univ univ k w) :
    Minimum G k w := by
  obtain ⟨⟨f,hf,hc⟩,lo⟩ := h
  let x : Label V k := fun v => ⟨f v, Nat.lt_succ_of_le (hf.1 v (mem_univ v))⟩
  exact ⟨⟨x,(bridge hl k x).mpr hf,hc⟩,fun g hg => lo _ ((bridge hl k g).mp hg)⟩

theorem backtranslate (hs : ∀ a b, G a b → G b a) (hl : ∀ a, ¬G a a)
    (hc : Connected G) (hu : ∃ n p, UniqueRing G n p) :
    ∃ (z : Elim.Plan G univ univ) (m d : ℕ),
      z.steps.length ≤ (univ : Finset V).card ∧
      2 ≤ m ∧ d ≤ 2 ∧ d = z.cols.card / m ∧
      let t := Elim.charge z.steps
      let q := d*(m%2)
      let γ := fun k => t*k + d*((m*k+1)/2)
      (∀ k, 0 < k → Minimum G k (γ k)) ∧
      (∀ k, 0 < k → γ k + q*(k/2) = k*γ 1) ∧
      ((∀ k, 0 < k → γ k = k*γ 1) ↔ q = 0) ∧
      (q = 0 ↔ γ 2 = 2*γ 1) ∧
      (0 < q → ∃ (f : Label V 1) (g : Label V 2),
        Feasible G 1 f ∧ Feasible G 2 g ∧ wt f = γ 1 ∧
        (∀ x, Feasible G 1 x → wt f ≤ wt x) ∧ wt g + q = 2*wt f ∧ wt g < 2*wt f) := by
  obtain ⟨n,p,hr⟩ := hu
  obtain ⟨z,d,hm,len,_,hd,hb,_,_,_,ver⟩ := Uni61.unicyclic G hs hl hc n p hr
  obtain ⟨ho,_,split,_,all,two,strict,_⟩ := ver
  refine ⟨z,width n,d,len,hm,hb,hd,fun k hk => minimum hl (ho k hk),fun k _ => split k,all,two,?_⟩
  intro hq
  obtain ⟨⟨f,hf,ef⟩,lo⟩ := minimum hl (ho 1 (by decide))
  obtain ⟨g,hg,eg⟩ := (minimum hl (ho 2 (by decide))).1
  refine ⟨f,g,hf,hg,ef,?_⟩
  rw [ef,eg]
  exact ⟨lo,value_two _ _ _,strict hq 2 (by decide)⟩

end Original
