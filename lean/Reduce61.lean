import Core61

namespace Uni61
open Finset
namespace Elim

variable {V : Type} [LinearOrder V]

/-- Replace a single column and retain all other labels. -/
def put (x : V → ℕ) (c : V) (a : ℕ) (i : V) : ℕ := if i = c then a else x i

theorem sum_put {S : Finset V} {c : V} (hc : c ∈ S) (x : V → ℕ) (a : ℕ) :
    ∑ i ∈ S, put x c a i = (∑ i ∈ S.erase c, x i) + a :=
  calc
    _ = (∑ i ∈ S.erase c, put x c a i) + put x c a c := (sum_erase_add S _ hc).symm
    _ = _ := congrArg₂ Nat.add
      (sum_congr rfl fun _ hi => if_neg (mem_erase.mp hi).1) (if_pos rfl)

theorem sum_put_absent {S : Finset V} {c : V} (hc : c ∉ S) (x : V → ℕ) (a : ℕ) :
    ∑ i ∈ S, put x c a i = ∑ i ∈ S, x i :=
  sum_congr rfl fun _ hi => if_neg (ne_of_mem_of_not_mem hi hc)

/-- Truncated transfer from the erased column c into b. -/
def shift (x : V → ℕ) (k c' : ℕ) (b : V) := put x b (min k (x b + c'))

theorem shift_exact {S : Finset V} {c b : V} (hc : c ∈ S) (hb : b ∈ S.erase c)
    (x : V → ℕ) (k : ℕ) :
    (∑ i ∈ S.erase c, shift x k (x c) b i) + (x b + x c - k) = ∑ i ∈ S, x i :=
  calc
    _ = ((∑ i ∈ (S.erase c).erase b, x i) + min k (x b + x c)) + (x b + x c - k) :=
      congrArg (· + (x b + x c - k)) (sum_put hb x _)
    _ = ((∑ i ∈ (S.erase c).erase b, x i) + x b) + x c := by omega
    _ = _ := (congrArg (· + x c) (sum_erase_add _ x hb)).trans (sum_erase_add _ x hc)

theorem shift_cover {S : Finset V} {c b : V} (hc : c ∈ S) (hb : b ∈ S.erase c)
    (x : V → ℕ) (k : ℕ) (hx : k ≤ ∑ i ∈ S, x i) :
    k ≤ ∑ i ∈ S.erase c, shift x k (x c) b i :=
  if h : k ≤ x b + x c then
    (sum_put hb x (min k (x b + x c))).symm ▸
      Nat.le_add_left_of_le (Nat.le_min.mpr ⟨le_rfl, h⟩)
  else
    let he := shift_exact hc hb x k
    by omega

theorem shift_mono {S : Finset V} {b : V} (x : V → ℕ) (k a : ℕ) (h : x b ≤ k) :
    (∑ i ∈ S, x i) ≤ ∑ i ∈ S, shift x k a b i :=
  if hb : b ∈ S then
    calc
      _ = (∑ i ∈ S.erase b, x i) + x b := (sum_erase_add _ _ hb).symm
      _ ≤ _ + min k (x b + a) := Nat.add_le_add_left (Nat.le_min.mpr ⟨h, Nat.le_add_right _ _⟩) _
      _ = _ := (sum_put hb _ _).symm
  else (sum_put_absent hb x _).symm.le

inductive Action (V : Type) where
  | idle (c : V)
  | force (single : Bool) (r c : V)
  | move (c r b : V)

namespace Action

def col : Action V → V
  | .idle c | .force _ _ c | .move c _ _ => c

def units : Action V → ℕ
  | .force .. => 1
  | _ => 0

def send (k : ℕ) (x : V → ℕ) : Action V → V → ℕ
  | .move c _ b => shift x k (x c) b
  | _ => x

def save (k : ℕ) (x : V → ℕ) : Action V → ℕ
  | .idle c => x c
  | .force .. => 0
  | .move c _ b => x b + x c - k

def back (k : ℕ) (z : V → ℕ) (a : Action V) := put z a.col (a.units * k)

def rows (G : V → V → Prop) [DecidableRel G] (R : Finset V) : Action V → Finset V
  | .force _ _ c => R.filter (fun r => ¬ G r c)
  | _ => R

end Action

variable {G : V → V → Prop} [DecidableRel G] {R C : Finset V}

inductive Legal (G : V → V → Prop) [DecidableRel G] (R C : Finset V) : Action V → Prop where
  | idle {c} (hc : c ∈ C) (hz : ∀ r ∈ R, ¬ G r c) : Legal G R C (.idle c)
  | force {s r c} (hc : c ∈ C) (hr : r ∈ R) (hu : nb G C r = {c}) :
      Legal G R C (.force s r c)
  | move {c r b} (hc : c ∈ C) (hu : ∀ u ∈ R, G u c → u = r)
      (hb : b ∈ (nb G C r).erase c) : Legal G R C (.move c r b)

variable {a : Action V} {k : ℕ} {x : V → ℕ}

theorem Legal.mem (h : Legal G R C a) : a.col ∈ C :=
  match h with
  | .idle hc _ | .force hc _ _ | .move hc _ _ => hc

theorem nb_del (G : V → V → Prop) [DecidableRel G] (C : Finset V) (r c : V) :
    nb G (C.erase c) r = (nb G C r).erase c := filter_erase _ _ _

theorem nb_unchanged {r c : V} (h : ¬ G r c) : nb G (C.erase c) r = nb G C r :=
  (nb_del G C r c).trans (erase_eq_of_notMem fun hm => h (mem_filter.mp hm).2)

theorem forward_move {c r b : V} (hcC : c ∈ C)
    (hu : ∀ u ∈ R, G u c → u = r) (hb : b ∈ (nb G C r).erase c) (hx : Good G R C k x) :
    Good G R (C.erase c) k (shift x k (x c) b) :=
  let hbC := (mem_filter.mp (mem_erase.mp hb).2).1
  ⟨fun i hi =>
     if e : i = b then (if_pos e : put x b (min k (x b + x c)) i = _).le.trans (min_le_left _ _)
     else (if_neg e : put x b (min k (x b + x c)) i = _).le.trans (hx.1 _ (mem_erase.mp hi).2),
   fun u huR =>
     if h : G u c then
       let hbu : b ∈ (nb G C u).erase c := (hu u huR h).symm ▸ hb
       (nb_del G C u c).symm ▸ shift_cover (mem_filter.mpr ⟨hcC, h⟩) hbu x k (hx.2 u huR)
     else (nb_unchanged (C := C) h).symm ▸
       (hx.2 u huR).trans (shift_mono x k (x c) (hx.1 b hbC))⟩

theorem Legal.forward (h : Legal G R C a) (hx : Good G R C k x) :
    Good G (a.rows G R) (C.erase a.col) k (a.send k x) ∧
    (∑ i ∈ C.erase a.col, a.send k x i) + a.units*k + a.save k x = ∑ i ∈ C, x i :=
  match h with
  | .idle hc hz =>
      ⟨⟨fun _ hi => hx.1 _ (mem_erase.mp hi).2,
        fun r hr => (nb_unchanged (C := C) (hz r hr)).symm ▸ hx.2 r hr⟩,
       by simpa only [Action.col, Action.send, Action.units, Action.save, Nat.zero_mul, add_zero]
         using sum_erase_add _ x hc⟩
  | .force (c := c) (r := r) hc hr hu =>
      let he : x c = k := le_antisymm (hx.1 c hc) (by simpa [hu] using hx.2 r hr)
      ⟨⟨fun _ hi => hx.1 _ (mem_erase.mp hi).2,
        fun u hmem =>
          let hp : u ∈ R ∧ ¬ G u c := mem_filter.mp hmem
          (nb_unchanged (C := C) hp.2).symm ▸ hx.2 u hp.1⟩,
       by simpa only [Action.col, Action.send, Action.units, Action.save, Nat.one_mul, add_zero, he]
         using sum_erase_add _ x hc⟩
  | .move hc hu hb =>
      let hb' := mem_erase.mpr ⟨(mem_erase.mp hb).1, (mem_filter.mp (mem_erase.mp hb).2).1⟩
      ⟨forward_move hc hu hb hx,
       by simpa only [Action.col, Action.send, Action.units, Action.save, Nat.zero_mul, add_zero]
         using shift_exact hc hb' x k⟩

theorem Legal.bound (h : Legal G R C a) (k : ℕ) : a.units*k ≤ k := by
  cases h <;> simp [Action.units]

theorem Legal.missing (h : Legal G R C a) {r} (hr : r ∈ R) (hr' : r ∉ a.rows G R) :
    G r a.col ∧ a.units*k = k :=
  match h with
  | .idle .. | .move .. => False.elim (hr' hr)
  | .force (c := c) _ _ _ =>
      ⟨Classical.byContradiction fun hn => hr' (mem_filter.mpr ⟨hr, hn⟩), Nat.one_mul _⟩

theorem Legal.backward (h : Legal G R C a) {z : V → ℕ}
    (hz : Good G (a.rows G R) (C.erase a.col) k z) :
    Good G R C k (a.back k z) ∧
    (∑ i ∈ C, a.back k z i) = (∑ i ∈ C.erase a.col, z i) + a.units*k :=
  ⟨⟨fun i hi => if e : i = a.col then
      (if_pos e : put z a.col (a.units*k) i = _).le.trans (h.bound k)
    else (if_neg e : put z a.col (a.units*k) i = _).le.trans (hz.1 i (mem_erase.mpr ⟨e, hi⟩)),
    fun r hr =>
      if he : G r a.col then
        let hsum := sum_put (S := nb G C r) (mem_filter.mpr ⟨h.mem, he⟩) z (a.units*k)
        let hl : k ≤ (∑ i ∈ (nb G C r).erase a.col, z i) + a.units*k :=
          if hr' : r ∈ a.rows G R then
            Nat.le_add_right_of_le ((nb_del G C r a.col) ▸ hz.2 r hr')
          else Nat.le_add_left_of_le (h.missing (k := k) hr hr').2.ge
        hl.trans hsum.ge
      else
        let hr' : r ∈ a.rows G R := Classical.byContradiction fun hn =>
          he (h.missing (k := k) hr hn).1
        let hs : k ≤ ∑ i ∈ nb G C r, z i := (nb_unchanged (C := C) he) ▸ hz.2 r hr'
        hs.trans (sum_put_absent (S := nb G C r) (c := a.col)
          (fun hm => he (mem_filter.mp hm).2) z (a.units*k)).ge⟩,
   sum_put h.mem z _⟩

/-- The all-ones assignment at k = 1 detects empty rows exactly. -/
def Live (G : V → V → Prop) [DecidableRel G] (R C : Finset V) :=
  ∀ r ∈ R, (nb G C r).Nonempty

theorem all_ones (hn : Live G R C) : Good G R C 1 (fun _ => 1) :=
  ⟨fun _ _ => le_rfl, fun r hr =>
    (hn r hr).elim fun c hc => (Nat.le_add_left 1 _).trans
      (sum_erase_add _ (fun _ => 1) (a := c) hc).le⟩

theorem Legal.live (h : Legal G R C a) (hn : Live G R C) :
    Live G (a.rows G R) (C.erase a.col) :=
  fun r hr =>
    let hg := (h.forward (all_ones hn)).1.2 r hr
    Classical.byContradiction fun hz =>
      (by simp [not_nonempty_iff_eq_empty.mp hz] at hg)

omit [LinearOrder V] in
theorem reject_empty {r : V} (hr : r ∈ R) (he : ¬ (nb G C r).Nonempty)
    (hk : 0 < k) (hx : Good G R C k x) : False :=
  hk.not_ge (by simpa [not_nonempty_iff_eq_empty.mp he] using hx.2 r hr)

def idleCols (G : V → V → Prop) [DecidableRel G] (R C : Finset V) :=
  C.filter fun c => (nb G R c).card = 0

def leafRows (G : V → V → Prop) [DecidableRel G] (R C : Finset V) :=
  R.filter fun r => (nb G C r).card = 1

def singleRows (G : V → V → Prop) [DecidableRel G] (R C : Finset V) :=
  (leafRows G R C).filter fun r =>
    ((nb G C r).filter fun c => (nb G R c).card = 1).Nonempty

def leafCols (G : V → V → Prop) [DecidableRel G] (R C : Finset V) :=
  C.filter fun c => (nb G R c).card = 1

def First (S : Finset V) (x : V) := x ∈ S ∧ ∀ y ∈ S, x ≤ y

theorem first_min {S : Finset V} (hs : S.Nonempty) : First S (S.min' hs) :=
  ⟨min'_mem _ _, fun _ hy => min'_le _ _ hy⟩

/-- No earlier rule fires. All choices, including the receiver, are minima in the given order. -/
inductive Priority (G : V → V → Prop) [DecidableRel G] (R C : Finset V) : Action V → Prop where
  | idle {c} (hc : First (idleCols G R C) c) : Priority G R C (.idle c)
  | single {r c} (hz : ¬ (idleCols G R C).Nonempty)
      (hr : First (singleRows G R C) r) (hu : nb G C r = {c}) (hc : nb G R c = {r}) :
      Priority G R C (.force true r c)
  | force {r c} (hz : ¬ (idleCols G R C).Nonempty) (hs : ¬ (singleRows G R C).Nonempty)
      (hr : First (leafRows G R C) r) (hu : nb G C r = {c}) :
      Priority G R C (.force false r c)
  | move {c r b} (hz : ¬ (idleCols G R C).Nonempty) (hs : ¬ (singleRows G R C).Nonempty)
      (hl : ¬ (leafRows G R C).Nonempty) (hc : First (leafCols G R C) c)
      (hu : nb G R c = {r}) (hb : First ((nb G C r).erase c) b) :
      Priority G R C (.move c r b)

omit [LinearOrder V] in
theorem unique_nb {S : Finset V} {a : V} (hs : S.card = 1) (ha : a ∈ S) : S = {a} :=
  (card_eq_one.mp hs).elim fun b he =>
    have hab : a = b := mem_singleton.mp (he ▸ ha)
    he.trans (congrArg singleton hab.symm)

omit [LinearOrder V] in
theorem mem_nb_singleton {S : Finset V} {a : V} (he : S = {a}) : a ∈ S :=
  he.symm ▸ mem_singleton_self a

omit [LinearOrder V] in
theorem row_degree (hn : Live G R C) (hl : ¬ (leafRows G R C).Nonempty) {r : V}
    (hr : r ∈ R) : 2 ≤ (nb G C r).card :=
  have hp := card_pos.mpr (hn r hr)
  have hq : (nb G C r).card ≠ 1 := fun he => hl ⟨r, mem_filter.mpr ⟨hr, he⟩⟩
  by omega

omit [LinearOrder V] in
theorem col_degree (hz : ¬ (idleCols G R C).Nonempty) (hl : ¬ (leafCols G R C).Nonempty)
    {c : V} (hc : c ∈ C) : 2 ≤ (nb G R c).card :=
  have hp : (nb G R c).card ≠ 0 := fun he => hz ⟨c, mem_filter.mpr ⟨hc, he⟩⟩
  have hq : (nb G R c).card ≠ 1 := fun he => hl ⟨c, mem_filter.mpr ⟨hc, he⟩⟩
  by omega

theorem Priority.legal (h : Priority G R C a) (hs : ∀ i j, G i j → G j i) : Legal G R C a :=
  match h with
  | .idle (c := c) hc =>
      let hh : c ∈ C ∧ (nb G R c).card = 0 := mem_filter.mp hc.1
      .idle hh.1 fun r hr he =>
        (card_pos.mpr (show (nb G R c).Nonempty from
          ⟨r, mem_filter.mpr ⟨hr, hs _ _ he⟩⟩)).ne' hh.2
  | .single _ hr hu _ =>
      .force (mem_filter.mp (mem_nb_singleton hu)).1
        (mem_filter.mp (mem_filter.mp hr.1).1).1 hu
  | .force _ _ hr hu =>
      .force (mem_filter.mp (mem_nb_singleton hu)).1 (mem_filter.mp hr.1).1 hu
  | .move _ _ _ hc hu hb =>
      .move (mem_filter.mp hc.1).1 (fun u hmem he =>
        mem_singleton.mp (hu ▸ (show u ∈ nb G R _ from
          mem_filter.mpr ⟨hmem, hs _ _ he⟩))) hb.1

inductive Next (G : V → V → Prop) [DecidableRel G] (R C : Finset V) where
  | stop (hd : Dense G R C)
  | step (act : Action V) (hp : Priority G R C act)

/-- Select by the ordered graph alone. Empty rows are excluded exactly by Live. -/
def choose (G : V → V → Prop) [DecidableRel G] (hs : ∀ i j, G i j → G j i)
    (R C : Finset V) (hn : Live G R C) : Next G R C :=
  if hz : (idleCols G R C).Nonempty then
    .step (.idle ((idleCols G R C).min' hz)) (.idle (first_min hz))
  else if h₁ : (singleRows G R C).Nonempty then
    let r := (singleRows G R C).min' h₁
    have hr : First (singleRows G R C) r := first_min h₁
    have hr' : r ∈ leafRows G R C ∧
        ((nb G C r).filter fun c => (nb G R c).card = 1).Nonempty := mem_filter.mp hr.1
    have hd : (nb G C r).card = 1 := (mem_filter.mp hr'.1).2
    let c := (nb G C r).min' (hn r (mem_filter.mp hr'.1).1)
    have hc : c ∈ nb G C r := min'_mem _ _
    have hu := unique_nb hd hc
    have hd' : (nb G R c).card = 1 :=
      hr'.2.elim fun b hb =>
        have hbc : b = c := mem_singleton.mp (hu ▸ (mem_filter.mp hb).1)
        hbc ▸ (mem_filter.mp hb).2
    have hm : r ∈ nb G R c := mem_filter.mpr
      ⟨(mem_filter.mp hr'.1).1, hs _ _ (mem_filter.mp hc).2⟩
    .step (.force true r c) (.single hz hr hu (unique_nb hd' hm))
  else if hl : (leafRows G R C).Nonempty then
    let r := (leafRows G R C).min' hl
    have hr : First (leafRows G R C) r := first_min hl
    let c := (nb G C r).min' (hn r (mem_filter.mp hr.1).1)
    have hc : c ∈ nb G C r := min'_mem _ _
    .step (.force false r c) (.force hz h₁ hr (unique_nb (mem_filter.mp hr.1).2 hc))
  else if hm : (leafCols G R C).Nonempty then
    let c := (leafCols G R C).min' hm
    have hc : First (leafCols G R C) c := first_min hm
    have hd : (nb G R c).card = 1 := (mem_filter.mp hc.1).2
    have he : (nb G R c).Nonempty := card_pos.mp (by omega)
    let r := (nb G R c).min' he
    have hr : r ∈ nb G R c := min'_mem _ _
    have hcr : c ∈ nb G C r := mem_filter.mpr
      ⟨(mem_filter.mp hc.1).1, hs _ _ (mem_filter.mp hr).2⟩
    have h₂ := row_degree hn hl (mem_filter.mp hr).1
    have hb : ((nb G C r).erase c).Nonempty :=
      card_pos.mp ((card_erase_of_mem hcr).symm ▸ (show 0 < (nb G C r).card - 1 by omega))
    .step (.move c r (((nb G C r).erase c).min' hb))
      (.move hz h₁ hl hc (unique_nb hd hr) (first_min hb))
  else
    .stop ⟨fun _ hr => row_degree hn hl hr, fun _ hc => col_degree hz hm hc⟩

/-- Replay starts at (R,C). Each action uniquely determines the next pair of sets. -/
inductive Run (G : V → V → Prop) [DecidableRel G] :
    Finset V → Finset V → List (Action V) → Finset V → Finset V → Prop where
  | done {R C : Finset V} (hd : Dense G R C) : Run G R C [] R C
  | cons {R C R' C' : Finset V} {p : List (Action V)} {a : Action V}
      (hp : Priority G R C a) (hl : Legal G R C a)
      (tail : Run G (a.rows G R) (C.erase a.col) p R' C') : Run G R C (a :: p) R' C'

structure Plan (G : V → V → Prop) [DecidableRel G] (R C : Finset V) where
  steps : List (Action V)
  rows : Finset V
  cols : Finset V
  valid : Run G R C steps rows cols

/-- The recursion clock is the number of remaining columns. -/
def plan (G : V → V → Prop) [DecidableRel G] (hs : ∀ i j, G i j → G j i)
    (R C : Finset V) (hn : Live G R C) : Plan G R C :=
  match choose G hs R C hn with
  | .stop hd => ⟨[], R, C, .done hd⟩
  | .step a hp =>
      let hl := hp.legal hs
      let t := plan G hs (a.rows G R) (C.erase a.col) (hl.live hn)
      ⟨a :: t.steps, t.rows, t.cols, .cons hp hl t.valid⟩
termination_by C.card
decreasing_by exact card_erase_lt_of_mem hl.mem

def charge : List (Action V) → ℕ
  | [] => 0
  | a :: p => a.units + charge p

def forward (k : ℕ) (x : V → ℕ) : List (Action V) → V → ℕ
  | [] => x
  | a :: p => forward k (a.send k x) p

def recover (k : ℕ) (z : V → ℕ) : List (Action V) → V → ℕ
  | [] => z
  | a :: p => a.back k (recover k z p)

variable {p : List (Action V)} {R' C' : Finset V}

theorem Run.dense (h : Run G R C p R' C') : Dense G R' C' := by
  induction h with
  | done hd => exact hd
  | cons _ _ _ ih => exact ih

theorem Run.length (h : Run G R C p R' C') : p.length + C'.card = C.card := by
  induction h with
  | done _ => simp
  | cons _ hl _ ih =>
    have he := card_erase_of_mem hl.mem
    have hp := card_pos.mpr (show Finset.Nonempty _ from ⟨_, hl.mem⟩)
    simp only [List.length_cons]
    omega

theorem Run.send (h : Run G R C p R' C') (hx : Good G R C k x) :
    Good G R' C' k (forward k x p) ∧
    charge p * k + (∑ i ∈ C', forward k x p i) ≤ ∑ i ∈ C, x i := by
  induction h generalizing x with
  | done _ => simpa [forward, charge] using hx
  | cons hp hl ht ih =>
    obtain ⟨hm, he⟩ := hl.forward hx
    obtain ⟨hg, hw⟩ := ih hm
    refine ⟨hg, ?_⟩
    simp only [forward, charge, Nat.add_mul]
    omega

theorem Run.restore (h : Run G R C p R' C') {z : V → ℕ} (hz : Good G R' C' k z) :
    Good G R C k (recover k z p) ∧
    (∑ i ∈ C, recover k z p i) = charge p * k + ∑ i ∈ C', z i := by
  induction h with
  | done _ => simpa [recover, charge] using hz
  | cons hp hl ht ih =>
    obtain ⟨hm, he⟩ := ih hz
    obtain ⟨hg, hw⟩ := hl.backward hm
    refine ⟨hg, ?_⟩
    simp only [recover, charge, Nat.add_mul]
    omega

theorem Run.liftOpt (h : Run G R C p R' C') {w : ℕ} (hopt : Opt G R' C' k w) :
    Opt G R C k (charge p * k + w) :=
  ⟨hopt.1.elim fun z hz =>
    let hb := h.restore hz.1
    ⟨recover k z p, hb.1, hb.2.trans (congrArg (charge p * k + ·) hz.2)⟩,
   fun _ hx =>
    let hf := h.send hx
    (Nat.add_le_add_left (hopt.2 _ hf.1) _).trans hf.2⟩

variable {R'' C'' : Finset V} {q : List (Action V)} {a' : Action V}

theorem First.unique {S : Finset V} {r s : V} (h : First S r) (h' : First S s) : r = s :=
  le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)

omit [LinearOrder V] in
theorem nb_unique {r s c d : V} (he : r = s)
    (hc : nb G C r = {c}) (hd : nb G C s = {d}) : c = d :=
  have hc' : nb G C s = {c} := he ▸ hc
  mem_singleton.mp (hd ▸ mem_nb_singleton hc')

/-- The rule table itself is unambiguous, independently of the implementation of choose. -/
theorem Priority.unique (h : Priority G R C a) (h' : Priority G R C a') : a = a' :=
  match h, h' with
  | .idle hf, .idle hf' => congrArg Action.idle (hf.unique hf')
  | .idle hf, .single hz .. | .idle hf, .force hz .. | .idle hf, .move hz .. =>
      (hz ⟨_, hf.1⟩).elim
  | .single hz .., .idle hf | .force hz .., .idle hf | .move hz .., .idle hf =>
      (hz ⟨_, hf.1⟩).elim
  | .single _ hr hu _, .single _ hr' hu' _ =>
      congrArg₂ (Action.force true) (hr.unique hr') (nb_unique (hr.unique hr') hu hu')
  | .single _ hr .., .force _ hs .. | .single _ hr .., .move _ hs .. =>
      (hs ⟨_, hr.1⟩).elim
  | .force _ hs .., .single _ hr .. | .move _ hs .., .single _ hr .. =>
      (hs ⟨_, hr.1⟩).elim
  | .force _ _ hr hu, .force _ _ hr' hu' =>
      congrArg₂ (Action.force false) (hr.unique hr') (nb_unique (hr.unique hr') hu hu')
  | .force _ _ hr _, .move _ _ hl .. | .move _ _ hl .., .force _ _ hr _ =>
      (hl ⟨_, hr.1⟩).elim
  | .move _ _ _ hc hu hb, .move _ _ _ hc' hu' hb' =>
      let ec := hc.unique hc'
      let er := nb_unique ec hu hu'
      have eb := hb.unique (ec.symm ▸ er.symm ▸ hb')
      by rw [ec, er, eb]

theorem Priority.not_dense (h : Priority G R C a) (hd : Dense G R C) : False :=
  match h with
  | .idle hc =>
      let hm := mem_filter.mp hc.1
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hd.2 _ hm.1))) hm.2
  | .single _ hr _ _ =>
      let hm := mem_filter.mp (mem_filter.mp hr.1).1
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (hd.1 _ hm.1))) hm.2
  | .force _ _ hr _ =>
      let hm := mem_filter.mp hr.1
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (hd.1 _ hm.1))) hm.2
  | .move _ _ _ hc _ _ =>
      let hm := mem_filter.mp hc.1
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (hd.2 _ hm.1))) hm.2

theorem Run.unique (h : Run G R C p R' C') (h' : Run G R C q R'' C'') :
    p = q ∧ R' = R'' ∧ C' = C'' := by
  induction h generalizing q R'' C'' with
  | done hd =>
      cases h' with
      | done _ => exact ⟨rfl, rfl, rfl⟩
      | cons hp _ _ => exact (hp.not_dense hd).elim
  | cons hp _ _ ih =>
      cases h' with
      | done hd => exact (hp.not_dense hd).elim
      | cons hp' _ ht' =>
          obtain rfl := hp.unique hp'
          exact ⟨congrArg (_ :: ·) (ih ht').1, (ih ht').2⟩

/-- One copy of each initial column, either erased once or retained at the end. -/
theorem Run.account (h : Run G R C p R' C') (c : V) :
    (p.map Action.col).count c + (if c ∈ C' then 1 else 0) = if c ∈ C then 1 else 0 := by
  induction h with
  | done _ => simp
  | @cons R C R' C' p a _ hl _ ih =>
      by_cases he : c = a.col
      · subst c
        simp only [List.map_cons, List.count_cons, beq_self_eq_true, if_true,
          notMem_erase, if_false, hl.mem] at ih ⊢
        omega
      · simpa [List.count_cons, he, Ne.symm he] using ih

theorem Run.erased (h : Run G R C p R' C') (ha : a ∈ p) : a.col ∈ C := by
  induction h with
  | done _ => exact (List.not_mem_nil ha).elim
  | cons _ hl _ ih =>
      exact (List.mem_cons.mp ha).elim (fun e => e.symm ▸ hl.mem)
        (fun ht => (mem_erase.mp (ih ht)).2)

theorem Run.retained (h : Run G R C p R' C') {c : V} (hc : c ∈ C') : c ∈ C := by
  induction h with
  | done _ => exact hc
  | cons _ _ _ ih => exact (mem_erase.mp (ih hc)).2

theorem Run.restore_retained (h : Run G R C p R' C') {c : V} (hc : c ∈ C')
    (k : ℕ) (z : V → ℕ) : recover k z p c = z c := by
  induction h with
  | done _ => rfl
  | cons _ _ ht ih =>
      exact Eq.trans (if_neg (mem_erase.mp (ht.retained hc)).1) (ih hc)

theorem Run.restore_erased (h : Run G R C p R' C') (ha : a ∈ p)
    (k : ℕ) (z : V → ℕ) : recover k z p a.col = a.units*k := by
  induction h with
  | done _ => exact (List.not_mem_nil ha).elim
  | cons _ _ ht ih =>
      rcases List.mem_cons.mp ha with rfl | hm
      · exact if_pos rfl
      · exact Eq.trans (if_neg (mem_erase.mp (ht.erased hm)).1) (ih hm)

theorem Run.opt_iff (h : Run G R C p R' C') (k w : ℕ) :
    Opt G R C k (charge p * k + w) ↔ Opt G R' C' k w :=
  ⟨fun ho =>
    have lower : ∀ z, Good G R' C' k z → w ≤ ∑ i ∈ C', z i := fun _ hz =>
      let hb := h.restore hz
      Nat.le_of_add_le_add_left ((ho.2 _ hb.1).trans hb.2.le)
    ⟨ho.1.elim fun x hx =>
      let hf := h.send hx.1
      ⟨forward k x p, hf.1, le_antisymm
        (Nat.le_of_add_le_add_left (hf.2.trans hx.2.le)) (lower _ hf.1)⟩, lower⟩,
   h.liftOpt⟩

/-- Under symmetry the deletion of the rows incident with an isolated edge
deletes precisely its single row. -/
theorem Priority.single_deleted {r c : V} (hp : Priority G R C (.force true r c))
    (hs : ∀ i j, G i j → G j i) :
    (Action.force true r c).rows G R = R.erase r :=
  match hp with
  | .single _ _ _ hu =>
      Finset.ext fun u =>
        ⟨fun hm =>
          have hu' : u ∈ R ∧ ¬G u c := mem_filter.mp hm
          mem_erase.mpr ⟨fun h => hu'.2 (h.symm ▸ hs _ _ (mem_filter.mp
            (mem_nb_singleton hu)).2), hu'.1⟩,
         fun hm => mem_filter.mpr ⟨(mem_erase.mp hm).2, fun hg =>
           (mem_erase.mp hm).1 (mem_singleton.mp (hu ▸
             (show u ∈ nb G R c from mem_filter.mpr ⟨(mem_erase.mp hm).2, hs _ _ hg⟩)))⟩⟩

/-- Every suffix of a completed run also starts with no empty row. -/
theorem Run.live (h : Run G R C p R' C') : Live G R C :=
  have hterm : Live G R' C' := fun r hr =>
    card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (h.dense.1 r hr))
  have hg := (h.restore (all_ones hterm)).1
  fun _ hr => Classical.byContradiction fun he =>
    reject_empty hr he (by decide : 0 < 1) hg

def emptyRows (G : V → V → Prop) [DecidableRel G] (R C : Finset V) :=
  R.filter fun r => (nb G C r).card = 0

inductive Outcome (G : V → V → Prop) [DecidableRel G] (R C : Finset V) where
  | reject (r : V) (hr : First (emptyRows G R C) r)
      (bad : ∀ k : ℕ, 0 < k → ∀ x, ¬ Good G R C k x)
  | success (cert : Plan G R C)

/-- Total preprocessing, with the first isolated row taking priority over all steps. -/
def start (G : V → V → Prop) [DecidableRel G] (hs : ∀ i j, G i j → G j i)
    (R C : Finset V) : Outcome G R C :=
  if he : (emptyRows G R C).Nonempty then
    let r := (emptyRows G R C).min' he
    have hr : First (emptyRows G R C) r := first_min he
    have hm : r ∈ R ∧ (nb G C r).card = 0 := mem_filter.mp hr.1
    .reject r hr fun _ hk _ hx =>
      reject_empty hm.1 (fun hp => (card_pos.mpr hp).ne' hm.2) hk hx
  else
    have hn : Live G R C := fun r hr => card_pos.mp (Nat.pos_of_ne_zero fun hz =>
      he ⟨r, mem_filter.mpr ⟨hr, hz⟩⟩)
    .success (plan G hs R C hn)

theorem start_live (hs : ∀ i j, G i j → G j i) (hn : Live G R C) :
    start G hs R C = .success (plan G hs R C hn) :=
  have he : ¬ (emptyRows G R C).Nonempty := fun hh =>
    hh.elim fun r hr =>
      have hm : r ∈ R ∧ (nb G C r).card = 0 := mem_filter.mp hr
      (card_pos.mpr (hn r hm.1)).ne' hm.2
  by simp only [start, dif_neg he]

omit [LinearOrder V] in
theorem Action.rows_subset (G : V → V → Prop) [DecidableRel G] (R : Finset V) (a : Action V) :
    a.rows G R ⊆ R :=
  match a with
  | .force .. => filter_subset _ _
  | .idle .. | .move .. => Finset.Subset.refl _

theorem Run.subsets (h : Run G R C p R' C') : R' ⊆ R ∧ C' ⊆ C := by
  induction h with
  | done _ => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  | cons _ _ _ ih =>
      exact ⟨ih.1.trans (Action.rows_subset _ _ _), ih.2.trans (erase_subset _ _)⟩

/-- Rows incident with the erased column or with its receiver. -/
def Action.affected (G : V → V → Prop) [DecidableRel G] (R : Finset V) (a : Action V) :=
  match a with
  | .move c _ b => nb G R c ∪ nb G R b
  | .idle c | .force _ _ c => nb G R c

theorem Action.untouched (hs : ∀ i j, G i j → G j i) {r : V} (hr : r ∈ R)
    (hn : r ∉ a.affected G R) (C : Finset V) (k : ℕ) (x : V → ℕ) :
    r ∈ a.rows G R ∧ nb G (C.erase a.col) r = nb G C r ∧
    ∀ i ∈ nb G C r, a.send k x i = x i :=
  match a with
  | .idle _ =>
      ⟨hr, nb_unchanged fun hg => hn (mem_filter.mpr ⟨hr, hs _ _ hg⟩), fun _ _ => rfl⟩
  | .force _ _ c =>
      have h : ¬ G r c := fun hg => hn (mem_filter.mpr ⟨hr, hs _ _ hg⟩)
      ⟨mem_filter.mpr ⟨hr, h⟩, nb_unchanged h, fun _ _ => rfl⟩
  | .move c _ b =>
      have h : ¬ G r c := fun hg => hn (mem_union_left _ (mem_filter.mpr ⟨hr, hs _ _ hg⟩))
      have h' : ¬ G r b := fun hg => hn (mem_union_right _ (mem_filter.mpr ⟨hr, hs _ _ hg⟩))
      ⟨hr, nb_unchanged h, fun i hi => if_neg (fun he : i = b => h' (he ▸ (mem_filter.mp hi).2))⟩

/-- Actual total savings, which may depend on the input even though the plan does not. -/
def saved (k : ℕ) (x : V → ℕ) : List (Action V) → ℕ
  | [] => 0
  | a :: p => a.save k x + saved k (a.send k x) p

theorem Run.exact_cost (h : Run G R C p R' C') {k : ℕ} {x : V → ℕ} (hx : Good G R C k x) :
    charge p * k + (∑ i ∈ C', forward k x p i) + saved k x p = ∑ i ∈ C, x i := by
  induction h generalizing x with
  | done _ => simp [charge, forward, saved]
  | cons _ hl _ ih =>
    obtain ⟨hm, he⟩ := hl.forward hx
    have hw := ih hm
    simp only [forward, charge, saved, Nat.add_mul]
    omega

end Elim

/-- The graph and its fixed order determine one reduction for all positive k. -/
theorem reduce {V : Type} [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (hs : ∀ a b, G a b → G b a) (R C : Finset V)
    (hn : ∀ r ∈ R, (nb G C r).Nonempty) :
    ∃ R' C' : Finset V, ∃ t : ℕ, Dense G R' C' ∧
      ∀ k w : ℕ, 0 < k → Opt G R' C' k w → Opt G R C k (t*k+w) :=
  let cert := Elim.plan G hs R C hn
  ⟨cert.rows, cert.cols, Elim.charge cert.steps, cert.valid.dense,
    fun _ _ _ hopt => cert.valid.liftOpt hopt⟩

end Uni61
