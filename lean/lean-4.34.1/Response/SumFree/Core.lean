import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The random sum-free process

* `Legal`, `transition`, `run` and `maximal_probability` give the finite process.
* `remaining_eq_sum` reduces continuation size to one-root probabilities.
* `schedule_bound` handles queries stopped at a pre-state failure.
* `Bennett` is the conjecture. `bennett_of_tracking` is a conditional implication.
* `d2_drift` and `d3_drift` retain both birth failures and common deletions.
* `affine_assignments` and `trace_exponent_loss` support the moment estimates.

The importing module Response.SumFree proves Bennett in the theorem Response.SumFree.bennett.
-/

namespace Response.SumFree

open Finset Filter
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def Legal (s : Finset G) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a + b ∉ s

open scoped Classical in
def available (s : Finset G) : Finset G :=
  univ.filter (fun x => x ∉ s ∧ Legal (insert x s))

@[simp] theorem mem_available {s : Finset G} {x : G} :
    x ∈ available s ↔ x ∉ s ∧ Legal (insert x s) := by
  simp [available]

omit [Fintype G] [DecidableEq G] in
theorem legal_mono {s t : Finset G} (h : s ⊆ t) (ht : Legal t) : Legal s :=
  fun a ha b hb hc => ht a (h ha) b (h hb) (h hc)

theorem available_anti {s t : Finset G} (h : s ⊆ t) : available t ⊆ available s := by
  intro x hx
  obtain ⟨hx, hl⟩ := mem_available.mp hx
  exact mem_available.mpr ⟨fun hs => hx (h hs), legal_mono (insert_subset_insert x h) hl⟩

def Conflict (s : Finset G) (x y : G) : Prop :=
  x + y ∈ s ∨ x - y ∈ s ∨ y - x ∈ s ∨ x + x = y ∨ y + y = x

theorem pair_iff {s : Finset G} {x y : G} (hx : x ∈ available s)
    (hy : y ∈ available s) :
    Legal (insert y (insert x s)) ↔ ¬ Conflict s x y := by
  obtain ⟨_, lx⟩ := mem_available.mp hx
  obtain ⟨_, ly⟩ := mem_available.mp hy
  constructor
  · intro h c
    have X : x ∈ insert y (insert x s) := by simp
    have Y : y ∈ insert y (insert x s) := by simp
    rcases c with a | a | a | a | a
    · exact h x X y Y (by simp [a])
    · exact h (x-y) (by simp [a]) y Y (by simp)
    · exact h (y-x) (by simp [a]) x X (by simp)
    · exact h x X x X (by rwa [a])
    · exact h y Y y Y (by rwa [a])
  · intro c a ha b hb hab
    simp only [mem_insert] at ha hb hab
    simp only [Legal, mem_insert] at lx ly
    unfold Conflict at c
    have h1 : ∀ u ∈ s, x + u ≠ y := by
      intro u hu e
      exact c (.inr (.inr (.inl (by rwa [← e, add_sub_cancel_left]))))
    have h2 : ∀ u ∈ s, y + u ≠ x := by
      intro u hu e
      exact c (.inr (.inl (by rwa [← e, add_sub_cancel_left])))
    grind [add_comm]

theorem transition {s : Finset G} {x : G} (hx : x ∈ available s) (y : G) :
    y ∈ available (insert x s) ↔ y ∈ available s ∧ y ≠ x ∧ ¬ Conflict s x y := by
  constructor
  · intro h
    have hy := available_anti (subset_insert x s) h
    obtain ⟨hne, hl⟩ := mem_available.mp h
    exact ⟨hy, fun he => hne (by simp [he]), (pair_iff hx hy).mp hl⟩
  · rintro ⟨hy, hne, hc⟩
    exact mem_available.mpr ⟨by simpa [hne] using (mem_available.mp hy).1, (pair_iff hx hy).mpr hc⟩

/-- Conditional expectation for one step, with the terminal state absorbing. -/
def step (s : Finset G) (f : Finset G → ℝ) : ℝ :=
  if available s = ∅ then f s
  else (∑ x ∈ available s, f (insert x s)) / (available s).card

def run (f : Finset G → ℝ) : ℕ → Finset G → ℝ
  | 0, s => f s
  | k+1, s => step s (run f k)

theorem step_const (s : Finset G) (c : ℝ) : step s (fun _ => c) = c := by
  unfold step
  split
  · rfl
  · rename_i h
    have hc : ((available s).card : ℝ) ≠ 0 := by
      exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)
    simp [mul_div_cancel_left₀ _ hc]

theorem average_congr {s : Finset G} (h : available s ≠ ∅)
    {f g : Finset G → ℝ} (he : ∀ x ∈ available s, f (insert x s) = g (insert x s)) :
    step s f = step s g := by
  simp only [step, h, ↓reduceIte, sum_congr rfl he]

theorem run_maximal (f : Finset G → ℝ) (c : ℝ)
    (hf : ∀ t, Legal t → available t = ∅ → f t = c)
    (k : ℕ) (s : Finset G) (hs : Legal s) (hk : Fintype.card G ≤ s.card + k) :
    run f k s = c := by
  induction k generalizing s with
  | zero =>
    rw [run]
    apply hf s hs
    by_contra hn
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
    have h := card_le_univ (insert x s)
    rw [card_insert_of_notMem (mem_available.mp hx).1] at h
    omega
  | succ k ih =>
    rw [run]
    by_cases h : available s = ∅
    · have ht : ∀ j, run f j s = f s := by
        intro j
        induction j with
        | zero => rfl
        | succ j hj => simp [run, step, h, hj]
      simp [step, h, ht, hf s hs h]
    · refine (average_congr (g := fun _ => c) h ?_).trans (step_const s c)
      intro x hx
      apply ih _ (mem_available.mp hx).2
      rw [card_insert_of_notMem (mem_available.mp hx).1]
      omega

def terminalProb (s : Finset G) (p : Finset G → Prop) : ℝ := by
  classical
  exact run (fun t => if p t then 1 else 0) (Fintype.card G) s

theorem maximal_probability (s : Finset G) (hs : Legal s) :
    terminalProb s (fun t => Legal t ∧ available t = ∅) = 1 := by
  apply run_maximal _ _ _ _ s hs (by omega)
  intro t ht he
  simp [ht, he]

open scoped Classical in
def neighbors (s : Finset G) (x : G) : Finset G :=
  (available s).filter (fun y => y ≠ x ∧ Conflict s x y)

theorem removed {s : Finset G} {x : G} (hx : x ∈ available s) :
    (available (insert x s)).card + 1 + (neighbors s x).card = (available s).card := by
  classical
  have h : available (insert x s) = (available s).erase x \ neighbors s x := by
    ext y
    rw [transition hx]
    rw [Finset.mem_sdiff, Finset.mem_erase, neighbors, Finset.mem_filter]
    tauto
  have hsub : neighbors s x ⊆ (available s).erase x := by
    intro y hy
    obtain ⟨hy, hne, _⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨hne, hy⟩
  rw [h, add_right_comm, card_sdiff_add_card_eq_card hsub, card_erase_add_one hx]

theorem drift {s : Finset G} (h : available s ≠ ∅) :
    step s (fun t => ((available t).card : ℝ) - (available s).card) =
      -1 - (∑ x ∈ available s, ((neighbors s x).card : ℝ)) / (available s).card := by
  have hc : ((available s).card : ℝ) ≠ 0 := by
    exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)
  have hd : ∀ x ∈ available s,
      ((available (insert x s)).card : ℝ) - (available s).card =
        -1 - ((neighbors s x).card : ℝ) := by
    intro x hx
    have he : ((available (insert x s)).card : ℝ) + 1 + (neighbors s x).card =
        (available s).card := by exact_mod_cast removed hx
    linarith
  simp only [step, h, ↓reduceIte, sum_congr rfl hd, sum_sub_distrib, sum_const,
    nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hc]

theorem run_mono {f g : Finset G → ℝ} (h : ∀ s, f s ≤ g s) (k : ℕ) (s : Finset G) :
    run f k s ≤ run g k s := by
  induction k generalizing s with
  | zero => exact h s
  | succ k ih =>
    simp only [run, step]
    split
    · exact ih s
    · exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => ih _) (by positivity)

theorem run_linear (f g : Finset G → ℝ) (a : ℝ) (k : ℕ) (s : Finset G) :
    run (fun t => f t + a * g t) k s = run f k s + a * run g k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [run, step, ih, sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]
    split <;> rfl

theorem split_run (f : Finset G → ℝ) (j k : ℕ) (s : Finset G) :
    run f (j + k) s = run (run f k) j s := by
  induction j generalizing s with
  | zero => simp [run]
  | succ j ih => simp only [Nat.succ_add, run, funext ih]

theorem run_const (a : ℝ) (k : ℕ) (s : Finset G) :
    run (fun _ => a) k s = a := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [run, funext ih, step_const]

theorem run_mono_above {f g : Finset G → ℝ} (j : ℕ)
    (h : ∀ t, j ≤ t.card → f t ≤ g t) (k : ℕ) (s : Finset G) (hs : j ≤ s.card) :
    run f k s ≤ run g k s := by
  induction k generalizing s with
  | zero => exact h s hs
  | succ k ih =>
    simp only [run, step]
    split
    · exact ih s hs
    · apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro x hx
      apply ih
      exact hs.trans (card_le_card (subset_insert x s))

open scoped Classical in
def indicator (p : Finset G → Prop) (s : Finset G) : ℝ := if p s then 1 else 0

def remaining (k : ℕ) (s : Finset G) : ℝ :=
  run (fun t => (t.card : ℝ) - s.card) k s

theorem remaining_nonneg (k : ℕ) (s : Finset G) : 0 ≤ remaining k s := by
  unfold remaining
  rw [← run_const 0 k s]
  refine run_mono_above s.card ?_ k s le_rfl
  intro t ht
  exact sub_nonneg.mpr (by exact_mod_cast ht)

theorem markov_after (k : ℕ) (s : Finset G) (scale c ε : ℝ)
    (ha : 0 < scale) (he : 0 < ε) (hs : |(s.card : ℝ) / scale - c| ≤ ε / 2) :
    run (indicator (fun t => |(t.card : ℝ) / scale - c| ≥ ε)) k s ≤
      (2 / (ε * scale)) * remaining k s := by
  have hzero := run_const (G := G) 0 k s
  unfold remaining
  rw [← zero_add (2 / (ε * scale) * _), ← hzero, ← run_linear]
  apply run_mono_above s.card _ _ _ le_rfl
  intro t ht
  have hst : (s.card : ℝ) ≤ t.card := by exact_mod_cast ht
  unfold indicator
  split
  · rename_i h
    have hm := div_le_div_of_nonneg_right hst ha.le
    have hgap : ε / 2 ≤ (t.card : ℝ) / scale - s.card / scale := by
      rw [abs_le] at hs
      rcases le_abs.mp h with hp | hn <;> linarith
    rw [← sub_div, le_div_iff₀ ha] at hgap
    rw [zero_add, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < ε * scale)]
    linarith
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hst))

/-- A bad prefix costs only its probability. The conditional expectation is used
    exclusively inside the good event, even when the residual set is large. -/
theorem endpoint_bound (s : Finset G) (j : ℕ) (hj : j ≤ Fintype.card G)
    (good : Finset G → Prop) (scale c ε : ℝ)
    (ha : 0 < scale) (he : 0 < ε)
    (hg : ∀ t, good t → |(t.card : ℝ) / scale - c| ≤ ε / 2) :
    terminalProb s (fun t => |(t.card : ℝ) / scale - c| ≥ ε) ≤
      run (indicator (fun t => ¬ good t)) j s +
      (2 / (ε * scale)) * run (fun t => indicator good t * remaining (Fintype.card G - j) t) j s := by
  classical
  change run (indicator _) (Fintype.card G) s ≤ _
  conv_lhs => arg 2; rw [← Nat.add_sub_of_le hj]
  rw [split_run, ← run_linear]
  apply run_mono
  intro t
  by_cases ht : good t
  · simpa [indicator, ht] using markov_after (Fintype.card G - j) t scale c ε ha he (hg t ht)
  · have hc : ∀ u : Finset G,
        indicator (fun v => |(v.card : ℝ) / scale - c| ≥ ε) u ≤ 1 := by
      intro u
      unfold indicator
      split <;> norm_num
    simpa [indicator, ht, run_const] using run_mono hc (Fintype.card G - j) t

theorem run_sum {ι : Type*} (a : Finset ι) (f : ι → Finset G → ℝ)
    (k : ℕ) (s : Finset G) :
    run (fun t => ∑ x ∈ a, f x t) k s = ∑ x ∈ a, run (f x) k s := by
  classical
  induction a using Finset.induction_on with
  | empty => simp [run_const]
  | @insert x a hx ih =>
    have h := run_linear (f x) (fun t => ∑ y ∈ a, f y t) 1 k s
    simpa [hx, ih] using h

theorem run_on_descendants {f g : Finset G → ℝ} (s : Finset G)
    (h : ∀ t, s ⊆ t → Legal t → f t = g t) (hs : Legal s) (k : ℕ) :
    run f k s = run g k s := by
  induction k generalizing s with
  | zero => exact h s (by rfl) hs
  | succ k ih =>
    rw [run, run]
    by_cases he : available s = ∅
    · simpa [step, he] using ih s h hs
    · apply average_congr he
      intro x hx
      exact ih _ (fun t ht => h t ((subset_insert x s).trans ht)) (mem_available.mp hx).2

/-- Reduction to one uniformly sampled root. The sum is also valid if no root remains. -/
theorem remaining_eq_sum (s : Finset G) (hs : Legal s) (k : ℕ) :
    remaining k s = ∑ x ∈ available s, run (indicator (fun t => x ∈ t)) k s := by
  classical
  rw [← run_sum (available s) (fun x => indicator (fun t => x ∈ t))]
  apply run_on_descendants s _ hs
  intro t hst ht
  have h : (available s).filter (fun x => x ∈ t) = t \ s := by
    ext x
    rw [mem_filter, Finset.mem_sdiff, mem_available]
    exact ⟨fun ⟨⟨hn,_⟩,hx⟩ => ⟨hx, hn⟩, fun ⟨hx,hn⟩ =>
      ⟨⟨hn,legal_mono (insert_subset hx hst) ht⟩,hx⟩⟩
  have hi : ∀ x : G, indicator (fun u => x ∈ u) t = if x ∈ t then 1 else 0 := by
    intro x
    by_cases hx : x ∈ t <;> simp [indicator, hx]
  simp only [hi]
  rw [← sum_filter (fun x => x ∈ t) (fun _ => (1 : ℝ)), h, sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset hst,
    Nat.cast_sub (card_le_card hst)]

theorem terminal_nonneg (s : Finset G) (p : Finset G → Prop) :
    0 ≤ terminalProb s p := by
  classical
  change 0 ≤ run (indicator p) _ s
  rw [← run_const 0 (Fintype.card G) s]
  apply run_mono
  intro t
  unfold indicator
  split <;> norm_num

omit [Fintype G] [DecidableEq G] in
theorem opposite_conflict (s : Finset G) (x v : G) :
    (Conflict s x v ∨ Conflict s x (-v)) ↔
      (x - v ∈ s ∨ x + v ∈ s) ∨ v - x ∈ s ∨ -v - x ∈ s ∨
      x + x = v ∨ x + x = -v ∨ v + v = x ∨ -v + -v = x := by
  simp only [Conflict, sub_neg_eq_add, ← sub_eq_add_neg]
  tauto

open scoped Classical in
def danger (s F : Finset G) : Finset G :=
  (available s).filter (fun x => ∃ y ∈ F, y = x ∨ Conflict s x y)

theorem survive_iff {s F : Finset G} (hF : F ⊆ available s)
    {x : G} (hx : x ∈ available s) :
    F ⊆ available (insert x s) ↔ x ∉ danger s F := by
  classical
  rw [danger, mem_filter]
  constructor
  · rintro h ⟨_,y,hy,he⟩
    obtain ⟨_,hne,hc⟩ := (transition hx y).mp (h hy)
    exact he.elim hne hc
  · intro h y hy
    exact (transition hx y).mpr ⟨hF hy, fun e => h ⟨hx,y,hy,.inl e⟩,
      fun e => h ⟨hx,y,hy,.inr e⟩⟩

theorem one_step_survival {s F : Finset G} (hq : available s ≠ ∅)
    (hF : F ⊆ available s) :
    step s (indicator fun t => F ⊆ available t) =
      1 - (danger s F).card / ((available s).card : ℝ) := by
  classical
  have hsub : danger s F ⊆ available s := filter_subset _ _
  have hc : ((available s).card : ℝ) ≠ 0 := by
    exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hq)
  have hh : ∀ x ∈ available s,
      indicator (fun t => F ⊆ available t) (insert x s) =
      if x ∉ danger s F then (1 : ℝ) else 0 := by
    intro x hx
    simp [indicator, survive_iff hF hx]
  have hf : (available s).filter (fun x => x ∉ danger s F) = available s \ danger s F := by
    ext x
    rw [mem_filter, Finset.mem_sdiff]
  simp only [step, hq, ↓reduceIte, sum_congr rfl hh]
  rw [← sum_filter (fun x => x ∉ danger s F) (fun _ => (1 : ℝ)), hf, sum_const,
    nsmul_eq_mul, mul_one, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
    sub_div, div_self hc]

theorem prescribed_step {s : Finset G} {x : G} (hx : x ∈ available s)
    (p : Finset G → Prop) (hp : ∀ t, p t → x ∈ t) :
    step s (indicator p) ≤ 1 / ((available s).card : ℝ) := by
  have hq : available s ≠ ∅ := nonempty_iff_ne_empty.mp ⟨x,hx⟩
  have hx' := (mem_available.mp hx).1
  have hb : ∀ y ∈ available s, indicator p (insert y s) ≤ if y = x then (1 : ℝ) else 0 := by
    intro y _
    unfold indicator
    split
    · rename_i h
      have e : x = y := (mem_insert.mp (hp _ h)).resolve_right hx'
      simp [e]
    · split <;> norm_num
  simp only [step, hq, ↓reduceIte]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (sum_le_sum hb).trans_eq (by simp [hx])

/-- Each row of a query tests only the pre-state. A prescribed choice can be
    encoded by asking for an absent label here and a selected label next. -/
structure Query (G : Type*) where
  guard : ℕ → Finset G → Prop
  protect : ℕ → Finset G
  chosen : ℕ → Finset G

def Query.required (Q : Query G) (i : ℕ) (s : Finset G) : Prop :=
  Q.protect i ⊆ available s ∧ Q.chosen i ⊆ s

open scoped Classical in
def killed (Q : Query G) : ℕ → ℕ → Finset G → ℝ
  | 0, i, s => indicator (fun t => Q.required i t) s
  | k+1, i, s =>
    if Q.guard i s ∧ Q.required i s then
      step s (killed Q k (i+1))
    else 0

theorem killed_outside (Q : Query G) (k i : ℕ) (s : Finset G)
    (h : ¬ Q.required i s) : killed Q k i s = 0 := by
  cases k <;> simp [killed, indicator, h]

/-- A time-dependent comparison on legal pre-states. No restriction is placed
    on the guard at the final time. -/
theorem killed_bound (Q : Query G) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (h : ∀ i s, Q.guard i s → Q.required i s →
      step s (indicator fun t => Q.required (i+1) t) ≤ u i)
    (k i : ℕ) (s : Finset G) :
    killed Q k i s ≤ ∏ j ∈ range k, u (i+j) := by
  induction k generalizing i s with
  | zero =>
    simp only [killed, indicator, range_zero, prod_empty]
    split <;> norm_num
  | succ k ih =>
    let U := ∏ j ∈ range k, u (i+1+j)
    have hU : 0 ≤ U := prod_nonneg (fun _ _ => hu _)
    have he : (∏ j ∈ range (k+1), u (i+j)) = u i * U := by
      rw [prod_range_succ']
      simp only [U, Nat.add_zero, Nat.add_right_comm i 1, Nat.add_assoc, mul_comm]
    rw [he, killed]
    split
    · rename_i hs
      let f := indicator (fun t => Q.required (i+1) t)
      have he' : step s (fun t => f t * U) = step s f * U := by
        simp only [step, ← sum_mul]
        split
        · rfl
        · rw [div_mul_eq_mul_div]
      have hb : ∀ t, killed Q k (i+1) t ≤ f t * U := by
        intro t
        by_cases ht : Q.required (i+1) t
        · simpa [f, indicator, ht, U] using ih (i+1) t
        · simp [f, indicator, ht, killed_outside Q k (i+1) t ht]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i s hs.1 hs.2) hU)
      change step s _ ≤ step s f * U
      rw [← he']
      exact run_mono hb 1 s
    · exact mul_nonneg (hu _) hU

/-- At each step one can either protect labels with a lower bound on the
    conflict hazard, or prescribe one of the labels about to be chosen.
    Loss of the guard on the final transition is allowed. -/
theorem schedule_bound (Q : Query G) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (h : ∀ i s, Q.guard i s → Q.required i s →
      ((available s ≠ ∅ ∧ Q.protect (i+1) ⊆ available s ∧
        1 - (danger s (Q.protect (i+1))).card / ((available s).card : ℝ) ≤ u i) ∨
      (∃ x ∈ available s, x ∈ Q.chosen (i+1) ∧ 1 / ((available s).card : ℝ) ≤ u i)))
    (k i : ℕ) (s : Finset G) :
    killed Q k i s ≤ ∏ j ∈ range k, u (i+j) := by
  apply killed_bound Q u hu _ k i s
  intro l t hg hr
  rcases h l t hg hr with ⟨hq,hp,hb⟩ | ⟨x,hx,hc,hb⟩
  · rw [← one_step_survival hq hp] at hb
    refine le_trans ?_ hb
    have hm : ∀ w, indicator (fun z => Q.required (l+1) z) w ≤
        indicator (fun z => Q.protect (l+1) ⊆ available z) w := by
      intro w
      by_cases h' : Q.protect (l+1) ⊆ available w
      · simp only [indicator, Query.required, h', true_and, ↓reduceIte]
        split <;> norm_num
      · simp [indicator, Query.required, h']
    exact run_mono hm 1 t
  · exact (prescribed_step hx _ (fun _ hw => hw.2 hc)).trans hb

theorem fixed_query (F : Finset G) (k i : ℕ) (s : Finset G) :
    killed ⟨fun _ _ => True, fun _ => F, fun _ => ∅⟩ k i s =
      run (indicator fun t => F ⊆ available t) k s := by
  induction k generalizing i s with
  | zero => simp [killed, Query.required, run]
  | succ k ih =>
    simp only [killed, Query.required, empty_subset, and_true, true_and, run, funext (ih (i+1))]
    split
    · rfl
    · rename_i hh
      have zero : ∀ t : Finset G, s ⊆ t →
          run (indicator fun u => F ⊆ available u) k t = 0 := by
        intro t ht
        rw [← ih (i+1) t]
        apply killed_outside
        exact fun h => hh (h.1.trans (available_anti ht))
      unfold step
      split
      · exact (zero s (by rfl)).symm
      · simp [zero _ (subset_insert _ s)]

/-- Bennett's Conjecture 4, with n = k + 1 so the modulus is positive. -/
def Bennett : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun k : ℕ =>
      let n := k + 1
      terminalProb (∅ : Finset (ZMod (2 * n)))
        (fun s => |(s.card : ℝ) / Real.sqrt (n * Real.log n) - Real.sqrt (2 / 3)| ≥ ε))
      atTop (nhds 0)

abbrev Residues (k : ℕ) := ZMod (2 * (k + 1))

def normScale (k : ℕ) : ℝ :=
  Real.sqrt (((k + 1 : ℕ) : ℝ) * Real.log (k + 1 : ℕ))

/-- The two analytic estimates still needed for Bennett concern the probability
    of leaving the prefix bounds and the mean number of subsequent choices
    on good prefixes. No estimate on the mean on bad prefixes is needed. -/
theorem bennett_of_prefix_bounds (j : ℕ → ℕ)
    (good : ∀ k, Finset (Residues k) → Prop)
    (hj : ∀ᶠ k in atTop, j k ≤ Fintype.card (Residues k))
    (hsize : ∀ᶠ k in atTop, ∀ s, good k s → s.card = j k)
    (hlimit : Tendsto (fun k => (j k : ℝ) / normScale k) atTop (nhds (Real.sqrt (2 / 3))))
    (hbad : Tendsto (fun k => run (indicator (fun t => ¬ good k t)) (j k) ∅)
      atTop (nhds 0))
    (hextra : Tendsto (fun k => run (fun t => indicator (good k) t *
        remaining (Fintype.card (Residues k) - j k) t) (j k) ∅ / normScale k)
      atTop (nhds 0)) : Bennett := by
  intro ε he
  have hh := hbad.add (hextra.const_mul (2 / ε))
  rw [mul_zero, add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun k => terminal_nonneg _ _) ?_
  have hclose := (Metric.tendsto_nhds.mp hlimit) (ε / 2) (by positivity)
  filter_upwards [hj, hsize, hclose, eventually_gt_atTop 0] with k hk hs hc hk0
  rw [Real.dist_eq] at hc
  have hp : 0 < normScale k := by
    unfold normScale
    apply Real.sqrt_pos.mpr
    apply mul_pos (by positivity)
    apply Real.log_pos
    exact_mod_cast (show 1 < k + 1 by omega)
  have h := endpoint_bound ∅ (j k) hk (good k) (normScale k) (Real.sqrt (2/3)) ε hp he
    (fun t ht => by rw [hs t ht]; exact hc.le)
  exact h.trans_eq (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

open scoped Classical in
/-- Expected payoff restricted to a sequence of prefix guards. Guards may test
    all the statistics of the current state and the final state at time j. -/

def restricted (guard : ℕ → Finset G → Prop) (f : Finset G → ℝ) :
    ℕ → ℕ → Finset G → ℝ
  | 0, i, s => if guard i s then f s else 0
  | k+1, i, s => if guard i s then step s (restricted guard f k (i+1)) else 0

theorem restricted_linear (guard : ℕ → Finset G → Prop)
    (f g : Finset G → ℝ) (a : ℝ) (k i : ℕ) (s : Finset G) :
    restricted guard (fun t => f t + a * g t) k i s =
      restricted guard f k i s + a * restricted guard g k i s := by
  induction k generalizing i s with
  | zero => simp only [restricted]; split <;> ring
  | succ k ih =>
    simp only [restricted]
    split
    · simpa only [run, funext (ih (i+1))] using
        run_linear (restricted guard f k (i+1)) (restricted guard g k (i+1)) a 1 s
    · ring

theorem restricted_le (guard : ℕ → Finset G → Prop)
    (f g : Finset G → ℝ) (h : ∀ t, 0 ≤ g t) (k i : ℕ)
    (hf : ∀ t, guard (i+k) t → f t ≤ g t) (s : Finset G) :
    restricted guard f k i s ≤ run g k s := by
  induction k generalizing i s with
  | zero =>
    rw [restricted, run]
    split
    · exact hf s (by assumption)
    · exact h s
  | succ k ih =>
    rw [restricted]
    split
    · have hb := ih (i+1) (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hf)
      exact run_mono hb 1 s
    · exact (run_const 0 (k+1) s).symm.le.trans (run_mono h (k+1) s)

theorem guarded_endpoint_bound (s : Finset G) (j : ℕ) (hj : j ≤ Fintype.card G)
    (guard : ℕ → Finset G → Prop) (scale c ε : ℝ)
    (ha : 0 < scale) (he : 0 < ε)
    (hg : ∀ t, guard j t → |(t.card : ℝ) / scale - c| ≤ ε / 2) :
    terminalProb s (fun t => |(t.card : ℝ) / scale - c| ≥ ε) ≤
      (1 - restricted guard (fun _ => 1) j 0 s) +
      (2 / (ε * scale)) * restricted guard (remaining (Fintype.card G - j)) j 0 s := by
  let p := indicator (G := G) (fun t => |(t.card : ℝ) / scale - c| ≥ ε)
  let k := Fintype.card G - j
  have hp : ∀ t, run p k t ≤ 1 := by
    intro t
    rw [← run_const 1 k t]
    apply run_mono
    intro u
    unfold p indicator
    split <;> norm_num
  have h := restricted_le guard (fun t => 1 + -(2 / (ε * scale)) * remaining k t)
      (fun t => 1 + (-1) * run p k t) (fun t => by linarith [hp t]) j 0
      (fun t ht => by
        rw [Nat.zero_add] at ht
        have hh : run p k t ≤ 2 / (ε * scale) * remaining k t :=
          markov_after k t scale c ε ha he (hg t ht)
        linarith) s
  rw [restricted_linear (f := fun _ => 1) (g := remaining k),
    run_linear (f := fun _ => 1) (g := run p k), run_const] at h
  change run p (Fintype.card G) s ≤ _
  conv_lhs => arg 2; rw [← Nat.add_sub_of_le hj]
  rw [split_run]
  dsimp only [k] at h
  linarith

/-- The two analytic estimates still needed for Bennett concern the probability
    of leaving the prefix bounds and the mean number of subsequent choices
    on good prefixes. No estimate on the mean on bad prefixes is needed. -/
theorem bennett_of_guarded_bounds (j : ℕ → ℕ)
    (guard : ∀ k, ℕ → Finset (Residues k) → Prop)
    (hj : ∀ᶠ k in atTop, j k ≤ Fintype.card (Residues k))
    (hsize : ∀ᶠ k in atTop, ∀ s, guard k (j k) s → s.card = j k)
    (hlimit : Tendsto (fun k => (j k : ℝ) / normScale k) atTop (nhds (Real.sqrt (2 / 3))))
    (hbad : Tendsto (fun k => 1 - restricted (guard k) (fun _ => 1) (j k) 0 ∅)
      atTop (nhds 0))
    (hextra : Tendsto (fun k => restricted (guard k) (remaining (Fintype.card (Residues k) - j k)) (j k) 0 ∅ / normScale k)
      atTop (nhds 0)) : Bennett := by
  intro ε he
  have hh := hbad.add (hextra.const_mul (2 / ε))
  rw [mul_zero, add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun k => terminal_nonneg _ _) ?_
  have hclose := (Metric.tendsto_nhds.mp hlimit) (ε / 2) (by positivity)
  filter_upwards [hj, hsize, hclose, eventually_gt_atTop 0] with k hk hs hc hk0
  rw [Real.dist_eq] at hc
  have hp : 0 < normScale k := by
    unfold normScale
    apply Real.sqrt_pos.mpr
    apply mul_pos (by positivity)
    apply Real.log_pos
    exact_mod_cast (show 1 < k + 1 by omega)
  have h := guarded_endpoint_bound ∅ (j k) hk (guard k) (normScale k) (Real.sqrt (2/3)) ε hp he
    (fun t ht => by rw [hs t ht]; exact hc.le)
  exact h.trans_eq (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

def parameter (k : ℕ) : ℝ := (k+1 : ℕ)

def cutoffReal (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (4 * parameter k / 3 * (Real.log (2 * parameter k) / 2 - r k))

def cutoff (r : ℕ → ℝ) (k : ℕ) : ℕ := ⌊cutoffReal r k⌋₊

theorem cutoff_size (r : ℕ → ℝ) (k : ℕ) (hr : 0 ≤ r k) :
    cutoff r k ≤ Fintype.card (Residues k) := by
  unfold Residues
  rw [ZMod.card]
  apply Nat.floor_le_of_le
  have hp : 0 < parameter k := by unfold parameter; positivity
  have hc : ((2 * (k+1) : ℕ) : ℝ) = 2 * parameter k := by
    unfold parameter
    push_cast
    ring
  rw [hc]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h := Real.log_le_self (show 0 ≤ 2 * parameter k by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h hp.le, mul_nonneg hr hp.le]

theorem parameter_top : Tendsto parameter atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

theorem normScale_top : Tendsto normScale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (parameter_top.atTop_mul_atTop₀
    (Real.tendsto_log_atTop.comp parameter_top))

theorem cutoff_limit (r : ℕ → ℝ)
    (hr : Tendsto (fun k => r k / Real.log (parameter k)) atTop (nhds 0)) :
    Tendsto (fun k => (cutoff r k : ℝ) / normScale k) atTop (nhds (Real.sqrt (2/3))) := by
  have hh := (tendsto_const_nhds (x := Real.log 2)).div_atTop
    (Real.tendsto_log_atTop.comp parameter_top)
  have hx := (((hh.add_const 1).div_const 2).sub hr).const_mul (4/3)
  have hroot : Tendsto (fun k => cutoffReal r k / normScale k) atTop
      (nhds (Real.sqrt (2/3))) := by
    have ht := hx.sqrt
    rw [show (4:ℝ) / 3 * ((0 + 1) / 2 - 0) = 2 / 3 by norm_num] at ht
    apply ht.congr'
    filter_upwards [parameter_top.eventually (eventually_gt_atTop 1)] with k h
    have hpos := Real.log_pos h
    have hp : 0 < parameter k := by linarith
    change Real.sqrt (4/3 * ((Real.log 2 / Real.log (parameter k) + 1)/2 -
      r k / Real.log (parameter k))) =
      Real.sqrt (4 * parameter k / 3 * (Real.log (2 * parameter k) / 2 - r k)) /
        Real.sqrt (parameter k * Real.log (parameter k))
    rw [← Real.sqrt_div' _ (by positivity), Real.log_mul (by norm_num) hp.ne']
    congr 1
    field_simp

  have hl := hroot.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop normScale_top)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hroot ?_ ?_
  · filter_upwards [normScale_top.eventually (eventually_gt_atTop 0)] with k hk
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hk.le
    unfold cutoff
    linarith [Nat.lt_floor_add_one (cutoffReal r k)]
  · exact Eventually.of_forall fun k =>
      div_le_div_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

/-- The last guard enforces that the process made j choices. Intermediate
    guards are arbitrary predicates on the complete selected set. -/
def trackingGuard (r : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (k i : ℕ) (s : Finset (Residues k)) : Prop :=
  g k i s ∧ (i = cutoff r k → s.card = i)

/-- Application of the endpoint inequality to the exact cutoff from the paper.
    The probability of passing all guards and the restricted continuation
    estimate are the two remaining probabilistic hypotheses. -/
theorem bennett_of_tracking (r : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (hsmall : Tendsto (fun k => r k / Real.log (parameter k)) atTop (nhds 0))
    (hbad : Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅) atTop (nhds 0))
    (hextra : Tendsto (fun k => restricted (trackingGuard r g k)
        (remaining (Fintype.card (Residues k) - cutoff r k)) (cutoff r k) 0 ∅ /
        normScale k) atTop (nhds 0)) : Bennett := by
  apply bennett_of_guarded_bounds (cutoff r) (trackingGuard r g) _ _
    (cutoff_limit r hsmall) hbad hextra
  · exact hr.mono fun k hk => cutoff_size r k hk
  · exact Eventually.of_forall fun _ _ h => h.2 rfl

/-! ## Schur links and exact local drift -/

def hazard (s F : Finset G) : ℝ :=
  (danger s F).card / ((available s).card : ℝ)

def inside (a b : G) : Finset G → ℝ :=
  indicator fun s => a ∈ available s ∧ b ∈ available s

def crossing (a b : G) : Finset G → ℝ :=
  indicator fun s => a ∈ s ∧ b ∈ available s

def birth (a b : G) : Finset G → ℝ :=
  indicator fun s => a ∈ available s ∧ b ∈ available s ∧ b ≠ a ∧ ¬ Conflict s a b

theorem survival_all (F : Finset G) {s : Finset G} (hq : available s ≠ ∅) :
    step s (indicator fun t => F ⊆ available t) =
    indicator (fun t => F ⊆ available t) s * (1 - hazard s F) := by
  by_cases hF : F ⊆ available s
  · rw [one_step_survival hq hF]
    simp [hazard, indicator, hF]
  · have h : ∀ x ∈ available s, indicator (fun t => F ⊆ available t) (insert x s) = 0 := by
      intro x _
      have hn : ¬ F ⊆ available (insert x s) := fun h => hF (h.trans (available_anti (subset_insert x s)))
      simp [indicator, hn]
    rw [average_congr (g := fun _ => 0) hq h, step_const]
    simp [indicator, hF]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem indicator_congr (p q : Finset G → Prop) (s t : Finset G) (h : p s ↔ q t) :
    indicator p s = indicator q t := by
  by_cases hp : p s
  · simp [indicator, hp, h.mp hp]
  · simp [indicator, hp, mt h.mpr hp]

theorem inside_step (a b : G) {s : Finset G} (hq : available s ≠ ∅) :
    step s (inside a b) = inside a b s * (1 - hazard s {a,b}) := by
  have h : (fun t => ({a,b} : Finset G) ⊆ available t) =
      (fun t => a ∈ available t ∧ b ∈ available t) := by
    funext t
    rw [insert_subset_iff, singleton_subset_iff]
  simpa only [h, inside] using survival_all {a,b} hq

theorem crossing_step (a b : G) {s : Finset G} (hq : available s ≠ ∅) :
    step s (crossing a b) =
      crossing a b s * (1 - hazard s {b}) + birth a b s / (available s).card := by
  by_cases ha : a ∈ s
  · have hc : ∀ x ∈ available s,
        crossing a b (insert x s) = indicator (fun t => ({b} : Finset G) ⊆ available t) (insert x s) := by
      intro x _
      apply indicator_congr
      rw [singleton_subset_iff, mem_insert]
      tauto
    have hna : a ∉ available s := by simp [ha]
    rw [average_congr hq hc, survival_all {b} hq]
    have hzero : birth a b s = 0 := by simp [birth, indicator, hna]
    rw [hzero, zero_div, add_zero]
    congr 1
    apply indicator_congr
    rw [singleton_subset_iff]
    tauto
  · have hc : ∀ x ∈ available s, crossing a b (insert x s) =
        if a = x then birth a b s else 0 := by
      intro x hx
      by_cases he : a = x
      · subst x
        simp only [↓reduceIte]
        apply indicator_congr
        rw [transition hx b, mem_insert]
        tauto
      · simp [crossing, indicator, he, ha]
    have hc0 : crossing a b s = 0 := by simp [crossing, indicator, ha]
    rw [hc0, zero_mul, zero_add]
    simp only [step, hq, ↓reduceIte, sum_congr rfl hc]
    by_cases hx : a ∈ available s
    · simp [hx]
    · simp [hx, birth, indicator]

theorem step_sum {ι : Type*} (a : Finset ι) (f : ι → Finset G → ℝ) (s : Finset G) :
    step s (fun t => ∑ x ∈ a, f x t) = ∑ x ∈ a, step s (f x) :=
  run_sum a f 1 s

/-- Each triple is listed twice, once for either ordering of its other vertices. -/
def link (v : G) : Finset (G × G) := by
  classical
  exact univ.filter fun p =>
    p.1 ≠ p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ v ∧ p.2 ≠ v ∧
    (p.1 + p.2 = v ∨ p.1 + v = p.2 ∨ p.2 + v = p.1)

def d2 (row : Finset (G × G)) (s : Finset G) : ℝ :=
  ∑ p ∈ row, crossing p.1 p.2 s

def twiceD3 (row : Finset (G × G)) (s : Finset G) : ℝ :=
  ∑ p ∈ row, inside p.1 p.2 s

theorem d2_drift (row : Finset (G × G)) {s : Finset G} (hq : available s ≠ ∅) :
    step s (d2 row) - d2 row s =
      (∑ p ∈ row, birth p.1 p.2 s) / (available s).card -
      ∑ p ∈ row, crossing p.1 p.2 s * hazard s {p.2} := by
  unfold d2
  rw [step_sum row (fun p => crossing p.1 p.2), ← sum_sub_distrib, div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rw [crossing_step _ _ hq]
  ring

theorem d3_drift (row : Finset (G × G)) {s : Finset G} (hq : available s ≠ ∅) :
    step s (twiceD3 row) - twiceD3 row s =
      - ∑ p ∈ row, inside p.1 p.2 s * hazard s {p.1,p.2} := by
  unfold twiceD3
  rw [step_sum row (fun p => inside p.1 p.2), ← sum_sub_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro p _
  rw [inside_step _ _ hq]
  ring

theorem pair_hazard (s : Finset G) (a b : G) :
    hazard s {a,b} = hazard s {a} + hazard s {b} -
      ((danger s {a} ∩ danger s {b}).card : ℝ) / (available s).card := by
  have he : danger s {a,b} = danger s {a} ∪ danger s {b} := by
    ext x
    simp only [danger, mem_filter, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx,y,hy,h⟩
      rcases hy with ha|hb
      · exact .inl ⟨hx,y,ha,h⟩
      · exact .inr ⟨hx,y,hb,h⟩
    · rintro (⟨hx,y,ha,h⟩|⟨hx,y,hb,h⟩)
      · exact ⟨hx,y,.inl ha,h⟩
      · exact ⟨hx,y,.inr hb,h⟩
  have hm : ((danger s {a} ∪ danger s {b}).card : ℝ) + (danger s {a} ∩ danger s {b}).card =
      (danger s {a}).card + ((danger s {b}).card : ℝ) := by
    exact_mod_cast card_union_add_card_inter (danger s {a}) (danger s {b})
  unfold hazard
  rw [he, ← add_div, ← sub_div]
  congr 1
  linarith

omit [Fintype G] [DecidableEq G] in
theorem no_zero {s : Finset G} (h : Legal s) : (0 : G) ∉ s := by
  intro hz
  exact h 0 hz 0 hz (by simpa using hz)

theorem link_conflict {s : Finset G} {v x : G}
    (hv : v ∈ available s) (hx : x ∈ available s) (hne : v ≠ x) :
    Conflict s v x ↔ (∃ a ∈ s, (a,x) ∈ link v) ∨ v + v = x ∨ x + x = v := by
  obtain ⟨hnv, hlv⟩ := mem_available.mp hv
  obtain ⟨hnx, hlx⟩ := mem_available.mp hx
  have h0 := no_zero (legal_mono (subset_insert v s) hlv)
  have hx0 : x ≠ 0 := by
    intro he
    exact no_zero hlx (by simp [he])
  have hr : ∀ a ∈ s, (a,x) ∈ link v ↔ (a+x=v ∨ a+v=x ∨ x+v=a) := by
    intro a ha
    have hax : a ≠ x := fun e => hnx (e ▸ ha)
    have haz : a ≠ 0 := fun e => h0 (e ▸ ha)
    have hav : a ≠ v := fun e => hnv (e ▸ ha)
    simp [link, hax, haz, hx0, hav, Ne.symm hne]
  constructor
  · rintro (h|h|h|h|h)
    · exact .inl ⟨_,h,(hr _ h).mpr (.inr (.inr (add_comm x v)))⟩
    · exact .inl ⟨_,h,(hr _ h).mpr (.inl (sub_add_cancel _ _))⟩
    · exact .inl ⟨_,h,(hr _ h).mpr (.inr (.inl (sub_add_cancel _ _)))⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (⟨a,ha,h⟩ | h)
    · rcases (hr _ ha).mp h with h | h | h
      · exact .inr (.inl (by rwa [← h, add_sub_cancel_right]))
      · exact .inr (.inr (.inl (by rwa [← h, add_sub_cancel_right])))
      · exact .inl (by rwa [add_comm, h])
    · exact .inr (.inr (.inr h))

/-! ## Linear congruences and exceptional trace patterns -/

theorem congruence_count {N : ℕ} [NeZero N] (a : ℕ) (ha : 0 < a) (b : ZMod N) :
    (univ.filter (fun x : ZMod N => (a : ZMod N) * x = b)).card ≤ a := by
  let f := fun x : ZMod N => a * x.val / N
  have hn := NeZero.pos N
  conv_rhs => rw [← card_range a]
  apply card_le_card_of_injOn f
  · intro x _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr (Nat.mul_lt_mul_of_pos_left (x.val_lt) ha))
  · intro x hx y hy h
    have ht : a * x.val % N = a * y.val % N := by
      rw [← ZMod.val_natCast, ← ZMod.val_natCast]
      push_cast
      simp only [ZMod.natCast_zmod_val, (mem_filter.mp hx).2, (mem_filter.mp hy).2]
    have he := Nat.mod_add_div (a * x.val) N
    rw [ht, show a * x.val / N = a * y.val / N from h, Nat.mod_add_div] at he
    exact ZMod.val_injective N (Nat.eq_of_mul_eq_mul_left ha he.symm)

theorem signed_congruence_count {N : ℕ} [NeZero N] (a : ℤ) (ha : a ≠ 0) (b : ZMod N) :
    (univ.filter (fun x : ZMod N => (a : ZMod N) * x = b)).card ≤ a.natAbs := by
  rcases le_or_gt 0 a with hp | hn
  · have h : (a : ZMod N) = (a.natAbs : ZMod N) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hp]
    rw [h]
    apply congruence_count
    exact Int.natAbs_pos.mpr ha
  · have h : (a : ZMod N) = -(a.natAbs : ZMod N) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg hn, Int.cast_neg, neg_neg]
    simp only [h, neg_mul, neg_eq_iff_eq_neg]
    exact congruence_count _ (Int.natAbs_pos.mpr ha) (-b)

theorem affine_assignments {N : ℕ} [NeZero N] {P : Type*} [DecidableEq P]
    (parameters : Finset P) (a : ℤ) (ha : a ≠ 0) (b : P → ZMod N)
    (solutions : Finset (P × ZMod N))
    (h : ∀ p ∈ solutions, p.1 ∈ parameters ∧ (a : ZMod N) * p.2 = b p.1) :
    solutions.card ≤ parameters.card * a.natAbs := by
  classical
  have he : solutions.filter (fun p => p.1 ∈ parameters) = solutions :=
    filter_eq_self.mpr fun p hp => (h p hp).1
  calc
    solutions.card = ∑ i ∈ parameters, (solutions.filter (fun p => p.1 = i)).card := by
      rw [sum_card_fiberwise_eq_card_filter (g := Prod.fst), he]
    _ ≤ ∑ _ ∈ parameters, a.natAbs := by
      apply sum_le_sum
      intro i _
      refine le_trans ?_ (signed_congruence_count a ha (b i))
      apply card_le_card_of_injOn Prod.snd
      · intro p hp
        obtain ⟨hp,heq⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_univ _, heq ▸ (h p hp).2⟩
      · intro p hp q hq heq
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) heq
    _ = _ := by simp

theorem doubling_degree {N : ℕ} [NeZero N] (s : Finset (ZMod N)) (x : ZMod N) :
    ((available s).filter (fun y => x + x = y ∨ y + y = x)).card ≤ 3 := by
  let doubles := univ.filter (fun y : ZMod N => (2 : ZMod N)*y = x)
  have hd : doubles.card ≤ 2 := by simpa [doubles] using congruence_count 2 (by decide) x
  have hs : (available s).filter (fun y => x+x=y ∨ y+y=x) ⊆ insert (x+x) doubles := by
    intro y hy
    rcases (mem_filter.mp hy).2 with h | h
    · exact mem_insert.mpr (.inl h.symm)
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _, by rwa [two_mul]⟩))
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by omega))

/-- The exponent after dividing the weighted count by the main degree power.
    Arguments are walk length, open orbit count, witness orbit count, dimension,
    doubly open orbits, doubly chosen orbits, self-inverse indicator and density. -/
def traceExponent (m k l D v w e : ℕ) (b : ℝ) : ℝ :=
  (D : ℝ) - ((m : ℝ) + l)/2 + b * ((m : ℝ) - k) +
    w * (-1/2 + 2*b/3) + e * (-1/2 + b/3) - b * v / 3

theorem trace_exponent_loss {m k l D v w e : ℕ} {b δ : ℝ}
    (hb : 0 ≤ b) (hδ : 0 < δ) (hgap : b + δ ≤ 1/2)
    (hk : k ≤ m) (hl : l ≤ m) (hne : k ≠ m ∨ l ≠ m)
    (hd : D ≤ k) (hc : D ≤ l ∨ (D ≤ l+1 ∧ 2*l ≤ m))
    (hlen : 4 + 4*δ ≤ (m : ℝ) * δ) :
    traceExponent m k l D v w e b ≤ -δ := by
  have hv : 0 ≤ b * v := mul_nonneg hb (by positivity)
  have hw : (w : ℝ) * (-1/2 + 2*b/3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have he : (e : ℝ) * (-1/2 + b/3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  unfold traceExponent
  by_cases hkl : k ≤ l
  · have hkm : k + 1 ≤ m := by omega
    have hkm' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
    have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
    have hd' : (D : ℝ) ≤ k := by exact_mod_cast hd
    nlinarith [mul_nonneg (show 0 ≤ 1/2 - b - δ by linarith)
      (show 0 ≤ (m : ℝ) - k by linarith)]
  · have hlk : (l : ℝ) + 1 ≤ k := by exact_mod_cast (show l + 1 ≤ k by omega)
    rcases hc with h | ⟨h,hl2⟩
    · have hlm : (l : ℝ) + 1 ≤ m := by exact_mod_cast (show l + 1 ≤ m by omega)
      have hd' : (D : ℝ) ≤ l := by exact_mod_cast h
      nlinarith [mul_nonneg (show 0 ≤ 1/2 - b - δ by linarith)
        (show 0 ≤ (m : ℝ) - l by linarith), mul_nonneg hb (show 0 ≤ (k : ℝ) - l by linarith)]
    · have hd' : (D : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast h
      have hl' : 2 * (l : ℝ) ≤ m := by exact_mod_cast hl2
      have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk
      nlinarith [mul_nonneg (show 0 ≤ 1/2 - b - δ by linarith)
        (show 0 ≤ (m : ℝ) - k by linarith), mul_nonneg hb (show 0 ≤ (k : ℝ) - l - 1 by linarith),
        mul_nonneg hδ.le (show 0 ≤ (m : ℝ) - 2*l by linarith),
        mul_nonneg (show 0 ≤ 1/2 - b - δ by linarith)
          (show 0 ≤ (m : ℝ) - l - 1 by linarith)]

/-- A nonempty witness class used at least twice in a closed walk contributes
    at least two positions. This is the identity-closure case of the trace. -/
theorem repeated_witnesses {ι α : Type*} [DecidableEq α] (walk : Finset ι)
    (label : ι → α) (witnesses : Finset α)
    (hm : ∀ w ∈ witnesses, 2 ≤ (walk.filter fun i => label i = w).card) :
    2 * witnesses.card ≤ walk.card := by
  classical
  calc
    2 * witnesses.card = ∑ _ ∈ witnesses, 2 := by simp [mul_comm]
    _ ≤ ∑ w ∈ witnesses, (walk.filter fun i => label i = w).card := sum_le_sum hm
    _ ≤ walk.card := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _

/-! ## Unconditional bounds for every finite modulus -/

variable {N : ℕ} [NeZero N]
theorem neighborhood_bound (s : Finset (ZMod N)) (x : ZMod N) :
    (neighbors s x).card ≤ 3 * s.card + 3 := by
  classical
  let D := (available s).filter fun y => x + x = y ∨ y + y = x
  let T := (s.image (fun a => a-x) ∪ s.image (fun a => x-a)) ∪ s.image (fun a => a+x)
  have ht : T.card ≤ 3 * s.card := by
    apply (card_union_le _ _).trans
    have h := add_le_add (card_union_le (s.image (fun a => a-x)) (s.image (fun a => x-a)))
      (card_image_le (s := s) (f := fun a => a+x))
    have h1 := card_image_le (s := s) (f := fun a => a-x)
    have h2 := card_image_le (s := s) (f := fun a => x-a)
    omega
  have hs : neighbors s x ⊆ T ∪ D := by
    intro y hy
    obtain ⟨hy,_,h⟩ := mem_filter.mp hy
    rcases h with h | h | h | h
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr
        (.inl (mem_image.mpr ⟨_,h,add_sub_cancel_left x y⟩))))))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr
        (.inr (mem_image.mpr ⟨_,h,sub_sub_cancel x y⟩))))))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨_,h,sub_add_cancel y x⟩))))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hy,h⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans (add_le_add ht (doubling_degree s x)))

theorem initial_available :
    available (∅ : Finset (ZMod N)) = univ.erase 0 := by
  ext x
  rw [mem_available, mem_erase]
  constructor
  · intro h
    refine ⟨?_, mem_univ _⟩
    intro e
    exact h.2 x (mem_insert_self _ _) x (mem_insert_self _ _) (by simp [e])
  · rintro ⟨h,_⟩
    exact ⟨by simp, by simpa [Legal] using h⟩

theorem available_lower (s : Finset (ZMod N)) (hs : Legal s) :
    2*N ≤ 2*(available s).card + 3*s.card^2 + 5*s.card + 2 := by
  induction s using Finset.induction_on with
  | empty =>
    have hc := card_erase_add_one (mem_univ (0 : ZMod N))
    rw [card_univ, ZMod.card] at hc
    rw [initial_available, card_empty]
    omega
  | @insert x s hx ih =>
    have hx' := mem_available.mpr ⟨hx,hs⟩
    have hr := removed hx'
    have hb := neighborhood_bound s x
    have hi := ih (legal_mono (subset_insert x s) hs)
    rw [card_insert_of_notMem hx]
    nlinarith

theorem legal_upper (s : Finset (ZMod N)) (hs : Legal s) : 2*s.card ≤ N := by
  by_cases h : s = ∅
  · simp [h]
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr h
  have hd : Disjoint s (s.image fun b => a+b) := by
    rw [disjoint_left]
    intro c hc hm
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hm
    exact hs _ ha _ hb hc
  have hc := card_le_univ (s ∪ s.image (fun b => a+b))
  rw [card_union_of_disjoint hd, card_image_of_injective _ (add_right_injective a),
    ZMod.card, ← two_mul] at hc
  exact hc

theorem terminal_interval (s : Finset (ZMod N)) (hs : Legal s) :
    terminalProb s (fun t => 2*N ≤ 3*t.card^2 + 5*t.card + 2 ∧ 2*t.card ≤ N) = 1 := by
  apply run_maximal _ _ _ _ s hs (by omega)
  intro t ht he
  have hb := available_lower t ht
  rw [he, card_empty, mul_zero, zero_add] at hb
  simp [hb, legal_upper t ht]

theorem terminal_interval_even (n : ℕ) [NeZero n] :
    terminalProb (∅ : Finset (ZMod (2*n)))
      (fun t => 4*n ≤ 3*t.card^2 + 5*t.card + 2 ∧ t.card ≤ n) = 1 := by
  have he : (fun t : Finset (ZMod (2*n)) => 4*n ≤ 3*t.card^2 + 5*t.card + 2 ∧ t.card ≤ n) =
      (fun t => 2*(2*n) ≤ 3*t.card^2 + 5*t.card + 2 ∧ 2*t.card ≤ 2*n) := by
    funext t
    apply propext
    omega
  rw [he]
  exact terminal_interval _ (by simp [Legal])

/-! ## Exponential tails of additive representations before a guard failure -/

/-- Number of ordered representations by distinct selected labels for a
    permutation. Use x ↦ w-x for sums and x ↦ x+w for differences. -/
def representations (φ : G → G) (s : Finset G) : ℕ :=
  (s.filter fun x => x ≠ φ x ∧ φ x ∈ s).card

def exposure (φ : G → G) (s : Finset G) : Finset G :=
  (available s).filter fun x => φ x ∈ s ∨ x ∈ s.image φ

omit [AddCommGroup G] [Fintype G] in
theorem rep_increment (φ : G → G) (hφ : Function.Injective φ)
    (s : Finset G) (x : G) :
    representations φ (insert x s) ≤ representations φ s + 2 := by
  let A := s.filter fun y => y ≠ φ y ∧ φ y ∈ s
  let B := s.filter fun y => φ y = x
  have hb : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    exact hφ ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
  have hs : (insert x s).filter (fun y => y ≠ φ y ∧ φ y ∈ insert x s) ⊆ insert x (A ∪ B) := by
    intro y hy
    simp only [A, B, mem_filter, mem_insert, mem_union] at hy ⊢
    tauto
  have h := (card_le_card hs).trans (card_insert_le _ _)
  have ht := card_union_le A B
  change _ ≤ A.card + 2
  unfold representations
  omega

theorem rep_no_hit (φ : G → G) (s : Finset G) {x : G} (hx : x ∈ available s)
    (hn : x ∉ exposure φ s) :
    representations φ (insert x s) ≤ representations φ s := by
  have h : ¬ (φ x ∈ s ∨ x ∈ s.image φ) := fun e => hn (mem_filter.mpr ⟨hx,e⟩)
  apply card_le_card
  intro y hy
  obtain ⟨hy, hne, he⟩ := mem_filter.mp hy
  rcases mem_insert.mp hy with rfl | hy
  · exact False.elim (h (.inl ((mem_insert.mp he).resolve_left (Ne.symm hne))))
  · exact mem_filter.mpr ⟨hy,hne,(mem_insert.mp he).resolve_left
      (fun e => h (.inr (mem_image.mpr ⟨_,hy,e⟩)))⟩

theorem exposure_d2 (φ : G → G) (row : Finset (G × G)) (s : Finset G)
    (h : ∀ y ∈ s, ∀ x ∈ available s, φ x = y ∨ φ y = x → (y,x) ∈ row) :
    ((exposure φ s).card : ℝ) ≤ d2 row s := by
  classical
  let T := row.filter (fun p => p.1 ∈ s ∧ p.2 ∈ available s)
  have hs : exposure φ s ⊆ T.image Prod.snd := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rcases he with he|he
    · exact mem_image.mpr ⟨(φ x,x),mem_filter.mpr ⟨h _ he _ hx (.inl rfl),he,hx⟩,rfl⟩
    · obtain ⟨y,hy,he⟩ := mem_image.mp he
      exact mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨h _ hy _ hx (.inr he),hy,hx⟩,rfl⟩
  have ht : d2 row s = T.card := by
    have he : ∀ p : G × G, crossing p.1 p.2 s =
        if p.1 ∈ s ∧ p.2 ∈ available s then (1 : ℝ) else 0 := by
      intro p
      by_cases h' : p.1 ∈ s ∧ p.2 ∈ available s
      · simp [crossing, indicator,h']
      · simp [crossing, indicator]
    unfold d2
    simp only [he]
    rw [← sum_filter (fun p : G × G => p.1 ∈ s ∧ p.2 ∈ available s) (fun _ => (1 : ℝ))]
    simp [T]
  rw [ht]
  exact_mod_cast (card_le_card hs).trans card_image_le

theorem sum_exposure (w : G) (s : Finset G) :
    ((exposure (fun x => w-x) s).card : ℝ) ≤ d2 (link w) s := by
  apply exposure_d2
  intro y hy x hx h
  obtain ⟨hn,hl⟩ := mem_available.mp hx
  have hy0 : y ≠ 0 := fun he => no_zero hl (by simp [← he,hy])
  have hx0 : x ≠ 0 := fun he => no_zero hl (by simp [← he])
  have hne : y ≠ x := fun he => hn (he ▸ hy)
  have hsum : y + x = w := by
    rcases h with h|h
    · exact (sub_eq_iff_eq_add.mp h).symm
    · rw [add_comm]
      exact (sub_eq_iff_eq_add.mp h).symm
  have hyw : y ≠ w := fun e => hx0 (add_left_cancel (by rw [hsum, e, add_zero] : y+x=y+0))
  have hxw : x ≠ w := fun e => hy0 (add_right_cancel (by rw [hsum, e, zero_add] : y+x=0+x))
  simp [link,hne,hy0,hx0,hyw,hxw,hsum]

theorem diff_exposure (w : G) (s : Finset G) :
    ((exposure (fun x => x+w) s).card : ℝ) ≤ d2 (link w) s := by
  apply exposure_d2
  intro y hy x hx h
  obtain ⟨hn,hl⟩ := mem_available.mp hx
  have hy0 : y ≠ 0 := fun he => no_zero hl (by simp [← he,hy])
  have hx0 : x ≠ 0 := fun he => no_zero hl (by simp [← he])
  have hne : y ≠ x := fun he => hn (he ▸ hy)
  have hx' : x ∈ insert x s := mem_insert_self _ _
  have hy' : y ∈ insert x s := mem_insert_of_mem hy
  have hw : w ∉ insert x s := by
    intro hw
    rcases h with h|h
    · exact hl _ hx' _ hw (h.symm ▸ hy')
    · exact hl _ hy' _ hw (h.symm ▸ hx')
  have hyw : y ≠ w := fun he => hw (he ▸ hy')
  have hxw : x ≠ w := fun he => hw (he ▸ hx')
  exact (mem_filter.mpr ⟨mem_univ _,hne,hy0,hx0,hyw,hxw,.inr h.symm⟩)

open Real in
theorem rep_step (φ : G → G) (hφ : Function.Injective φ)
    (s : Finset G) (B : ℝ) (hq : available s ≠ ∅) :
    step s (fun t => exp ((representations φ t : ℝ) - B)) ≤
    exp ((representations φ s : ℝ) - B) *
      exp (exp 2 * (exposure φ s).card / (available s).card) := by
  let c := exp ((representations φ s : ℝ) - B)
  have hc : 0 < c := exp_pos _
  have hh : ∀ x ∈ available s, exp ((representations φ (insert x s) : ℝ) - B) ≤
      c + (if x ∈ exposure φ s then c * exp 2 else 0) := by
    intro x hx
    split
    · have h : (representations φ (insert x s) : ℝ) ≤ (representations φ s : ℝ) + 2 :=
        by exact_mod_cast rep_increment φ hφ s x
      apply le_add_of_nonneg_left hc.le |>.trans' _
      unfold c
      rw [← exp_add, exp_le_exp]
      linarith
    · rename_i hn
      rw [add_zero]
      exact exp_le_exp.mpr (sub_le_sub_right (by exact_mod_cast rep_no_hit φ s hx hn) B)
  have hsub : (available s).filter (fun x => x ∈ exposure φ s) = exposure φ s := by
    ext x
    simp only [exposure, mem_filter]
    tauto
  have hq' : ((available s).card : ℝ) ≠ 0 := by
    exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hq)
  simp only [step,hq,↓reduceIte]
  refine (div_le_div_of_nonneg_right (sum_le_sum hh) (by positivity : 0 ≤ ((available s).card : ℝ))).trans ?_
  rw [sum_add_distrib, ← sum_filter (fun x => x ∈ exposure φ s) (fun _ => c * exp 2),
    hsub, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hq']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hc.le)
  exact le_of_eq (by unfold c; ring)

open Real in
theorem representation_tail (φ : G → G) (hφ : Function.Injective φ)
    (guard : ℕ → Finset G → Prop) (u : ℕ → ℝ) (B : ℝ)
    (k i : ℕ) (s : Finset G)
    (h : ∀ l, i ≤ l → l < i+k → ∀ t, guard l t →
       available t ≠ ∅ ∧ (exposure φ t).card / ((available t).card : ℝ) ≤ u l) :
    restricted guard (indicator fun t => B ≤ (representations φ t : ℝ)) k i s ≤
      exp ((representations φ s : ℝ) - B + exp 2 * ∑ j ∈ range k, u (i+j)) := by
  induction k generalizing i s with
  | zero =>
    simp only [restricted, indicator, range_zero, sum_empty, mul_zero, add_zero]
    split
    · split
      · rename_i hb
        exact one_le_exp_iff.mpr (sub_nonneg.mpr hb)
      · exact (exp_pos _).le
    · exact (exp_pos _).le
  | succ k ih =>
    rw [restricted]
    split
    · rename_i hg
      obtain ⟨hq,hu⟩ := h i le_rfl (by omega) s hg
      let A := exp 2 * ∑ j ∈ range k, u (i+1+j)
      let f := fun t => exp ((representations φ t : ℝ) - B)
      have hb : ∀ t, restricted guard (indicator fun v => B ≤ (representations φ v : ℝ)) k (i+1) t
           ≤ f t * exp A := by
        intro t
        unfold f
        rw [← exp_add]
        exact ih (i+1) t (fun l hl hl' => h l (by omega) (by omega))
      have he : step s (fun t => f t * exp A) = step s f * exp A := by
        simp only [step, hq, ↓reduceIte, ← sum_mul, div_mul_eq_mul_div]
      refine (show step s _ ≤ step s (fun t => f t * exp A) from run_mono hb 1 s).trans ?_
      rw [he]
      refine (mul_le_mul_of_nonneg_right (rep_step φ hφ s B hq) (exp_pos A).le).trans ?_
      rw [← exp_add, ← exp_add, exp_le_exp]
      have hsum : (∑ j ∈ range (k+1), u (i+j)) =
          (∑ j ∈ range k, u (i+1+j)) + u i := by
        rw [sum_range_succ']
        simp only [Nat.add_zero, Nat.add_right_comm i 1, Nat.add_assoc]
      rw [hsum, mul_div_assoc]
      unfold A
      linarith [mul_le_mul_of_nonneg_left hu (exp_pos 2).le]
    · exact (exp_pos _).le

open Real in
theorem link_representation_tail (w : G)
    (guard : ℕ → Finset G → Prop) (U B : ℝ) (k : ℕ)
    (h : ∀ i, i < k → ∀ t, guard i t →
      available t ≠ ∅ ∧ d2 (link w) t / (available t).card ≤ U) :
    ∀ φ : G → G, φ = (fun x => w-x) ∨ φ = (fun x => x+w) →
    restricted guard (indicator fun t => B ≤ (representations φ t : ℝ)) k 0 ∅ ≤
      exp (-B + exp 2 * (k * U)) := by
  intro φ hφ
  have hi : Function.Injective φ := by
    rcases hφ with rfl|rfl
    · exact fun _ _ he => sub_right_injective he
    · exact fun _ _ he => add_left_injective w he
  have hb : ∀ i, 0 ≤ i → i < 0+k → ∀ t, guard i t →
      available t ≠ ∅ ∧ (exposure φ t).card / ((available t).card : ℝ) ≤ U := by
    intro i _ hik t ht
    obtain ⟨hq,hd⟩ := h i (by omega) t ht
    refine ⟨hq, le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hd⟩
    rcases hφ with rfl | rfl
    · exact sum_exposure w t
    · exact diff_exposure w t
  simpa [representations, nsmul_eq_mul] using
    representation_tail φ hi guard (fun _ => U) B k 0 ∅ hb

/-! ## Growing matching moments on guarded paths -/

variable {ι : Type*} [DecidableEq ι]

def Packed (bad : ι → Finset ι) (a : Finset ι) : Prop :=
  ∀ x ∈ a, ∀ y ∈ a, y ∈ bad x → x = y

theorem greedy_packing (bad : ι → Finset ι) (D : ℕ) (hrefl : ∀ x, x ∈ bad x)
    (hsym : ∀ x y, y ∈ bad x → x ∈ bad y) (hD : ∀ x, (bad x).card ≤ D) (a : Finset ι) :
    ∃ t ⊆ a, Packed bad t ∧ a.card ≤ D * t.card := by
  induction a using Finset.strongInductionOn with
  | _ a ih =>
    by_cases ha : a = ∅
    · exact ⟨∅,empty_subset _,by simp [Packed],by simp [ha]⟩
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr ha
    have hlt : a \ bad x ⊂ a := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      exact (Finset.mem_sdiff.mp (h hx)).2 (hrefl x)
    obtain ⟨t,ht,hpack,hsize⟩ := ih _ hlt
    have hnone : ∀ y ∈ t, y ∉ bad x := fun y hy => (Finset.mem_sdiff.mp (ht hy)).2
    refine ⟨insert x t, insert_subset hx (ht.trans sdiff_subset), ?_, ?_⟩
    · intro y hy z hz h
      rcases mem_insert.mp hy with rfl|hy1 <;> rcases mem_insert.mp hz with rfl|hz1
      · rfl
      · exact (hnone _ hz1 h).elim
      · exact (hnone _ hy1 (hsym _ _ h)).elim
      · exact hpack _ hy1 _ hz1 h
    · have hc : a.card ≤ (a \ bad x).card + (bad x).card := by
        have hm : a ⊆ (a \ bad x) ∪ bad x := by
          intro y hy
          rw [mem_union, Finset.mem_sdiff]
          tauto
        exact (card_le_card hm).trans (card_union_le _ _)
      rw [card_insert_of_notMem (fun h => hnone x h (hrefl x)), mul_add, mul_one]
      exact hc.trans (add_le_add hsize (hD x))

theorem restricted_mono (guard : ℕ → Finset G → Prop) {f g : Finset G → ℝ}
    (h : ∀ t, f t ≤ g t) (k i : ℕ) (s : Finset G) :
    restricted guard f k i s ≤ restricted guard g k i s := by
  induction k generalizing i s with
  | zero =>
    simp only [restricted]
    split
    · exact h s
    · exact le_rfl
  | succ k ih =>
    simp only [restricted]
    split
    · exact run_mono (ih (i+1)) 1 s
    · exact le_rfl

omit [DecidableEq ι] in
theorem restricted_sum (guard : ℕ → Finset G → Prop) (a : Finset ι)
    (f : ι → Finset G → ℝ) (k i : ℕ) (s : Finset G) :
    restricted guard (fun t => ∑ x ∈ a, f x t) k i s =
      ∑ x ∈ a, restricted guard (f x) k i s := by
  induction k generalizing i s with
  | zero =>
    simp only [restricted]
    split <;> simp_all
  | succ k ih =>
    simp only [restricted]
    split
    · rw [funext (ih (i+1))]
      exact step_sum a (fun x => restricted guard (f x) k (i+1)) s
    · simp

theorem restricted_scale (guard : ℕ → Finset G → Prop) (f : Finset G → ℝ)
    (c : ℝ) (k i : ℕ) (s : Finset G) :
    restricted guard (fun t => c * f t) k i s = c * restricted guard f k i s := by
  have h0 := restricted_linear guard (fun _ => 0) (fun _ => 0) 1 k i s
  simp only [mul_zero, add_zero, one_mul] at h0
  have he : restricted guard (fun _ => 0) k i s = 0 := by linarith
  simpa [he] using restricted_linear guard (fun _ => 0) f c k i s

open scoped Classical in
def packChoices (bad : ι → Finset ι) (a : Finset ι) (h : ℕ) :=
  (a.powersetCard h).filter (Packed bad)

/-- Count the disjoint h-tuples only. No independence is asserted, even on
    paths that satisfy all pre-state guards. -/
theorem matching_tail (guard : ℕ → Finset G → Prop) (s : Finset G) (k i : ℕ)
    (a : Finset ι) (hits : Finset G → Finset ι) (hsub : ∀ t, hits t ⊆ a)
    (bad : ι → Finset ι) (D : ℕ) (hrefl : ∀ x, x ∈ bad x)
    (hsym : ∀ x y, y ∈ bad x → x ∈ bad y) (hD : ∀ x, (bad x).card ≤ D)
    (h m : ℕ) (hd : 0 < D) (p : ℝ) (hp : 0 ≤ p)
    (hjoint : ∀ b ⊆ a, b.card = h → Packed bad b →
      restricted guard (indicator fun t => b ⊆ hits t) k i s ≤ p) :
    (m.choose h : ℝ) *
      restricted guard (indicator fun t => D*m ≤ (hits t).card) k i s ≤
      (a.card.choose h : ℝ) * p := by
  classical
  let P := packChoices bad a h
  let f := fun b : Finset ι => indicator (fun t => b ⊆ hits t)
  have hcount : ∀ t, (m.choose h : ℝ) * indicator (fun z => D*m ≤ (hits z).card) t ≤
      ∑ b ∈ P, f b t := by
    intro t
    have hf : ∀ b, f b t = if b ⊆ hits t then (1 : ℝ) else 0 := by
      intro b
      by_cases hb : b ⊆ hits t <;> simp [f,indicator,hb]
    simp only [hf]
    rw [sum_boole]
    unfold indicator
    split
    · rename_i hm
      obtain ⟨u,hu,hpack,hcard⟩ := greedy_packing bad D hrefl hsym hD (hits t)
      have hm' := Nat.le_of_mul_le_mul_left (hm.trans hcard) hd
      have hs : u.powersetCard h ⊆ P.filter (fun b => b ⊆ hits t) := by
        intro b hb
        obtain ⟨hb,hsize⟩ := mem_powersetCard.mp hb
        have hb' : Packed bad b := fun x hx y hy => hpack x (hb hx) y (hb hy)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨hb.trans (hu.trans (hsub t)),hsize⟩,hb'⟩,hb.trans hu⟩
      have he := card_le_card hs
      rw [card_powersetCard] at he
      rw [mul_one]
      exact_mod_cast (Nat.choose_le_choose h hm').trans he
    · rw [mul_zero]
      positivity
  rw [← restricted_scale]
  refine (restricted_mono guard hcount k i s).trans ?_
  rw [restricted_sum guard P f]
  calc
    _ ≤ ∑ _ ∈ P, p := by
      apply sum_le_sum
      intro b hb
      obtain ⟨hm,hb⟩ := mem_filter.mp hb
      obtain ⟨hb',he⟩ := mem_powersetCard.mp hm
      exact hjoint b hb' he hb
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hp
      have hP : P ⊆ a.powersetCard h := filter_subset _ _
      have hc := card_le_card hP
      rw [card_powersetCard] at hc
      exact_mod_cast hc

theorem matching_power_tail (guard : ℕ → Finset G → Prop) (s : Finset G) (k i : ℕ)
    (a : Finset ι) (hits : Finset G → Finset ι) (hsub : ∀ t, hits t ⊆ a)
    (bad : ι → Finset ι) (D : ℕ) (hrefl : ∀ x, x ∈ bad x)
    (hsym : ∀ x y, y ∈ bad x → x ∈ bad y) (hD : ∀ x, (bad x).card ≤ D)
    (h m : ℕ) (hd : 0 < D) (p : ℝ) (hp : 0 ≤ p)
    (hjoint : ∀ b ⊆ a, b.card = h → Packed bad b →
      restricted guard (indicator fun t => b ⊆ hits t) k i s ≤ p) :
    ((m+1-h : ℕ) : ℝ)^h *
      restricted guard (indicator fun t => D*m ≤ (hits t).card) k i s ≤
      (a.card : ℝ)^h * p := by
  have ht := matching_tail guard s k i a hits hsub bad D hrefl hsym hD h m hd p hp hjoint
  have hρ : 0 ≤ restricted guard (indicator fun t => D*m ≤ (hits t).card) k i s := by
    have hh := restricted_scale guard (fun _ => 0) 0 k i s
    simp only [zero_mul] at hh
    rw [← hh]
    apply restricted_mono
    intro t
    unfold indicator
    split <;> norm_num
  have hleft : ((m+1-h : ℕ) : ℝ)^h ≤ (h.factorial : ℝ) * m.choose h := by
    exact_mod_cast (Nat.pow_sub_le_descFactorial m h).trans_eq
      (Nat.descFactorial_eq_factorial_mul_choose m h)
  have hright : (h.factorial : ℝ) * a.card.choose h ≤ (a.card : ℝ)^h := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose a.card h).symm.le.trans
      (Nat.descFactorial_le_pow a.card h)
  apply le_trans (mul_le_mul_of_nonneg_right hleft hρ)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (h.factorial : ℝ))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hright hp

/-! ## Maximal variance bound for the actual guarded transition kernel -/

open Real

theorem step_mono {f g : Finset G → ℝ} {s : Finset G}
    (hq : available s ≠ ∅) (h : ∀ x ∈ available s, f (insert x s) ≤ g (insert x s)) :
    step s f ≤ step s g := by
  simp only [step,hq,↓reduceIte]
  exact div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem step_scale (f : Finset G → ℝ) (s : Finset G) (a : ℝ) :
    step s (fun t => a * f t) = a * step s f := by
  simpa only [run, zero_add, step_const] using run_linear (fun _ => 0) f a 1 s

theorem step_add (f g : Finset G → ℝ) (s : Finset G) :
    step s (fun t => f t + g t) = step s f + step s g := by
  simpa only [run, one_mul] using run_linear f g 1 1 s

theorem exp_increment (s : Finset G) (z : Finset G → ℝ) (v : ℝ)
    (hq : available s ≠ ∅) (hz : step s z ≤ 0)
    (hv : step s (fun t => z t ^ 2) ≤ v)
    (hb : ∀ x ∈ available s, |z (insert x s)| ≤ 1) :
    step s (fun t => exp (z t)) ≤ exp v := by
  have hm : step s (fun t => exp (z t)) ≤ step s (fun t => 1 + z t + z t ^ 2) := by
    apply step_mono hq
    intro x hx
    have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hb x hx))).2
    linarith
  refine hm.trans ?_
  rw [step_add (fun t => 1 + z t) (fun t => z t ^ 2), step_add (fun _ => 1) z, step_const]
  linarith [Real.add_one_le_exp v]

open scoped Classical in
/-- Probability of ever crossing a level within k transitions. We check the
    level before the next guard, so an overshoot on the last legal transition
    counts. The increment can depend on the previous and new selected sets. -/

def crossProb (guard : ℕ → Finset G → Prop) (z : ℕ → Finset G → Finset G → ℝ) :
    ℕ → ℕ → Finset G → ℝ → ℝ
  | 0, _, _, b => if b ≤ 0 then 1 else 0
  | k+1, i, s, b => if b ≤ 0 then 1 else if guard i s then
      step s (fun t => crossProb guard z k (i+1) t (b - z i s t))
    else 0

theorem maximal_exponential (guard : ℕ → Finset G → Prop)
    (z : ℕ → Finset G → Finset G → ℝ) (v : ℕ → ℝ)
    (hv : ∀ i, 0 ≤ v i) (k i : ℕ) (s : Finset G) (b : ℝ)
    (h : ∀ j, i ≤ j → j < i+k → ∀ u, guard j u →
      available u ≠ ∅ ∧ step u (z j u) ≤ 0 ∧
      step u (fun t => z j u t ^ 2) ≤ v j ∧
      ∀ x ∈ available u, |z j u (insert x u)| ≤ 1) :
    crossProb guard z k i s b ≤ exp (-b + ∑ l ∈ range k, v (i+l)) := by
  induction k generalizing i s b with
  | zero =>
    simp only [crossProb, range_zero, sum_empty, add_zero]
    split
    · exact one_le_exp_iff.mpr (by linarith)
    · exact (exp_pos _).le
  | succ k ih =>
    rw [crossProb]
    split
    · have hn : 0 ≤ ∑ l ∈ range (k+1), v (i+l) := sum_nonneg (fun _ _ => hv _)
      exact one_le_exp_iff.mpr (by linarith)
    split
    · rename_i hg
      obtain ⟨hq,hm,hs,hb⟩ := h i le_rfl (by omega) s hg
      let C := -b + ∑ l ∈ range k, v (i+1+l)
      have he : ∀ t, crossProb guard z k (i+1) t (b-z i s t) ≤ exp C * exp (z i s t) := by
        intro t
        rw [← exp_add]
        have hr := ih (i+1) t (b-z i s t) (fun l hl hl' => h l (by omega) (by omega))
        apply hr.trans_eq
        congr 1
        unfold C
        ring
      refine (show step s _ ≤ step s (fun t => exp C * exp (z i s t)) from run_mono he 1 s).trans ?_
      rw [step_scale (fun t => exp (z i s t))]
      refine (mul_le_mul_of_nonneg_left (exp_increment s (z i s) (v i) hq hm hs hb) (exp_pos C).le).trans_eq ?_
      rw [← exp_add, sum_range_succ']
      simp only [C,Nat.add_zero,Nat.add_right_comm i 1,add_assoc]
    · exact (exp_pos _).le

theorem crossProb_scale (guard : ℕ → Finset G → Prop) (z : ℕ → Finset G → Finset G → ℝ)
    (k i : ℕ) (s : Finset G) (b a : ℝ) (ha : 0 < a) :
    crossProb guard (fun j u t => a * z j u t) k i s (a*b) = crossProb guard z k i s b := by
  have aux : ∀ x : ℝ, a*x ≤ 0 ↔ x ≤ 0 := by
    intro x
    constructor
    · intro h
      by_contra! hx
      exact (not_lt.mpr h) (mul_pos ha hx)
    · exact mul_nonpos_of_nonneg_of_nonpos ha.le
  induction k generalizing i s b with
  | zero => simp only [crossProb, aux]
  | succ k ih =>
    simp only [crossProb, ← mul_sub, ih]
    have he := aux b
    simp only [he]

theorem maximal_variance (guard : ℕ → Finset G → Prop)
    (z : ℕ → Finset G → Finset G → ℝ) (v : ℕ → ℝ)
    (hv : ∀ i, 0 ≤ v i) (k i : ℕ) (s : Finset G) (b V J : ℝ)
    (hb : 0 < b) (hj : 0 < J) (hV : (∑ l ∈ range k, v (i+l)) ≤ V)
    (h : ∀ j, i ≤ j → j < i+k → ∀ u, guard j u →
      available u ≠ ∅ ∧ step u (z j u) ≤ 0 ∧
      step u (fun t => z j u t ^ 2) ≤ v j ∧
      ∀ x ∈ available u, |z j u (insert x u)| ≤ J) :
    crossProb guard z k i s b ≤ exp (-(b^2) / (4*V+2*b*J)) := by
  have hV0 : 0 ≤ V := (sum_nonneg (fun _ _ => hv _)).trans hV
  let a := b / (2*V + b*J)
  have ha : 0 < a := by unfold a; positivity
  have hJ : a*J ≤ 1 := by
    unfold a
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have haV : a * V ≤ b/2 := by
    unfold a
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hb (mul_pos hb hj)]
  rw [← crossProb_scale guard z k i s b a ha]
  refine (maximal_exponential guard _ (fun j => a^2*v j)
    (fun j => mul_nonneg (sq_nonneg a) (hv j)) k i s _ ?_).trans ?_
  · intro j hj' hjk u hu
    obtain ⟨hq,hm,hs,ht⟩ := h j hj' hjk u hu
    refine ⟨hq, ?_, ?_, ?_⟩
    · rw [step_scale (z j u)]
      exact mul_nonpos_of_nonneg_of_nonpos ha.le hm
    · simp only [mul_pow]
      rw [step_scale (fun t => z j u t ^ 2)]
      exact mul_le_mul_of_nonneg_left hs (sq_nonneg a)
    · intro x hx
      rw [abs_mul,abs_of_pos ha]
      exact (mul_le_mul_of_nonneg_left (ht x hx) ha.le).trans hJ
  · rw [exp_le_exp, ← mul_sum]
    have he : -(b^2) / (4*V + 2*b*J) = -(a*b)/2 := by
      unfold a
      rw [show 4*V + 2*b*J = 2*(2*V+b*J) by ring]
      field_simp
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left haV ha.le,
      mul_le_mul_of_nonneg_left hV (sq_nonneg a)]

def centered (f : ℕ → Finset G → Finset G → ℝ) (j : ℕ) (s t : Finset G) : ℝ :=
  f j s t - step s (f j s)

theorem centered_estimates (f : ℕ → Finset G → Finset G → ℝ)
    (j : ℕ) (s : Finset G) (J v : ℝ) (hq : available s ≠ ∅)
    (ha : ∀ x ∈ available s, |f j s (insert x s)| ≤ J)
    (hm : J * step s (fun t => |f j s t|) ≤ v) :
    step s (centered f j s) = 0 ∧
    step s (fun t => centered f j s t ^ 2) ≤ v ∧
    ∀ x ∈ available s, |centered f j s (insert x s)| ≤ 2*J := by
  have he : step s (centered f j s) = 0 := by
    unfold centered
    simp only [sub_eq_add_neg]
    rw [step_add (f j s) (fun _ => -step s (f j s)),step_const,add_neg_cancel]
  refine ⟨he,?_,?_⟩
  · have hsq : step s (fun t => f j s t ^ 2) ≤ v := by
      rw [← step_scale] at hm
      refine le_trans (step_mono hq ?_) hm
      intro x hx
      simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right (ha x hx) (abs_nonneg (f j s (insert x s)))
    let μ := step s (f j s)
    have hi : (fun t => centered f j s t ^ 2) =
        (fun t => (f j s t)^2 + (-2*μ) * f j s t + μ^2) := by
      funext t
      unfold centered μ
      ring
    rw [hi,step_add (fun t => (f j s t)^2 + (-2*μ)*f j s t) (fun _ => μ^2),
      step_const,step_add (fun t => (f j s t)^2) (fun t => (-2*μ)*f j s t),
      step_scale (f j s)]
    unfold μ
    nlinarith [sq_nonneg (step s (f j s))]
  · intro x hx
    have h1 : step s (f j s) ≤ J := by
      rw [← step_const s J]
      exact step_mono hq fun y hy => (abs_le.mp (ha y hy)).2
    have h2 : -J ≤ step s (f j s) := by
      rw [← step_const s (-J)]
      exact step_mono hq fun y hy => (abs_le.mp (ha y hy)).1
    unfold centered
    have h := abs_le.mp (ha x hx)
    rw [abs_le]
    constructor <;> linarith

theorem centered_maximal (guard : ℕ → Finset G → Prop)
    (f : ℕ → Finset G → Finset G → ℝ) (jump v : ℕ → ℝ)
    (hv : ∀ i, 0 ≤ v i) (k i : ℕ) (s : Finset G) (b V J : ℝ)
    (hb : 0 < b) (hj : 0 < J) (hV : (∑ l ∈ range k, v (i+l)) ≤ V)
    (h : ∀ j, i ≤ j → j < i+k → ∀ u, guard j u →
      available u ≠ ∅ ∧ jump j ≤ J ∧
      (∀ x ∈ available u, |f j u (insert x u)| ≤ jump j) ∧
      jump j * step u (fun t => |f j u t|) ≤ v j) :
    crossProb guard (centered f) k i s b ≤ exp (-(b^2) / (4*V+2*b*(2*J))) := by
  apply maximal_variance guard (centered f) v hv k i s b V (2*J) hb (by positivity) hV
  intro j hj' hjk u hu
  obtain ⟨hq, hJ, ha, hm⟩ := h j hj' hjk u hu
  obtain ⟨he, hs, ht⟩ := centered_estimates f j u (jump j) (v j) hq ha hm
  exact ⟨hq,he.le,hs,fun x hx => (ht x hx).trans (by linarith)⟩

/-! ## The logarithm of the open count -/

def openNoise (s t : Finset (ZMod N)) : ℝ :=
  ((available t).card : ℝ) - (available s).card + (if available s = ∅ then 0 else 1) +
    (∑ x ∈ available s, ((neighbors s x).card : ℝ)) / (available s).card

theorem open_centered (s t : Finset (ZMod N)) (a : ℝ) (hq : available s ≠ ∅) :
    centered (fun _ u v => a * (((available v).card : ℝ) - (available u).card)) 0 s t =
      a * openNoise s t := by
  unfold centered openNoise
  rw [step_scale (fun v => ((available v).card : ℝ) - (available s).card), drift hq, ite_eq_right_iff.mpr (fun h => (hq h).elim)]
  ring

def live (i : ℕ) (s : Finset (ZMod N)) : Prop := s.card = i ∧ available s ≠ ∅

/-- The signed difference from the exact integrated drift of the open count.
    The terminal transition is included. Either sign can be used. -/
theorem open_deviation (k : ℕ) (a b : ℝ) (ha : |a| = 1) (hb : 0 < b) :
    let J : ℝ := 3*k + 4
    crossProb live (fun _ s t => a * openNoise s t) k 0 (∅ : Finset (ZMod N)) b ≤
      exp (-(b^2) / (4*(k * J^2) + 2*b*(2*J))) := by
  intro J
  let f := fun (_ : ℕ) (s t : Finset (ZMod N)) =>
    a * (((available t).card : ℝ) - (available s).card)
  have hj : 0 < J := by unfold J; positivity
  have he : ∀ i (s t : Finset (ZMod N)), centered f i s t = a * openNoise s t := by
    intro i s t
    by_cases hq : available s = ∅
    · unfold centered f openNoise
      simp [step,hq]

    · exact open_centered s t a hq
  have hm : (fun (_ : ℕ) (s t : Finset (ZMod N)) => a * openNoise s t) = centered f := by
    funext i s t
    exact (he i s t).symm
  rw [hm]
  refine centered_maximal live f (fun _ => J) (fun _ => J^2) (fun _ => sq_nonneg _)
    k 0 ∅ b _ J hb hj ?_ ?_
  · simp
  intro i _ hik s hs
  obtain ⟨hs,hq⟩ := hs
  have hu : ∀ x ∈ available s, |f i s (insert x s)| ≤ J := by
    intro x hx
    have hr : ((available (insert x s)).card : ℝ) + 1 + (neighbors s x).card =
        (available s).card := by exact_mod_cast removed hx
    have hbound : ((neighbors s x).card : ℝ) ≤ 3*(k : ℝ)+3 := by
      exact_mod_cast (neighborhood_bound s x).trans (show 3*s.card+3 ≤ 3*k+3 by omega)
    unfold f J
    rw [abs_mul,ha,one_mul,abs_le]
    constructor <;> linarith
  refine ⟨hq,le_rfl,hu,?_⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_left ((step_mono (g := fun _ => J) hq hu).trans_eq
    (step_const s J)) hj.le

def logChange (s t : Finset (ZMod N)) : ℝ :=
  log ((available t).card : ℝ) - log ((available s).card : ℝ)

def deletion (s t : Finset (ZMod N)) : ℝ :=
  ((available s).card - ((available t).card : ℝ)) / (available s).card

def DegreeCap (δ : ℝ) (s : Finset (ZMod N)) : Prop :=
  available s ≠ ∅ ∧ ∀ x ∈ available s, 1 + ((neighbors s x).card : ℝ) ≤ δ * (available s).card

theorem deletion_bound (s : Finset (ZMod N)) {δ : ℝ} (h : DegreeCap δ s)
    {x : ZMod N} (hx : x ∈ available s) :
    0 ≤ deletion s (insert x s) ∧ deletion s (insert x s) ≤ δ := by
  have hc : 0 < ((available s).card : ℝ) := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h.1)
  have hr : ((available (insert x s)).card : ℝ) + 1 + (neighbors s x).card =
    (available s).card := by exact_mod_cast removed hx
  unfold deletion
  rw [le_div_iff₀ hc, div_le_iff₀ hc]
  constructor <;> linarith [h.2 x hx]

theorem log_remainder (s : Finset (ZMod N)) {δ : ℝ} (h : DegreeCap δ s) (hd : δ ≤ 1/2)
    {x : ZMod N} (hx : x ∈ available s) :
    let t := insert x s
    logChange s t ≤ -deletion s t ∧
      -deletion s t - 2*δ^2 ≤ logChange s t ∧ |logChange s t| ≤ 2*δ := by
  intro t
  have hc : 0 < ((available s).card : ℝ) := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h.1)
  obtain ⟨h0,h1⟩ := deletion_bound s h hx
  let z := deletion s t
  have hz : 0 ≤ z := h0
  have hz' : z ≤ δ := h1
  have hp : 0 < 1-z := by linarith
  have he : 1-z = (available t).card / ((available s).card : ℝ) := by
    unfold z deletion
    field_simp
    ring
  have ht : 0 < ((available t).card : ℝ) := by
    rw [he] at hp
    exact (div_pos_iff_of_pos_right hc).mp hp
  have hl : logChange s t = log (1-z) := by
    rw [he, log_div ht.ne' hc.ne']
    rfl
  have hi := log_le_sub_one_of_pos hp
  have hj := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hj
  have hb : (1-z)⁻¹-1 ≤ z + 2*δ^2 := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg (sq_nonneg δ) (show 0 ≤ 1 - 2*z by linarith),
      pow_le_pow_left₀ hz hz' 2]
  rw [hl,abs_le]
  change log (1-z) ≤ -z ∧ -z - 2*δ^2 ≤ log (1-z) ∧ - (2*δ) ≤ log (1-z) ∧ log (1-z) ≤ 2*δ
  refine ⟨by linarith, by linarith, ?_, by linarith⟩
  nlinarith [mul_nonneg (show 0 ≤ δ by linarith) (show 0 ≤ 1-2*δ by linarith)]

def meanHazard (s : Finset (ZMod N)) : ℝ :=
  (1 + (∑ x ∈ available s, ((neighbors s x).card : ℝ)) /
    (available s).card) / (available s).card

theorem log_drift (s : Finset (ZMod N)) {δ : ℝ} (h : DegreeCap δ s) (hd : δ ≤ 1/2) :
    |step s (logChange s) + meanHazard s| ≤ 2*δ^2 := by
  have hm : step s (fun t => -deletion s t) = -meanHazard s := by
    have he : (fun t => -deletion s t) = (fun t => (((available s).card : ℝ))⁻¹ *
        (((available t).card : ℝ) - (available s).card)) := by
      funext t
      unfold deletion
      rw [div_eq_mul_inv]
      ring
    rw [he, step_scale (fun t => ((available t).card : ℝ) - (available s).card), drift h.1]
    unfold meanHazard
    simp only [div_eq_mul_inv]
    ring
  have hu : step s (logChange s) ≤ -meanHazard s :=
    (step_mono (g := fun t => -deletion s t) h.1 fun _ hx =>
      (log_remainder s h hd hx).1).trans_eq hm
  have hl : step s (fun t => -deletion s t + -(2*δ^2)) ≤ step s (logChange s) :=
    step_mono h.1 fun _ hx => (log_remainder s h hd hx).2.1
  rw [step_add (fun t => -deletion s t) (fun _ => -(2*δ^2)), step_const, hm] at hl
  rw [abs_le]
  constructor <;> linarith

theorem log_deviation (k : ℕ) (s : Finset (ZMod N)) (a b δ : ℝ)
    (ha : |a| = 1) (hb : 0 < b) (hd : 0 < δ) (hδ : δ ≤ 1/2) :
    crossProb (fun _ => DegreeCap δ) (centered fun _ u t => a * logChange u t) k 0 s b ≤
      exp (-(b^2) / (4*(k * (2*δ)^2) + 2*b*(2*(2*δ)))) := by
  refine centered_maximal _ _ (fun _ => 2*δ) (fun _ => (2*δ)^2) (fun _ => sq_nonneg _)
    k 0 s b _ (2*δ) hb (by positivity) ?_ ?_
  · simp
  intro i _ _ u hu
  have hc : ∀ x ∈ available u, |a * logChange u (insert x u)| ≤ 2*δ := by
    intro x hx
    rw [abs_mul,ha,one_mul]
    exact (log_remainder u hu hδ hx).2.2
  refine ⟨hu.1,le_rfl,hc,?_⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_left ((step_mono (g := fun _ => 2*δ) hu.1 hc).trans_eq
    (step_const u (2*δ))) (by positivity)

/-! ## Ratio feedback and bounds on the nonlinear remainders -/

theorem reciprocal_first (x y q z : ℝ) (hz : 0 ≤ z) (h : z ≤ 1/2) :
    |y/(q*(1-z)) - x/q - ((y-x)/q + (x/q)*z)| ≤
      2*z*(|(y-x)/q| + |x/q| *z) := by
  have hp : 0 < 1-z := by linarith
  have he : y/(q*(1-z)) - x/q - ((y-x)/q + (x/q)*z) =
      z/(1-z) * ((y-x)/q + (x/q)*z) := by
    rw [div_mul_eq_div_div]
    by_cases hq : q = 0
    · simp [hq]
    field_simp
    ring
  rw [he,abs_mul,abs_of_nonneg (div_nonneg hz hp.le)]
  have hu : z/(1-z) ≤ 2*z := by
    rw [div_le_iff₀ hp]
    nlinarith
  have ha := abs_add_le ((y-x)/q) (x/q*z)
  rw [abs_mul,abs_of_nonneg hz] at ha
  exact mul_le_mul hu ha (abs_nonneg _) (by positivity)

theorem reciprocal_second (x y q z : ℝ) (hz : 0 ≤ z) (h : z ≤ 1/2) :
    |y/(q*(1-z))^2 - x/q^2 - ((y-x)/q^2 + 2*(x/q^2)*z)| ≤
      12*z*(|(y-x)/q^2| + |x/q^2| *z) := by
  have hp : 0 < 1-z := by linarith
  have hp' : 0 < (1-z)^2 := by positivity
  have he : y/(q*(1-z))^2 - x/q^2 - ((y-x)/q^2 + 2*(x/q^2)*z) =
      z/(1-z)^2 * ((2-z)*((y-x)/q^2) + (3-2*z)*(x/q^2)*z) := by
    rw [mul_pow, div_mul_eq_div_div]
    by_cases hq : q = 0
    · simp [hq]
    field_simp
    ring
  rw [he,abs_mul,abs_of_nonneg (div_nonneg hz hp'.le)]
  have hu : z/(1-z)^2 ≤ 4*z := by
    rw [div_le_iff₀ hp']
    have ht : 1 ≤ 4*(1-z)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ht hz]
  have ha := abs_add_le ((2-z)*((y-x)/q^2)) ((3-2*z)*(x/q^2)*z)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hz,abs_of_nonneg (show 0 ≤ 2-z by linarith),
    abs_of_nonneg (show 0 ≤ 3-2*z by linarith)] at ha
  have hb : (2-z)*|(y-x)/q^2| + (3-2*z)*|x/q^2| *z ≤
      3 * (|(y-x)/q^2| + |x/q^2| *z) := by
    nlinarith [abs_nonneg ((y-x)/q^2),mul_nonneg hz (abs_nonneg ((y-x)/q^2)),
      mul_nonneg (sq_nonneg z) (abs_nonneg (x/q^2))]
  refine (mul_le_mul hu (ha.trans hb) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring



def quotientError (X : Finset (ZMod N) → ℝ) (m : ℕ) (s t : Finset (ZMod N)) : ℝ :=
  X t / ((available t).card : ℝ)^m - X s / ((available s).card : ℝ)^m -
    ((X t-X s) / ((available s).card : ℝ)^m +
      (m : ℝ)*(X s / ((available s).card : ℝ)^m)*deletion s t)

theorem quotient_error_bound (X : Finset (ZMod N) → ℝ)
    (m : ℕ) (hm : m = 1 ∨ m = 2) (s : Finset (ZMod N))
    {δ : ℝ} (h : DegreeCap δ s) (hd : δ ≤ 1/2)
    {x : ZMod N} (hx : x ∈ available s) :
    let t := insert x s
    let q := ((available s).card : ℝ)
    |quotientError X m s t| ≤
      12*δ*(|(X t-X s)/q^m| + |X s/q^m| *δ) := by
  intro t q
  have hq : 0 < q := by
    unfold q
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h.1)
  have ht : ((available t).card : ℝ) = q*(1-deletion s t) := by
    change _ = q*(1-(q-((available t).card : ℝ))/q)
    field_simp
    ring
  have hz : 0 ≤ deletion s t ∧ deletion s t ≤ δ := deletion_bound s h hx
  have hp : 0 ≤ δ := hz.1.trans hz.2
  unfold quotientError
  rw [ht]
  rcases hm with rfl|rfl
  · simp only [pow_one,Nat.cast_one,one_mul]
    refine (reciprocal_first (X s) (X t) q (deletion s t) hz.1 (hz.2.trans hd)).trans ?_
    exact mul_le_mul (by linarith [hz.1,hz.2])
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz.2 (abs_nonneg _)))
      (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hz.1)) (by positivity)
  · simp only [Nat.cast_ofNat]
    refine (reciprocal_second (X s) (X t) q (deletion s t) hz.1 (hz.2.trans hd)).trans ?_
    exact mul_le_mul (by linarith [hz.2])
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz.2 (abs_nonneg _)))
      (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hz.1)) (by positivity)

theorem step_sub (s : Finset (ZMod N)) (f g : Finset (ZMod N) → ℝ) :
    step s (fun t => f t - g t) = step s f - step s g := by
  simpa only [run,neg_one_mul,sub_eq_add_neg] using run_linear f g (-1) 1 s

theorem step_div (s : Finset (ZMod N)) (f : Finset (ZMod N) → ℝ) (a : ℝ) :
    step s (fun t => f t / a) = step s f / a := by
  simpa only [div_eq_mul_inv,mul_comm] using step_scale f s a⁻¹

theorem mean_deletion {s : Finset (ZMod N)} (hq : available s ≠ ∅) :
    step s (deletion s) = meanHazard s := by
  have he : deletion s = fun t =>
      -(((available t).card : ℝ) - (available s).card) / (available s).card := by
    funext t
    simp [deletion]
  rw [he,step_div (s := s) (f := fun t => -(((available t).card : ℝ) - (available s).card))]
  have h := step_scale (fun t => ((available t).card : ℝ) - (available s).card) s (-1)
  simp only [neg_one_mul] at h
  rw [h,drift hq]
  unfold meanHazard
  ring

def ratio (X : Finset (ZMod N) → ℝ) (m : ℕ) (s : Finset (ZMod N)) : ℝ :=
  X s / ((available s).card : ℝ)^m

theorem ratio_drift (X : Finset (ZMod N) → ℝ) (m : ℕ)
    {s : Finset (ZMod N)} (hq : available s ≠ ∅) :
    step s (ratio X m) - ratio X m s =
      ((step s X - X s) + m*X s*meanHazard s) / ((available s).card : ℝ)^m +
        step s (quotientError X m s) := by
  let c := ((available s).card : ℝ)^m
  have hr : quotientError X m s = fun t =>
      (ratio X m t - ratio X m s) - ((X t-X s)/c + (m:ℝ)*(X s / c)*deletion s t) := rfl
  rw [hr,step_sub s (fun t => ratio X m t - ratio X m s)
    (fun t => (X t-X s)/c + (m:ℝ)*(X s/c)*deletion s t),
    step_sub s (ratio X m) (fun _ => ratio X m s), step_const,
    step_add (fun t => (X t-X s)/c) (fun t => (m:ℝ)*(X s/c)*deletion s t),
    step_div s (fun t => X t-X s),step_sub s X (fun _ => X s), step_const,
    step_scale (deletion s), mean_deletion hq]
  unfold c
  ring

theorem ratio_d2 (row : Finset (ZMod N × ZMod N))
    {s : Finset (ZMod N)} (hq : available s ≠ ∅) :
    step s (ratio (d2 row) 1) - ratio (d2 row) 1 s =
      (∑ p ∈ row, birth p.1 p.2 s) / ((available s).card : ℝ)^2 +
      (∑ p ∈ row, crossing p.1 p.2 s * (meanHazard s - hazard s {p.2})) /
        (available s).card + step s (quotientError (d2 row) 1 s) := by
  rw [ratio_drift _ _ hq,d2_drift _ hq]
  simp only [Nat.cast_one,one_mul,pow_one,mul_sub,sum_sub_distrib,← sum_mul]
  unfold d2
  ring

theorem ratio_d3 (row : Finset (ZMod N × ZMod N))
    {s : Finset (ZMod N)} (hq : available s ≠ ∅) :
    step s (ratio (twiceD3 row) 2) - ratio (twiceD3 row) 2 s =
      (∑ p ∈ row, inside p.1 p.2 s * (2*meanHazard s - hazard s {p.1,p.2})) /
        ((available s).card : ℝ)^2 + step s (quotientError (twiceD3 row) 2 s) := by
  rw [ratio_drift _ _ hq,d3_drift _ hq]
  simp only [Nat.cast_ofNat,mul_sub,sum_sub_distrib,← sum_mul]
  unfold twiceD3
  ring

/-! ## Uniform priorities and the true residual mixed process -/

def finish (f : Finset G → ℝ) (s : Finset G) := run f (Fintype.card G) s

theorem run_stable (f : Finset G → ℝ) (k l : ℕ) (s : Finset G)
    (h : (available s).card ≤ k) :
    run f (k+l) s = run f k s := by
  induction k generalizing s with
  | zero =>
    have he : available s = ∅ := card_eq_zero.mp (by omega)
    rw [zero_add, run]
    induction l with
    | zero => rfl
    | succ l ih => simp [run,step,he,ih]
  | succ k ih =>
    rw [Nat.succ_add,run,run]
    by_cases he : available s = ∅
    · simpa [step,he] using ih s (by simp [he])
    · apply average_congr he
      intro x hx
      apply ih
      have hr := removed hx
      omega

theorem finish_step (f : Finset G → ℝ) (s : Finset G) :
    finish f s = step s (finish f) :=
  (run_stable f (Fintype.card G) 1 s (card_le_univ _)).symm

theorem finish_when_empty (f : Finset G → ℝ) {s : Finset G} (he : available s = ∅) :
    finish f s = f s := by
  simpa [finish,run] using run_stable f 0 (Fintype.card G) s (by simp [he])

def scanNext (s : Finset G) (x : G) :=
  if x ∈ available s then insert x s else s

/-- Draw the next label uniformly without replacement, including inadmissible
    labels still in the deck. This samples a uniform ordering of the deck. -/
def scan (f : Finset G → ℝ) : ℕ → Finset G → Finset G → ℝ
  | 0, _, s => f s
  | k+1, d, s => if d = ∅ then f s else
      (∑ x ∈ d, scan f k (d.erase x) (scanNext s x)) / d.card

theorem scan_subset {s d : Finset G} (hd : available s ⊆ d) (x : G) :
    available (scanNext s x) ⊆ d.erase x := by
  intro y hy
  unfold scanNext at hy
  split at hy
  · rename_i hx
    obtain ⟨hy,hn,_⟩ := (transition hx y).mp hy
    exact mem_erase.mpr ⟨hn,hd hy⟩
  · rename_i hx
    exact mem_erase.mpr ⟨fun e => hx (e ▸ hy),hd hy⟩

theorem scan_step (f : Finset G → ℝ) (s d : Finset G) (hd : available s ⊆ d) :
    (∑ x ∈ d, finish f (scanNext s x)) = d.card * finish f s := by
  have h0 : (∑ x ∈ d \ available s, finish f (scanNext s x)) =
      ((d \ available s).card : ℝ) * finish f s := by
    have hh : ∀ x ∈ d \ available s, finish f (scanNext s x) = finish f s := by
      intro x hx
      simp [scanNext,(Finset.mem_sdiff.mp hx).2]
    rw [sum_congr rfl hh, sum_const, nsmul_eq_mul]
  have h1 : (∑ x ∈ available s, finish f (scanNext s x)) =
      (available s).card * finish f s := by
    by_cases he : available s = ∅
    · simp [he]
    have hh : ∀ x ∈ available s, finish f (scanNext s x) = finish f (insert x s) := by
      intro x hx
      simp [scanNext,hx]
    have hq : ((available s).card : ℝ) ≠ 0 := by
      exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he)
    have hr := finish_step f s
    simp only [step,he,↓reduceIte] at hr
    rw [sum_congr rfl hh, mul_comm]
    exact (div_eq_iff hq).mp hr.symm
  rw [← sum_sdiff hd,h0,h1,card_sdiff_of_subset hd,Nat.cast_sub (card_le_card hd)]
  ring

theorem priority_law (f : Finset G → ℝ) (k : ℕ) (d s : Finset G)
    (hk : d.card ≤ k) (hd : available s ⊆ d) :
    scan f k d s = finish f s := by
  induction k generalizing s d with
  | zero =>
    have he : available s = ∅ := card_eq_zero.mp (by have := card_le_card hd; omega)
    exact (finish_when_empty f he).symm
  | succ k ih =>
    rw [scan]
    split
    · rename_i he
      exact (finish_when_empty f (by simpa [he] using hd)).symm
    · rename_i he
      have hq : (d.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he)
      have hh : ∀ x ∈ d, scan f k (d.erase x) (scanNext s x) = finish f (scanNext s x) := by
        intro x hx
        apply ih _ _ _ (scan_subset hd x)
        have := card_erase_add_one hx
        omega
      rw [sum_congr rfl hh, scan_step f s d hd,mul_div_cancel_left₀ _ hq]

def Triple (x y z : G) : Prop := x+y=z ∨ x+z=y ∨ y+z=x

theorem mixed_update {s t : Finset G} {x : G} (hst : s ⊆ t) (ht : Legal t)
    (hx : x ∈ available s) :
    x ∈ available t ↔ x ∉ t ∧
      (∀ y ∈ t \ s, ¬ Conflict s x y) ∧
      (∀ y ∈ t \ s, ∀ z ∈ t \ s, y ≠ z → ¬ Triple x y z) := by
  have hxs := (mem_available.mp hx).2
  have hx0 : x ≠ 0 := fun h => no_zero hxs (by simp [←h])
  constructor
  · intro h
    obtain ⟨hn,hl⟩ := mem_available.mp h
    have hxt : x ∈ insert x t := mem_insert_self _ _
    refine ⟨hn,?_,?_⟩
    · intro y hy
      obtain ⟨hyt,hyn⟩ := Finset.mem_sdiff.mp hy
      have hs : insert y s ⊆ t := insert_subset hyt hst
      exact (pair_iff (mem_available.mpr ⟨hyn,legal_mono hs ht⟩) hx).mp
        (legal_mono (insert_subset_insert x hs) hl) |>.imp (by
          unfold Conflict
          rw [add_comm x y]
          tauto)
    · intro y hy z hz _
      have hyt := mem_insert_of_mem (b := x) (Finset.mem_sdiff.mp hy).1
      have hzt := mem_insert_of_mem (b := x) (Finset.mem_sdiff.mp hz).1
      rintro (e|e|e)
      · exact hl x hxt y hyt (e.symm ▸ hzt)
      · exact hl x hxt z hzt (e.symm ▸ hyt)
      · exact hl y hyt z hzt (e.symm ▸ hxt)
  · rintro ⟨hn,hpair,htr⟩
    have hh : ∀ a ∈ t, ∀ b ∈ t, ¬ Triple x a b := by
      intro a ha b hb
      by_cases hsa : a ∈ s
      · by_cases hsb : b ∈ s
        · have hu : x ∈ insert x s := mem_insert_self _ _
          have hv := mem_insert_of_mem (b := x) hsa
          have hw := mem_insert_of_mem (b := x) hsb
          rintro (e|e|e)
          · exact hxs x hu a hv (e.symm ▸ hw)
          · exact hxs x hu b hw (e.symm ▸ hv)
          · exact hxs a hv b hw (e.symm ▸ hu)
        · have hp := hpair b (Finset.mem_sdiff.mpr ⟨hb,hsb⟩)
          rintro (e|e|e)
          · exact hp (.inr (.inr (.inl (by rwa [←e,add_sub_cancel_left]))))
          · exact hp (.inl (by rwa [e]))
          · exact hp (.inr (.inl (by rwa [←e,add_sub_cancel_right])))
      · have ha' := Finset.mem_sdiff.mpr ⟨ha,hsa⟩
        have hp := hpair a ha'
        by_cases hsb : b ∈ s
        · rintro (e|e|e)
          · exact hp (.inl (by rwa [e]))
          · exact hp (.inr (.inr (.inl (by rwa [←e,add_sub_cancel_left]))))
          · exact hp (.inr (.inl (by rwa [←e,add_sub_cancel_left])))
        · by_cases hab : a = b
          · subst b
            have hc : x+a ≠ a := fun e => hx0 (add_right_cancel (by simpa using e : x+a=0+a))
            rintro (e|e|e)
            · exact hc e
            · exact hc e
            · exact hp (.inr (.inr (.inr (.inr e))))
          · exact htr _ ha' _ (Finset.mem_sdiff.mpr ⟨hb,hsb⟩) hab
    have hd : x+x ∉ t := by
      intro h
      have hn' : x+x ∉ s := fun e => hxs x (by simp) x (by simp) (mem_insert_of_mem e)
      exact hpair _ (Finset.mem_sdiff.mpr ⟨h,hn'⟩) (.inr (.inr (.inr (.inl rfl))))
    apply mem_available.mpr
    refine ⟨hn,?_⟩
    intro a ha b hb he
    simp only [mem_insert] at ha hb he
    have h0 := no_zero ht
    have h1 : ∀ u ∈ t, x+u ≠ x := by
      intro u hu e
      exact h0 ((add_left_cancel (by simpa using e : x+u=x+0)) ▸ hu)
    have h2 : x+x ≠ x := fun e => hx0 (add_left_cancel (by simpa using e : x+x=x+0))
    unfold Triple at hh
    unfold Legal at ht
    grind [add_comm]

def realAccept (s : Finset G) (x : G) : ℝ :=
  scan (indicator fun t => x ∈ t) (available s).card (available s) s

theorem available_card (s : Finset G) :
    (available s).card + s.card ≤ Fintype.card G := by
  have hd : Disjoint (available s) s := disjoint_left.mpr (fun _ hx => (mem_available.mp hx).1)
  rw [← card_union_of_disjoint hd]
  exact card_le_univ _

theorem real_root_sum (s : Finset G) (hs : Legal s) :
    remaining (Fintype.card G - s.card) s = ∑ x ∈ available s, realAccept s x := by
  rw [remaining_eq_sum s hs]
  apply sum_congr rfl
  intro x _
  unfold realAccept
  rw [priority_law _ _ _ _ le_rfl (by rfl)]
  have hk := available_card s
  have h := run_stable (indicator fun t => x ∈ t)
    (Fintype.card G - s.card) s.card s (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h
  exact h.symm

theorem restricted_last (guard : ℕ → Finset G → Prop) {f g : Finset G → ℝ}
    (k i : ℕ) (s : Finset G) (h : ∀ t, guard (i+k) t → f t ≤ g t) :
    restricted guard f k i s ≤ restricted guard g k i s := by
  induction k generalizing i s with
  | zero =>
    simp only [restricted]
    split
    · exact h s (by assumption)
    · exact le_rfl
  | succ k ih =>
    simp only [restricted]
    split
    · exact run_mono (fun u => ih (i+1) u (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h)) 1 s
    · exact le_rfl

/-- Pointwise positive excess of the real root acceptance over a deterministic
    reference bound. This is a function of the real finite process alone. -/
def excess (a : ℝ) (s : Finset G) : ℝ :=
  ∑ x ∈ available s, max 0 (realAccept s x - a)

theorem excess_bound {a : ℝ} {s : Finset G} (p : G → ℝ)
    (hp : ∀ x ∈ available s, 0 ≤ p x)
    (hc : ∀ x ∈ available s, realAccept s x ≤ a + p x) :
    excess a s ≤ ∑ x ∈ available s, p x := by
  apply sum_le_sum
  intro x hx
  exact max_le (hp _ hx) (by linarith [hc _ hx])

theorem guarded_root_bound (guard : ℕ → Finset G → Prop) (j : ℕ)
    (a Q : ℝ) (ha : 0 ≤ a) (hQ : 0 ≤ Q)
    (hg : ∀ t, guard j t → Legal t ∧ t.card = j ∧ ((available t).card : ℝ) ≤ Q) :
    restricted guard (remaining (Fintype.card G - j)) j 0 ∅ ≤
      Q*a + restricted guard (excess a) j 0 ∅ := by
  have hr : restricted guard (remaining (Fintype.card G - j)) j 0 ∅ ≤
      restricted guard (fun t => Q*a + 1 * excess a t) j 0 ∅ := by
    apply restricted_last
    intro t ht
    rw [Nat.zero_add] at ht
    obtain ⟨hl,he,hq⟩ := hg t ht
    rw [← he,real_root_sum t hl,one_mul]
    have hb : (∑ x ∈ available t, realAccept t x) ≤
        ∑ x ∈ available t, (a + max 0 (realAccept t x - a)) := by
      apply sum_le_sum
      intro x _
      linarith [le_max_right (0:ℝ) (realAccept t x - a)]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hb
    exact hb.trans (add_le_add (mul_le_mul_of_nonneg_right hq ha) le_rfl)
  rw [restricted_linear guard (fun _ => Q*a) (excess a), one_mul] at hr
  have hb := restricted_le guard (fun _ => Q*a) (fun _ => Q*a)
    (fun _ => mul_nonneg hQ ha) j 0 (fun _ _ => le_rfl) ∅
  rw [run_const] at hb
  exact hr.trans (add_le_add hb le_rfl)

/-! ## Concrete estimates sufficient for the terminal comparison -/

/-- The finite pushforward of a clock coupling. The three flags mean that
    the real root accepts, the ideal root accepts, and the comparison aborts. -/
structure Outcome where
  actual : Bool
  ideal : Bool
  abort : Bool
  deriving DecidableEq

structure RootCoupling (s : Finset G) (x : G) where
  support : Finset Outcome
  weight : Outcome → ℝ
  nonnegative : ∀ o ∈ support, 0 ≤ weight o
  total : ∑ o ∈ support, weight o = 1
  marginal : (∑ o ∈ support, if o.actual then weight o else 0) = realAccept s x
  agree : ∀ o ∈ support, o.abort = false → o.actual = o.ideal

variable {s : Finset G} {x : G}

def RootCoupling.reference (c : RootCoupling s x) : ℝ :=
  ∑ o ∈ c.support, if o.ideal then c.weight o else 0

def RootCoupling.failure (c : RootCoupling s x) : ℝ :=
  ∑ o ∈ c.support, if o.abort then c.weight o else 0

theorem RootCoupling.compare (c : RootCoupling s x) :
    realAccept s x ≤ c.reference + c.failure := by
  unfold reference failure
  rw [← c.marginal, ← sum_add_distrib]
  apply sum_le_sum
  intro o ho
  have hn := c.nonnegative o ho
  cases he : o.abort with
  | false => simp [c.agree o ho he]
  | true => split <;> split <;> simp [hn]

theorem coupled_root_bound (guard : ℕ → Finset G → Prop) (j : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (ideal loss : Finset G → G → ℝ)
    (hg : ∀ t, guard j t → Legal t ∧ t.card = j ∧
      (∑ x ∈ available t, ideal t x) ≤ B ∧
      ∀ x ∈ available t, ∃ c : RootCoupling t x,
        c.reference ≤ ideal t x ∧ c.failure ≤ loss t x) :
    restricted guard (remaining (Fintype.card G - j)) j 0 ∅ ≤
      B + restricted guard (fun t => ∑ x ∈ available t, loss t x) j 0 ∅ := by
  let L := fun t => ∑ x ∈ available t, loss t x
  have h : restricted guard (remaining (Fintype.card G - j)) j 0 ∅ ≤
      restricted guard (fun t => B + 1 * L t) j 0 ∅ := by
    apply restricted_last
    intro t ht
    rw [Nat.zero_add] at ht
    obtain ⟨hl,he,hi,hc⟩ := hg t ht
    rw [← he,real_root_sum t hl,one_mul]
    apply le_trans _ (add_le_add hi (le_refl (L t)))
    unfold L
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro y hy
    obtain ⟨c,h1,h2⟩ := hc y hy
    exact c.compare.trans (add_le_add h1 h2)
  rw [restricted_linear guard (fun _ => B) L,one_mul] at h
  have h0 := restricted_le guard (fun _ => B) (fun _ => B)
    (fun _ => hB) j 0 (fun _ _ => le_rfl) ∅
  rw [run_const] at h0
  exact h.trans (add_le_add h0 (le_refl _))

theorem sqrt_scale_limit :
    Tendsto (fun k => Real.sqrt (parameter k) / normScale k) atTop (nhds 0) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp parameter_top))
  apply h.congr'
  filter_upwards [parameter_top.eventually (eventually_gt_atTop 1)] with k hk
  have hp : 0 < parameter k := by linarith
  change 1 / Real.sqrt (Real.log (parameter k)) =
    Real.sqrt (parameter k) / Real.sqrt (parameter k * Real.log (parameter k))
  rw [Real.sqrt_mul hp.le, div_mul_eq_div_div, div_self (Real.sqrt_pos.mpr hp).ne']

theorem reference_scale_limit (r : ℕ → ℝ) (C : ℝ)
    (hsmall : Tendsto (fun k => r k / Real.log (parameter k)) atTop (nhds 0)) :
    Tendsto (fun k => (C * (r k / Real.log (parameter k)) * normScale k +
      Real.sqrt (parameter k)) / normScale k) atTop (nhds 0) := by
  have h := (hsmall.const_mul C).add sqrt_scale_limit
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [normScale_top.eventually (eventually_gt_atTop 0)] with k hk
  rw [add_div,mul_div_cancel_right₀ _ hk.ne']

/-- Concrete comparison budgets. The ideal mass has the order of the ODE
    integral, and the loss is averaged over guarded prefixes. Neither is
    assumed on discarded paths. Constructing the couplings with these bounds
    is a separate task. -/
theorem bennett_of_coupled_roots (r : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (C : ℝ) (hC : 0 ≤ C)
    (ideal loss : ∀ k, Finset (Residues k) → Residues k → ℝ)
    (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (hsmall : Tendsto (fun k => r k / Real.log (parameter k)) atTop (nhds 0))
    (hbad : Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅) atTop (nhds 0))
    (hc : ∀ᶠ k in atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ (∑ x ∈ available t, ideal k t x) ≤
         C * (r k / Real.log (parameter k)) * normScale k ∧
      ∀ x ∈ available t, ∃ c : RootCoupling t x,
        c.reference ≤ ideal k t x ∧ c.failure ≤ loss k t x)
    (hl : ∀ᶠ k in atTop, restricted (trackingGuard r g k)
      (fun t => ∑ x ∈ available t, loss k t x) (cutoff r k) 0 ∅ ≤ Real.sqrt (parameter k)) :
    Bennett := by
  apply bennett_of_tracking r g hr hsmall hbad
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (reference_scale_limit r C hsmall) ?_ ?_
  · apply Eventually.of_forall
    intro k
    apply div_nonneg _ (Real.sqrt_nonneg _)
    have hz := restricted_scale (trackingGuard r g k) (fun _ => 0) 0 (cutoff r k) 0 ∅
    simp only [zero_mul] at hz
    rw [← hz]
    exact restricted_mono _ (fun _ => remaining_nonneg _ _) _ _ _
  · filter_upwards [hr,hc,hl,parameter_top.eventually (eventually_gt_atTop 1)] with k hk hh hf hp
    have hB : 0 ≤ C * (r k / Real.log (parameter k)) * normScale k :=
      mul_nonneg (mul_nonneg hC (div_nonneg hk (Real.log_pos hp).le)) (Real.sqrt_nonneg _)
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    refine (coupled_root_bound (trackingGuard r g k) (cutoff r k) _ hB
      (ideal k) (loss k) ?_).trans (add_le_add le_rfl hf)
    intro t ht
    exact ⟨(hh t ht).1,ht.2 rfl,(hh t ht).2⟩

theorem ideal_mass_budget {n j q p d r : ℝ}
    (hn : 1 < n) (hr : 0 ≤ r) (hp : 0 < p)
    (hj : Real.sqrt (n * Real.log n)/2 ≤ j)
    (hd : d = 3*j*p) (hdegree : Real.log (1+d) ≤ 2*r)
    (hq : q ≤ 4*n*p) :
    q * (2*Real.log (1+d)/d) ≤
      12 * (r / Real.log n) * Real.sqrt (n * Real.log n) := by
  let S := Real.sqrt (n * Real.log n)
  have hn' : 0 < n := by linarith
  have hl := Real.log_pos hn
  have hs : 0 < S := Real.sqrt_pos.mpr (mul_pos hn' hl)
  have hs' : S^2 = n * Real.log n := Real.sq_sqrt (mul_pos hn' hl).le
  change S/2 ≤ j at hj
  have hj' : 0 < j := by linarith
  have hd' : 0 < d := by rw [hd]; positivity
  have hlog := Real.log_pos (show 1 < 1+d by linarith)
  apply le_trans (mul_le_mul_of_nonneg_right hq (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdegree (by norm_num : (0:ℝ) ≤ 2)) hd'.le)
    (show 0 ≤ 4*n*p by positivity))
  change _ ≤ 12 * (r / Real.log n) * S
  rw [hd]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left
    (show 4*n*Real.log n ≤ 9*S*j by nlinarith [mul_le_mul_of_nonneg_left hj hs.le]) hr]

theorem loss_mass_budget {n j q p d : ℝ}
    (hn : 1 ≤ Real.log n) (hn' : 0 < n) (hp : 0 < p)
    (hj : Real.sqrt (n * Real.log n)/2 ≤ j)
    (hd : d = 3*j*p) (hq : q ≤ 4*n*p) :
    q * (1/(4*d)) ≤ Real.sqrt n := by
  have hs := Real.sqrt_le_sqrt (show n ≤ n*Real.log n by nlinarith)
  have hj' : 0 < j := by linarith [Real.sqrt_pos.mpr hn']
  have hd' : 0 < d := by rw [hd]; positivity
  apply le_trans (mul_le_mul_of_nonneg_right hq (by positivity))
  rw [hd]
  field_simp
  nlinarith [Real.sq_sqrt hn'.le,
    mul_le_mul_of_nonneg_left (show Real.sqrt n ≤ 2*j by linarith) (Real.sqrt_nonneg n)]

def badRate (loss : Finset G → G → ℝ) (s : Finset G) : ℝ :=
  (∑ x ∈ available s, loss s x) / ((available s).card : ℝ)

theorem bad_rate_total (guard : ℕ → Finset G → Prop) (j : ℕ)
    (loss : Finset G → G → ℝ) (D Q : ℝ) (hq : 0 ≤ Q)
    (hg : ∀ s, guard j s → ((available s).card : ℝ) ≤ Q ∧
      ∀ x ∈ available s, 0 ≤ loss s x)
    (h : restricted guard (badRate loss) j 0 ∅ ≤ D) :
    restricted guard (fun t => ∑ x ∈ available t, loss t x) j 0 ∅ ≤ Q * D := by
  apply le_trans _ (mul_le_mul_of_nonneg_left h hq)
  rw [← restricted_scale]
  apply restricted_last
  intro t ht
  rw [Nat.zero_add] at ht
  obtain ⟨hc,hn⟩ := hg t ht
  by_cases he : available t = ∅
  · simp [badRate, he]
  have hp : ((available t).card : ℝ) ≠ 0 := by
    exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he)
  have hb : 0 ≤ badRate loss t := div_nonneg (sum_nonneg hn) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hb)
  unfold badRate
  rw [mul_div_cancel₀ _ hp]

theorem cutoff_half (r : ℕ → ℝ)
    (hsmall : Tendsto (fun k => r k / Real.log (parameter k)) atTop (nhds 0)) :
    ∀ᶠ k in atTop, normScale k / 2 ≤ (cutoff r k : ℝ) := by
  have hh : (1:ℝ)/2 < Real.sqrt (2/3) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/3),Real.sqrt_nonneg (2/3)]
  filter_upwards [(cutoff_limit r hsmall).eventually (lt_mem_nhds hh),
    normScale_top.eventually (eventually_gt_atTop 0)] with k h hk
  change 1/2 < (cutoff r k : ℝ) / normScale k at h
  linarith [(lt_div_iff₀ hk).mp h]

/-- A sufficient uniform-root bad-read bound of 1/(4d) after averaging
    over prefixes. No concentration of the conditional failure probability
    from one prefix to another is used. -/
theorem bennett_of_bad_read_rate
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (loss : ∀ k, Finset (Residues k) → Residues k → ℝ)
    (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (hsmall : Tendsto (fun k => r k / Real.log (parameter k)) atTop (nhds 0))
    (hscale : ∀ᶠ k in atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hbad : Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅) atTop (nhds 0))
    (hc : ∀ᶠ k in atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      ∀ x ∈ available t, ∃ c : RootCoupling t x,
        c.reference ≤ 2*Real.log (1+d k)/d k ∧ c.failure ≤ loss k t x)
    (hl : ∀ᶠ k in atTop, restricted (trackingGuard r g k)
      (badRate (loss k)) (cutoff r k) 0 ∅ ≤ 1/(4*d k)) :
    Bennett := by
  apply bennett_of_coupled_roots r g 12 (by norm_num)
    (fun k _ _ => 2*Real.log (1+d k)/d k) loss hr hsmall hbad
  · filter_upwards [hr, hscale, hc, cutoff_half r hsmall,
      parameter_top.eventually (eventually_gt_atTop 1)] with k h hk ht hj hn
    intro t hg
    obtain ⟨hlegal,hq,he⟩ := ht t hg
    refine ⟨hlegal,?_,he⟩
    rw [sum_const,nsmul_eq_mul]
    exact ideal_mass_budget hn h hk.1 hj hk.2.1 hk.2.2 hq
  · filter_upwards [hscale, hc, hl, cutoff_half r hsmall,
      parameter_top.eventually (eventually_gt_atTop 1),
      (Real.tendsto_log_atTop.comp parameter_top).eventually (eventually_ge_atTop 1)]
      with k hk ht he hj hn hl'
    have hp : 0 < parameter k := by linarith
    apply le_trans _ (loss_mass_budget hl' hp hk.1 hj hk.2.1 (le_refl _))
    refine bad_rate_total _ _ _ _ _ (mul_nonneg (by positivity) hk.1.le) ?_ he
    intro t hg
    obtain ⟨_,hq,hc'⟩ := ht t hg
    refine ⟨hq,?_⟩
    intro x hx
    obtain ⟨c,_,hf⟩ := hc' x hx
    apply le_trans _ hf
    apply sum_nonneg
    intro o ho
    split
    · exact c.nonnegative o ho
    · exact le_refl _

/-! ## Sibling survival and the collision budget -/

theorem sibling_integral_bound {s t d : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (hd : t ≤ d) :
    log (1+s) + (t-s)/(1+s) ≤ (1+log (1+d)) * ((1+t)/(1+s)) := by
  have h := log_le_log (show 0 < 1+s by linarith) (show 1+s ≤ 1+d by linarith)
  have hp := log_nonneg (show 1 ≤ 1+d by linarith)
  have hr : 1 ≤ (1+t)/(1+s) := by rw [le_div_iff₀ (by linarith : 0 < 1+s)]; linarith
  have hq : (t-s)/(1+s) ≤ (1+t)/(1+s) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hr hp]

/-- Only triples charge the sibling ratio. Inserting the missing ratios
    on graph steps can increase the product, which then telescopes. -/
theorem race_telescope (k : ℕ) (t : ℕ → ℝ) (triple : ℕ → Bool) (d : ℝ)
    (h : ∀ i, 0 ≤ t i) (hm : ∀ i, t (i+1) ≤ t i) (hd : t 0 ≤ d) :
    (∏ i ∈ range k, if triple i then (1+t i)/(1+t (i+1)) else 1) ≤ 1+d := by
  have hpos : ∀ i, 0 < 1+t i := fun i => by linarith [h i]
  have he : ∀ m, (∏ i ∈ range m, (1+t i)/(1+t (i+1))) = (1+t 0)/(1+t m) := by
    intro m
    induction m with
    | zero => simp [(hpos 0).ne']
    | succ m ih =>
      rw [prod_range_succ,ih,div_mul_div_cancel₀ (hpos m).ne']
  apply le_trans _ (show (∏ i ∈ range k, (1+t i)/(1+t (i+1))) ≤ 1+d by
    rw [he,div_le_iff₀ (hpos _)]
    nlinarith [mul_nonneg (show 0 ≤ 1+d by linarith [h 0]) (h k)])
  apply prod_le_prod₀
  · intro i _
    split
    · exact div_nonneg (hpos i).le (hpos (i+1)).le
    · norm_num
  · intro i _
    split
    · exact le_rfl
    · rw [le_div_iff₀ (hpos _)]
      linarith [hm i]

theorem depth_probability {d a : ℝ} (k m : ℕ) (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hk : exp 1 * a + ((m:ℝ)+1) * log (1+d) ≤ k) :
    (1+d)*a^k / (k.factorial : ℝ) ≤ 1 / (1+d)^m := by
  have hp : 0 < 1+d := by positivity
  have he := pow_div_factorial_le_exp (exp 1 * a) (by positivity) k
  rw [mul_pow,← exp_nat_mul,mul_one,mul_div_assoc] at he
  have hj : a^k / (k.factorial : ℝ) ≤ exp (exp 1*a-(k:ℝ)) := by
    rw [exp_sub, le_div_iff₀ (exp_pos _),mul_comm]
    exact he
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hj hp.le).trans ?_
  have hpow : (1+d)^m = exp (m * log (1+d)) := by rw [exp_nat_mul,exp_log hp]
  rw [hpow,one_div,← exp_neg,← exp_log hp,← exp_add,exp_log hp,exp_le_exp]
  linarith

theorem bad_rate_budget {d a ε : ℝ} (k : ℕ)
    (hd : 8 ≤ d) (ha : 0 ≤ a) (he : ε*d ≤ 1/8)
    (hk : exp 1 * a + 31 * log (1+d) ≤ k) :
    ε + (1+d)*a^k / (k.factorial : ℝ) ≤ 1/(4*d) := by
  have hp : 0 < d := by linarith
  have hlog := log_nonneg (show 1 ≤ 1+d by linarith)
  have htail := depth_probability k 2 hp.le ha (by norm_num; linarith)
  have h1 : 1 / (1+d)^2 ≤ 1/(8*d) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have h2 : ε ≤ 1/(8*d) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hh : 1/(4*d) = 1/(8*d)+1/(8*d) := by field_simp; ring
  linarith

/-- Parameter counts after a first collision. The last argument is the signed
    correction in sixths of a power of N, relative to ordinary labels. -/
inductive CertificateBudget (b c l : ℕ) : ℕ → ℕ → ℤ → Prop where
  | repeated (D : ℕ) (a : ℤ) (ha : a ≤ 1)
    (h : D ≤ l+c ∨ (D ≤ l+c+1 ∧ l+2 ≤ b)) :
    CertificateBudget b c l (b+2*c) D a
  | repeatedTwice (D : ℕ) (hc : 0 < c)
    (h : (D ≤ l+c ∧ l+1 ≤ b) ∨ D+1 ≤ l+c) :
    CertificateBudget b c l (b+2*c-1) D 0
  | externalOpposite (D : ℕ) (h : D ≤ l+c+1) :
    CertificateBudget b c l (b+2*c+1) D (-1)
  | internalOrFixed (D : ℕ) (a : ℤ) (ha : a ≤ 2) (h : D ≤ l+c) :
    CertificateBudget b c l (b+2*c+1) D a
  | newDouble (D : ℕ) (a : ℤ) (ha : a ≤ 1) (h : D ≤ l+c+1) :
    CertificateBudget b c l (b+2*c+2) D a

theorem certificate_exponent {b c l v D : ℕ} {a : ℤ} (hl : l ≤ b)
    (hp : CertificateBudget b c l v D a) :
    (D : ℝ) - ((v : ℝ) + l)/2 + (a : ℝ)/6 - 1/2 ≤ -1/6 := by
  have h : 6*(D : ℤ) - 3*((v : ℤ)+l) + a ≤ 2 := by
    cases hp <;> omega
  have h' : 6*(D : ℝ) - 3*((v : ℝ)+l) + (a : ℝ) ≤ 2 := by exact_mod_cast h
  linarith

end
end Response.SumFree

/-! ## Scalar flow and root survival for the mixed comparison -/

namespace Response.SumFree
open Real Set
noncomputable section

theorem interval_compare {f g df dg : ℝ → ℝ} {d : ℝ}
    (h0 : f 0 ≤ g 0)
    (hf : ∀ t ∈ Icc 0 d, HasDerivAt f (df t) t)
    (hg : ∀ t ∈ Icc 0 d, HasDerivAt g (dg t) t)
    (h : ∀ t ∈ Icc 0 d, df t ≤ dg t) :
    ∀ t ∈ Icc 0 d, f t ≤ g t := by
  intro t ht
  exact image_le_of_deriv_right_le_deriv_boundary (f' := df) (B' := dg)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    h0 (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx => h x (Ico_subset_Icc_self hx)) ht

def mixedRate (ρ : ℝ) (a : ℝ → ℝ) (t : ℝ) :=
  exp (-a t - ρ * (a t)^2)

structure MixedFlow (ρ d : ℝ) (a : ℝ → ℝ) : Prop where
  nonnegative : 0 ≤ ρ
  initial : a 0 = 0
  derivative : ∀ t ∈ Icc 0 d, HasDerivAt a (mixedRate ρ a t) t

variable {ρ d : ℝ} {a : ℝ → ℝ}

theorem MixedFlow.bounds (h : MixedFlow ρ d a) :
    ∀ t ∈ Icc 0 d, 0 ≤ a t ∧ a t ≤ log (1+t) := by
  intro t ht
  constructor
  · exact interval_compare (f := fun _ => 0) (df := fun _ => 0)
      h.initial.ge (fun x _ => hasDerivAt_const x 0) h.derivative
      (fun _ _ => (exp_pos _).le) t ht
  · rw [le_log_iff_exp_le (by linarith [ht.1] : 0 < 1+t)]
    refine interval_compare (f := fun t => exp (a t)) (g := fun t => 1+t)
      (df := fun t => exp (a t) * mixedRate ρ a t) (dg := fun _ => 1)
      (by simp [h.initial]) (fun x hx => (h.derivative x hx).exp)
      (fun x _ => (hasDerivAt_id' x).const_add 1) ?_ t ht
    intro x _
    unfold mixedRate
    rw [← exp_add,exp_le_one_iff]
    linarith [mul_nonneg h.nonnegative (sq_nonneg (a x))]

theorem MixedFlow.inverse_derivative (h : MixedFlow ρ d a) (t : ℝ) (ht : t ∈ Icc 0 d) :
    HasDerivAt (fun x => exp (a x + ρ*(a x)^2)) (1+2*ρ*a t) t := by
  have ha := h.derivative t ht
  have he := (ha.add ((ha.mul ha).const_mul ρ)).exp
  simp only [← sq] at he
  convert he using 1
  unfold mixedRate
  have h1 : exp (a t + ρ*(a t)^2) * exp (-a t - ρ*(a t)^2) = 1 := by
    rw [← exp_add, show a t + ρ*(a t)^2 + (-a t - ρ*(a t)^2) = 0 by ring, exp_zero]
  linear_combination -(1+2*ρ*a t)*h1

theorem MixedFlow.survival (h : MixedFlow ρ d a) (t : ℝ) (ht : t ∈ Icc 0 d) :
    1/(1+(1+2*ρ*log (1+d))*t) ≤ mixedRate ρ a t ∧ mixedRate ρ a t ≤ 1/(1+t) := by
  let f := fun x => exp (a x + ρ*(a x)^2)
  let C := 1+2*ρ*log (1+d)
  have hf : ∀ x ∈ Icc 0 d, HasDerivAt f (1+2*ρ*a x) x := h.inverse_derivative
  have hlow : 1+t ≤ f t := by
    refine interval_compare (f := fun x => 1+x) (df := fun _ => 1)
      (by simp [f,h.initial]) (fun x _ => (hasDerivAt_id' x).const_add 1) hf ?_ t ht
    intro x hx
    exact le_add_of_nonneg_right (mul_nonneg (by linarith [h.nonnegative]) (h.bounds x hx).1)
  have hupp : f t ≤ 1+C*t := by
    refine interval_compare (g := fun x => 1+C*x) (dg := fun _ => C)
      (by simp [f,h.initial]) hf ?_ ?_ t ht
    · intro x _
      simpa using ((hasDerivAt_id' x).const_mul C).const_add 1
    · intro x hx
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((h.bounds x hx).2.trans (log_le_log (by linarith [hx.1]) (by linarith [hx.2])))
        (by linarith [h.nonnegative]))
  have he : mixedRate ρ a t = 1/f t := by
    unfold mixedRate f
    rw [one_div, ← exp_neg, neg_add,sub_eq_add_neg]
  rw [he]
  exact ⟨one_div_le_one_div_of_le (exp_pos _) hupp,
    one_div_le_one_div_of_le (by linarith [ht.1]) hlow⟩

theorem MixedFlow.root_budget (h : MixedFlow ρ d a) (hd : 0 < d)
    (F f : ℝ → ℝ) (h0 : F 0 = 0)
    (hf : ∀ t ∈ Icc 0 d, HasDerivAt F (f t) t)
    (hb : ∀ t ∈ Icc 0 d, f t ≤ 2*mixedRate ρ a t) :
    F d / d ≤ 2*log (1+d)/d := by
  have ht : d ∈ Icc 0 d := ⟨hd.le,le_rfl⟩
  have hh := interval_compare (g := fun x => 2*a x) (dg := fun x => 2*mixedRate ρ a x)
    (by simp [h0,h.initial]) hf (fun x hx => (h.derivative x hx).const_mul 2) hb d ht
  exact div_le_div_of_nonneg_right (hh.trans (by linarith [(h.bounds d ht).2])) hd.le

end
end Response.SumFree

/-! ## Deferred decisions and the law of a stopped search -/

namespace Response.SumFree
open Finset
noncomputable section

/-- A finite adaptive read strategy. A leaf can record any output, including
    the complete transcript and whether the first repeated label was reached. -/
inductive ClockRead (L V A : Type*) where
  | done : A → ClockRead L V A
  | ask : L → (V → ClockRead L V A) → ClockRead L V A

namespace ClockRead
variable {L V A : Type*} [DecidableEq L]

def fresh : ClockRead L V A → Finset L → Prop
  | .done _, _ => True
  | .ask x next, used => x ∉ used ∧ ∀ v, (next v).fresh (insert x used)

def evaluate (table : L → V) : ClockRead L V A → A
  | .done a => a
  | .ask x next => (next (table x)).evaluate table

theorem unchanged (p : ClockRead L V A) (used : Finset L) (h : p.fresh used)
    (table : L → V) (x : L) (v : V) (hx : x ∈ used) :
    p.evaluate (Function.update table x v) = p.evaluate table := by
  induction p generalizing used with
  | done => rfl
  | ask y next ih =>
    have hne : y ≠ x := fun e => h.1 (e.symm ▸ hx)
    rw [evaluate,evaluate,Function.update_of_ne hne]
    exact ih _ _ (h.2 _) (mem_insert_of_mem hx)

variable [Fintype V] [Nonempty V]
def draw (payoff : A → ℝ) : ClockRead L V A → ℝ
  | .done a => payoff a
  | .ask _ next => (∑ v, (next v).draw payoff) / Fintype.card V

variable [Fintype L]

def average (payoff : A → ℝ) (p : ClockRead L V A) : ℝ :=
  (∑ table : L → V, payoff (p.evaluate table)) / Fintype.card (L → V)

def swapClock (x : L) (a : (L → V) × V) : (L → V) × V :=
  (Function.update a.1 x a.2, a.1 x)

omit [Fintype V] [Nonempty V] [Fintype L] in
theorem swapClock_twice (x : L) : Function.Involutive (swapClock (V := V) x) := by
  rintro ⟨table,v⟩
  simp [swapClock]

theorem deferred (p : ClockRead L V A) (used : Finset L) (h : p.fresh used)
    (payoff : A → ℝ) : p.average payoff = p.draw payoff := by
  have hc : (Fintype.card (L → V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hv : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  induction p generalizing used with
  | done a =>
    simp [average, evaluate, draw]
  | ask x next ih =>
    let f := fun a : (L → V) × V => payoff ((next (a.1 x)).evaluate a.1)
    let g := fun a : (L → V) × V => payoff ((next a.2).evaluate a.1)
    have hsum := Fintype.sum_bijective (swapClock (V := V) x) (swapClock_twice x).bijective f g
      (by
        rintro ⟨table,v⟩
        unfold f g swapClock
        simp only
        rw [unchanged _ _ (h.2 _) table x v (mem_insert_self _ _)])
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm (f := fun table v => g (table,v))] at hsum
    simp only [f,g,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hsum
    have hh : ∀ v, (next v).draw payoff = (next v).average payoff := fun v => (ih v _ (h.2 v)).symm
    rw [draw]
    simp only [hh,average,evaluate,div_eq_mul_inv,← sum_mul,← hsum]
    field_simp

variable {L' : Type*}
def relabel (f : L → L') : ClockRead L V A → ClockRead L' V A
  | .done a => .done a
  | .ask x next => .ask (f x) (fun v => (next v).relabel f)

omit [DecidableEq L] [Nonempty V] [Fintype L] in
theorem draw_relabel (p : ClockRead L V A) (f : L → L') (payoff : A → ℝ) :
    (p.relabel f).draw payoff = p.draw payoff := by
  induction p with
  | done => rfl
  | ask x next ih => simp only [relabel,draw,ih]

/-- The map from occurrences to real vertices need not be globally injective.
    Freshness is checked only along the realized branches before abort. -/
theorem same_transcript [DecidableEq L'] [Fintype L'] (p : ClockRead L V A)
    (f : L → L') (hp : p.fresh ∅) (hf : (p.relabel f).fresh ∅) (payoff : A → ℝ) :
    (p.relabel f).average payoff = p.average payoff := by
  rw [deferred _ _ hf,deferred _ _ hp,draw_relabel]

omit [DecidableEq L] [Fintype V] [Nonempty V] [Fintype L] in
theorem relabel_evaluate (p : ClockRead L V A) (f : L → L') (table : L' → V) :
    (p.relabel f).evaluate table = p.evaluate (table ∘ f) := by
  induction p with
  | done => rfl
  | ask x next ih => simp only [relabel,evaluate,ih,Function.comp_apply]

omit [DecidableEq L] [Fintype L] [Nonempty V] [Fintype V] in
theorem fresh_swap [DecidableEq L'] (p : ClockRead L V A) (f : L → L')
    (used : Finset L') (h : (p.relabel f).fresh used) (e : L' ≃ L') :
    (p.relabel (e ∘ f)).fresh (used.image e) := by
  induction p generalizing used with
  | done => trivial
  | ask x next ih =>
    simp only [relabel,fresh,Function.comp_apply] at h ⊢
    refine ⟨?_,?_⟩
    · intro hm
      obtain ⟨y,hy,he⟩ := mem_image.mp hm
      exact h.1 ((e.injective he) ▸ hy)
    · intro v
      simpa [image_insert] using ih v _ (h.2 v)

variable [DecidableEq L'] [Fintype L']

def Symmetric (w : (L' → V) → ℝ) (used : Finset L') : Prop :=
  ∀ x ∉ used, ∀ y ∉ used, ∀ table, w (table ∘ Equiv.swap x y) = w table

omit [Fintype L'] [Fintype V] [Nonempty V] in
theorem condition_symmetric {w : (L' → V) → ℝ} {used : Finset L'}
    (h : Symmetric w used) (x : L') (v : V) [DecidableEq V] :
    Symmetric (fun table => if table x = v then w table else 0) (insert x used) := by
  intro a ha b hb table
  simp only [mem_insert,not_or] at ha hb
  simp only [h a ha.2 b hb.2,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne
    (Ne.symm ha.1) (Ne.symm hb.1)]

omit [Nonempty V] in
theorem split_value (u : L') (w : (L' → V) → ℝ)
    (F : V → (L' → V) → ℝ) [DecidableEq V] :
    (∑ table, w table * F (table u) table) =
      ∑ v, ∑ table, (if table u = v then w table else 0) * F v table := by
  rw [sum_comm (f := fun v table => (if table u = v then w table else 0) * F v table)]
  apply Fintype.sum_congr
  intro table
  simp [ite_mul]

omit [Fintype L] [DecidableEq L] [Nonempty V] in
theorem symmetric_read [DecidableEq V] (p : ClockRead L V A) (payoff : A → ℝ)
    (f g : L → L') (used : Finset L') (w : (L' → V) → ℝ)
    (hf : (p.relabel f).fresh used) (hg : (p.relabel g).fresh used)
    (hw : Symmetric w used) :
    (∑ table : L' → V, w table * payoff ((p.relabel f).evaluate table)) =
    ∑ table : L' → V, w table * payoff ((p.relabel g).evaluate table) := by
  induction p generalizing g used w with
  | done => rfl
  | ask x next ih =>
    let e := Equiv.swap (f x) (g x)
    have he : e (g x) = f x := Equiv.swap_apply_right _ _
    have hf' : f x ∉ used := hf.1
    have hg' : g x ∉ used := hg.1
    have hu : used.image e = used := by
      have hfix : ∀ y ∈ used, e y = y := fun y hy =>
        Equiv.swap_apply_of_ne_of_ne (fun a => hf' (a ▸ hy)) (fun a => hg' (a ▸ hy))
      exact (image_congr hfix).trans image_id
    have hinv : Function.Involutive (fun table : L' → V => table ∘ e) := by
      intro table
      funext y
      simp [e]
    let P := ClockRead.ask x next
    have hs :
        (∑ table : L' → V, w table * payoff ((P.relabel (e ∘ g)).evaluate table)) =
        ∑ table : L' → V, w table * payoff ((P.relabel g).evaluate table) := by
      apply Fintype.sum_bijective _ hinv.bijective
      intro table
      rw [hw (f x) hf' (g x) hg' table, relabel_evaluate,relabel_evaluate]
      rfl
    apply Eq.trans _ hs
    unfold P
    simp only [relabel,evaluate,Function.comp_apply,he]
    rw [split_value (f x) w (fun v table => payoff (((next v).relabel f).evaluate table)),
        split_value (f x) w (fun v table => payoff (((next v).relabel (e ∘ g)).evaluate table))]
    apply Fintype.sum_congr
    intro v
    apply ih v _ _ _ (hf.2 v) _ (condition_symmetric hw (f x) v)
    have hr := fresh_swap (next v) g _ (hg.2 v) e
    rwa [image_insert,hu,he] at hr

omit [Fintype L] [DecidableEq L] [Nonempty V] in
theorem rank_read [DecidableEq V] (p : ClockRead L V A) (payoff : A → ℝ)
    (f g : L → L') (hf : (p.relabel f).fresh ∅) (hg : (p.relabel g).fresh ∅) :
    let w := fun table : L' → V => by
      classical
      exact if Function.Injective table then (1:ℝ) else 0
    (∑ table : L' → V, w table * payoff ((p.relabel f).evaluate table)) =
    ∑ table : L' → V, w table * payoff ((p.relabel g).evaluate table) := by
  classical
  intro w
  apply symmetric_read p payoff f g ∅ w hf hg
  intro x _ y _ table
  have he : Function.Injective (table ∘ Equiv.swap x y) ↔ Function.Injective table := by
    constructor
    · intro h a b h1
      have ht := h (a₁ := Equiv.swap x y a) (a₂ := Equiv.swap x y b) (by simpa using h1)
      exact (Equiv.swap x y).injective ht
    · exact fun h => h.comp (Equiv.swap x y).injective
  unfold w
  simp only [he]

end ClockRead

variable {Ω : Type*} [Fintype Ω]

def mass (ω : Ω → Outcome) (w : Ω → ℝ) (o : Outcome) : ℝ :=
  ∑ i, if ω i = o then w i else 0

theorem push_mass (ω : Ω → Outcome) (w : Ω → ℝ) (p : Outcome → ℝ) :
    ∑ o ∈ univ.image ω, mass ω w o * p o = ∑ i, w i * p (ω i) := by
  simp only [mass,sum_mul]
  rw [sum_comm]
  apply Fintype.sum_congr
  intro i
  simp [ite_mul]

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {s : Finset G} {x : G}

def pushCoupling (ω : Ω → Outcome) (w : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (ha : ∑ i, w i * (if (ω i).actual then 1 else 0) = realAccept s x)
    (he : ∀ i, (ω i).abort = false → (ω i).actual = (ω i).ideal) :
    RootCoupling s x where
  support := univ.image ω
  weight := mass ω w
  nonnegative o _ := by
    apply sum_nonneg
    intro i _
    split
    · exact hw i
    · exact le_rfl
  total := by simpa using (push_mass ω w (fun _ => 1)).trans (by simpa using ht)
  marginal := by simpa [mul_ite] using (push_mass ω w (fun o => if o.actual then 1 else 0)).trans ha
  agree := by
    intro o ho
    obtain ⟨i,_,rfl⟩ := mem_image.mp ho
    exact he i


def successful : Option Bool → ℝ
  | some true => 1
  | _ => 0

def aborted : Option Bool → ℝ
  | none => 1
  | _ => 0

/-- Transfer a stopped search from fresh occurrence slots to fresh real slots.
    An aborted search contributes zero to the reference decision. Its abort
    probability is preserved exactly. Both are evaluated in the ideal model. -/
theorem stopped_clock_coupling {L I V : Type*} [DecidableEq I] [Fintype I] [Fintype V]
    [DecidableEq V] (p : ClockRead L V (Option Bool)) (occ real : L → I)
    (ho : (p.relabel occ).fresh ∅) (hr : (p.relabel real).fresh ∅)
    (w : (I → V) → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hsym : ClockRead.Symmetric w ∅)
    (actual : (I → V) → Bool)
    (ha : ∑ i, w i * (if actual i then 1 else 0) = realAccept s x)
    (he : ∀ i b, (p.relabel real).evaluate i = some b → actual i = b) :
    ∃ c : RootCoupling s x,
      c.reference = ∑ i, w i * successful ((p.relabel occ).evaluate i) ∧
      c.failure = ∑ i, w i * aborted ((p.relabel occ).evaluate i) := by
  let out := fun i : I → V => (p.relabel real).evaluate i
  let ω := fun i => Outcome.mk (actual i) ((out i).getD false) (out i).isNone
  have hagree : ∀ i, (ω i).abort = false → (ω i).actual = (ω i).ideal := by
    intro i h
    change (out i).isNone = false at h
    change actual i = (out i).getD false
    cases hh : out i with
    | none => simp [hh] at h
    | some b => exact he i b hh
  refine ⟨pushCoupling ω w hw ht ha hagree,?_,?_⟩
  · apply Eq.trans _ (ClockRead.symmetric_read p successful real occ ∅ w hr ho hsym)
    have hc := push_mass ω w (fun o => if o.ideal then 1 else 0)
    have hp : ∀ i, (if (ω i).ideal then (1:ℝ) else 0) = successful (out i) := by
      intro i
      change (if (out i).getD false then (1:ℝ) else 0) = successful (out i)
      rcases out i with _ | (_|_) <;> rfl
    simp only [hp] at hc
    simpa [RootCoupling.reference, pushCoupling, mul_ite, out] using hc
  · apply Eq.trans _ (ClockRead.symmetric_read p aborted real occ ∅ w hr ho hsym)
    have hc := push_mass ω w (fun o => if o.abort then 1 else 0)
    have hp : ∀ i, (if (ω i).abort then (1:ℝ) else 0) = aborted (out i) := by
      intro i
      change (if (out i).isNone then (1:ℝ) else 0) = aborted (out i)
      cases out i <;> rfl
    simp only [hp] at hc
    simpa [RootCoupling.failure, pushCoupling, mul_ite, out] using hc

end
end Response.SumFree

/-! ## Real priority marginal under exchangeable rankings -/

namespace Response.SumFree
open Finset
noncomputable section
variable {G I V : Type*} [DecidableEq G] [DecidableEq I] [LinearOrder V]

def earliest (d : Finset G) (hd : d.Nonempty) (r : G → V) :=
  Classical.choose (exists_min_image d r hd)

omit [DecidableEq G] in
theorem earliest_spec (d : Finset G) (hd : d.Nonempty) (r : G → V) :
    earliest d hd r ∈ d ∧ ∀ y ∈ d, r (earliest d hd r) ≤ r y :=
  Classical.choose_spec (exists_min_image d r hd)

theorem earliest_swap (d : Finset G) (hd : d.Nonempty) {x y : G}
    (hx : x ∈ d) (hy : y ∈ d) (e : G → I) (he : Function.Injective e)
    (r : I → V) (hr : Function.Injective r) :
    earliest d hd ((r ∘ Equiv.swap (e x) (e y)) ∘ e) =
      Equiv.swap x y (earliest d hd (r ∘ e)) := by
  have hm : ∀ a ∈ d, Equiv.swap x y a ∈ d := by
    intro a ha
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  have eq : (r ∘ Equiv.swap (e x) (e y)) ∘ e = (r ∘ e) ∘ Equiv.swap x y := by
    funext a
    simp only [Function.comp_apply, Equiv.swap_apply_def, he.eq_iff]
    split_ifs <;> rfl
  rw [eq]
  let u := earliest d hd (r ∘ e)
  let v := earliest d hd ((r ∘ e) ∘ Equiv.swap x y)
  have hu := earliest_spec d hd (r ∘ e)
  have hv := earliest_spec d hd ((r ∘ e) ∘ Equiv.swap x y)
  have hc : (r ∘ e) (Equiv.swap x y v) ≤ (r ∘ e) u := by
    simpa [v,u] using hv.2 _ (hm _ hu.1)
  have hf : (r ∘ e) u ≤ (r ∘ e) (Equiv.swap x y v) := hu.2 _ (hm _ hv.1)
  have h := (hr.comp he) (hc.antisymm hf)
  exact (Equiv.swap x y).injective (by rw [Equiv.swap_apply_self]; exact h)

def DeckLaw (e : G → I) (w : (I → V) → ℝ) (d : Finset G) : Prop :=
  (∀ r, w r ≠ 0 → Function.Injective r) ∧
  ∀ x ∈ d, ∀ y ∈ d, ∀ r, w (r ∘ Equiv.swap (e x) (e y)) = w r

def firstMass (e : G → I) (w : (I → V) → ℝ) (d : Finset G) (hd : d.Nonempty)
    (x : G) (r : I → V) : ℝ :=
  if earliest d hd (r ∘ e) = x then w r else 0

theorem next_law (e : G → I) (he : Function.Injective e) (w : (I → V) → ℝ)
    (d : Finset G) (hd : d.Nonempty) (h : DeckLaw e w d) (x : G) :
    DeckLaw e (firstMass e w d hd x) (d.erase x) := by
  constructor
  · intro r hr
    apply h.1
    intro hn
    simp [firstMass,hn] at hr
  intro a ha b hb r
  obtain ⟨hna,ha⟩ := mem_erase.mp ha
  obtain ⟨hnb,hb⟩ := mem_erase.mp hb
  unfold firstMass
  rw [h.2 a ha b hb]
  by_cases hw : w r = 0
  · simp [hw]
  rw [earliest_swap d hd ha hb e he r (h.1 r hw)]
  have hx := Equiv.swap_apply_of_ne_of_ne (Ne.symm hna) (Ne.symm hnb)
  have hh : ∀ u, Equiv.swap a b u = x ↔ u = x := fun u => by
    exact (show Equiv.swap a b u = x ↔ Equiv.swap a b u = Equiv.swap a b x by rw [hx]).trans
      (Equiv.swap a b).injective.eq_iff
  simp only [hh]

variable [Fintype I] [Fintype V]

theorem first_mass_eq (e : G → I) (he : Function.Injective e) (w : (I → V) → ℝ)
    (d : Finset G) (hd : d.Nonempty) (h : DeckLaw e w d) {x y : G}
    (hx : x ∈ d) (hy : y ∈ d) :
    (∑ r, firstMass e w d hd x r) = ∑ r, firstMass e w d hd y r := by
  have hh : Function.Involutive (fun r : I → V => r ∘ Equiv.swap (e x) (e y)) := by
    intro r
    funext i
    simp
  apply Fintype.sum_bijective _ hh.bijective
  intro r
  unfold firstMass
  rw [h.2 x hx y hy]
  by_cases hw : w r = 0
  · simp [hw]
  rw [earliest_swap d hd hx hy e he r (h.1 r hw)]
  have ht : ∀ a, Equiv.swap x y a = y ↔ a = x := fun a =>
    (show Equiv.swap x y a = y ↔ Equiv.swap x y a = Equiv.swap x y x by
      rw [Equiv.swap_apply_left]).trans (Equiv.swap x y).injective.eq_iff
  simp only [ht]

theorem first_uniform (e : G → I) (he : Function.Injective e) (w : (I → V) → ℝ)
    (d : Finset G) (hd : d.Nonempty) (h : DeckLaw e w d) {x : G} (hx : x ∈ d) :
    (∑ r, firstMass e w d hd x r) = (∑ r, w r) / d.card := by
  have hc : (d.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hd
  rw [eq_div_iff hc, mul_comm, ← nsmul_eq_mul, ← sum_const]
  have hi : ∀ y ∈ d, (∑ r, firstMass e w d hd x r) = ∑ r, firstMass e w d hd y r :=
    fun _ hy => first_mass_eq e he w d hd h hx hy
  rw [sum_congr rfl hi,sum_comm]
  apply Fintype.sum_congr
  intro r
  simp [firstMass,(earliest_spec d hd (r ∘ e)).1]

variable [AddCommGroup G] [Fintype G]

def play (r : G → V) : ℕ → Finset G → Finset G → Finset G
  | 0, _, s => s
  | k+1, d, s => if hd : d.Nonempty then
      let x := earliest d hd r
      play r k (d.erase x) (scanNext s x)
    else s

theorem rank_scan (e : G → I) (he : Function.Injective e) (w : (I → V) → ℝ)
    (f : Finset G → ℝ) (k : ℕ) (d s : Finset G) (h : DeckLaw e w d) :
    (∑ r, w r * f (play (r ∘ e) k d s)) = (∑ r, w r) * scan f k d s := by
  induction k generalizing d s w with
  | zero => simp [scan,play,sum_mul]
  | succ k ih =>
    by_cases hd : d.Nonempty
    · have hx : (∑ r, w r * f (play (r ∘ e) (k+1) d s)) = ∑ x ∈ d, ∑ r,
          firstMass e w d hd x r * f (play (r ∘ e) k (d.erase x) (scanNext s x)) := by
        rw [sum_comm (f := fun x r => firstMass e w d hd x r *
          f (play (r ∘ e) k (d.erase x) (scanNext s x)))]
        apply Fintype.sum_congr
        intro r
        simp [firstMass,ite_mul,(earliest_spec d hd (r ∘ e)).1,play,hd]
      rw [hx]
      have hstep : ∀ x ∈ d, (∑ r, firstMass e w d hd x r *
            f (play (r ∘ e) k (d.erase x) (scanNext s x))) =
          ((∑ r, w r) / d.card) * scan f k (d.erase x) (scanNext s x) := by
        intro x hxd
        rw [ih _ _ _ (next_law e he w d hd h x),first_uniform e he w d hd h hxd]
      rw [sum_congr rfl hstep, ← mul_sum, scan]
      simp only [hd.ne_empty,↓reduceIte]
      ring
    · simp [scan,play,not_nonempty_iff_eq_empty.mp hd,sum_mul]

def acceptedAt (s : Finset G) (x : G) (r : G → V) : Bool :=
  decide (x ∈ play r (available s).card (available s) s)

theorem rank_marginal (s : Finset G) (x : G)
    (e : G → I) (he : Function.Injective e) (w : (I → V) → ℝ)
    (ht : ∑ r, w r = 1) (hinj : ∀ r, w r ≠ 0 → Function.Injective r)
    (hsym : ClockRead.Symmetric w ∅) :
    (∑ r, w r * (if acceptedAt s x (r ∘ e) then 1 else 0)) = realAccept s x := by
  have hd : DeckLaw e w (available s) :=
    ⟨hinj,fun a _ b _ => hsym (e a) (by simp) (e b) (by simp)⟩
  have h := rank_scan e he w (indicator (fun t => x ∈ t)) (available s).card (available s) s hd
  rw [ht,one_mul] at h
  apply Eq.trans _ h
  apply Fintype.sum_congr
  intro r
  by_cases hx : x ∈ play (r ∘ e) (available s).card (available s) s
  · simp [acceptedAt,indicator,hx]
  · simp [acceptedAt,indicator,hx]

theorem ranked_clock_coupling {L : Type*} (s : Finset G) (x : G)
    (e : G → I) (he : Function.Injective e)
    (p : ClockRead L V (Option Bool)) (occ : L → I) (lab : L → G)
    (ho : (p.relabel occ).fresh ∅) (hr : (p.relabel (e ∘ lab)).fresh ∅)
    (w : (I → V) → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hsym : ClockRead.Symmetric w ∅) (hinj : ∀ r, w r ≠ 0 → Function.Injective r)
    (hag : ∀ i b, Function.Injective i → (p.relabel (e ∘ lab)).evaluate i = some b → acceptedAt s x (i ∘ e) = b) :
    ∃ c : RootCoupling s x,
      c.reference = ∑ i, w i * successful ((p.relabel occ).evaluate i) ∧
      c.failure = ∑ i, w i * aborted ((p.relabel occ).evaluate i) :=
  by
    classical
    let r := p.relabel (e ∘ lab)
    let act := fun i => if Function.Injective i then acceptedAt s x (i ∘ e)
      else (r.evaluate i).getD false
    apply stopped_clock_coupling p occ (e ∘ lab) ho hr w hw ht hsym act
    · apply Eq.trans _ (rank_marginal s x e he w ht hinj hsym)
      apply Fintype.sum_congr
      intro i
      by_cases hi : w i = 0
      · simp [hi]
      · simp [act,hinj i hi]
    · intro i b hb
      change r.evaluate i = some b at hb
      unfold act
      split
      · exact hag i b (by assumption) hb
      · simp [hb]

variable (I : Type*) [Fintype I] [DecidableEq I]

open scoped Classical in
def uniformRanks (r : I → Fin (Fintype.card I)) : ℝ :=
  if Function.Injective r then
    1 / ((univ.filter fun f : I → Fin (Fintype.card I) => Function.Injective f).card : ℝ)
  else 0

theorem uniformRanks_spec :
    (∀ r, 0 ≤ uniformRanks I r) ∧ (∑ r, uniformRanks I r) = 1 ∧
    ClockRead.Symmetric (uniformRanks I) ∅ ∧
    ∀ r, uniformRanks I r ≠ 0 → Function.Injective r := by
  classical
  let R := (univ.filter fun f : I → Fin (Fintype.card I) => Function.Injective f)
  have hn : R.Nonempty := ⟨Fintype.equivFin I,mem_filter.mpr
    ⟨mem_univ _,(Fintype.equivFin I).injective⟩⟩
  have hc : (R.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hn
  refine ⟨?_,?_,?_,?_⟩
  · intro r
    unfold uniformRanks
    split <;> positivity
  · unfold uniformRanks
    rw [← sum_filter (fun r : I → Fin (Fintype.card I) => Function.Injective r)
      (fun _ => 1 / (R.card : ℝ)),sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ _ hc
  · intro a _ b _ r
    have h : Function.Injective (r ∘ Equiv.swap a b) ↔ Function.Injective r := by
      constructor
      · intro hr x y he
        exact (Equiv.swap a b).injective (hr (by simpa using he))
      · exact fun hr => hr.comp (Equiv.swap a b).injective
    simp only [uniformRanks,h]
  · intro r h
    by_contra hn'
    simp [uniformRanks, hn'] at h

end
end Response.SumFree

/-! ## Decisions from earlier accepted blockers and finite certificates -/

namespace Response.SumFree
open Finset
noncomputable section
variable {G V : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [LinearOrder V]

theorem scanNext_contains (s : Finset G) (x : G) : s ⊆ scanNext s x := by
  unfold scanNext
  split
  · exact subset_insert _ _
  · rfl

theorem scanNext_subset (s : Finset G) (x : G) : scanNext s x ⊆ insert x s := by
  unfold scanNext
  split
  · rfl
  · exact subset_insert _ _

theorem play_invariants (r : G → V) (k : ℕ) (d s : Finset G) (hs : Legal s) :
    s ⊆ play r k d s ∧ play r k d s ⊆ s ∪ d ∧ Legal (play r k d s) := by
  induction k generalizing d s with
  | zero => exact ⟨by rfl,subset_union_left,hs⟩
  | succ k ih =>
    rw [play]
    split
    · rename_i hd
      let x := earliest d hd r
      have hx : x ∈ d := (earliest_spec d hd r).1
      have hl : Legal (scanNext s x) := by
        unfold scanNext
        split
        · exact (mem_available.mp (by assumption : x ∈ available s)).2
        · exact hs
      obtain ⟨h1,h2,h3⟩ := ih (d.erase x) _ hl
      refine ⟨(scanNext_contains s x).trans h1, h2.trans ?_,h3⟩
      intro y hy
      rcases mem_union.mp hy with h|h
      · rcases mem_insert.mp (scanNext_subset s x h) with rfl|h
        · exact mem_union_right _ hx
        · exact mem_union_left _ h
      · exact mem_union_right _ (mem_erase.mp h).2
    · exact ⟨by rfl,subset_union_left,hs⟩

def before (r : G → V) (s t : Finset G) (x : G) :=
  s ∪ t.filter (fun y => r y < r x)

theorem play_before (r : G → V) (hr : Function.Injective r)
    (k : ℕ) (d s : Finset G) (hk : d.card ≤ k) (hs : Legal s)
    (hdis : Disjoint s d) {x : G} (hx : x ∈ d) :
    x ∈ play r k d s ↔ x ∈ available (before r s (play r k d s) x) := by
  induction k generalizing d s with
  | zero => have := card_pos.mpr (show d.Nonempty from ⟨_,hx⟩); omega
  | succ k ih =>
    have hd : d.Nonempty := ⟨_,hx⟩
    let y := earliest d hd r
    let t := scanNext s y
    let T := play r k (d.erase y) t
    have hy : y ∈ d := (earliest_spec d hd r).1
    have hm : ∀ v ∈ d, r y ≤ r v := (earliest_spec d hd r).2
    have he : play r (k+1) d s = T := by simp only [play,hd,↓reduceDIte]; rfl
    have ht : Legal t := by
      unfold t scanNext
      split
      · exact (mem_available.mp (by assumption : y ∈ available s)).2
      · exact hs
    obtain ⟨h1,h2,_⟩ := play_invariants r k (d.erase y) t ht
    have h3 : s ⊆ t := scanNext_contains s y
    rw [he]
    by_cases hxy : x = y
    · have ha : before r s T x = s := by
        apply Subset.antisymm _ subset_union_left
        intro v hv
        rcases mem_union.mp hv with h|h
        · exact h
        obtain ⟨h,hlt⟩ := mem_filter.mp h
        have hu : v ∈ s ∪ d :=
          (play_invariants r (k+1) d s hs).2.1 (by rwa [he])
        rcases mem_union.mp hu with h|h
        · exact h
        · exact False.elim (not_lt.mpr (hm v h) (by rwa [← hxy]))
      rw [ha]
      constructor
      · intro h
        rcases mem_union.mp (h2 h) with h|h
        · unfold t scanNext at h
          split at h
          · rwa [hxy]
          · exact False.elim (disjoint_left.mp hdis h hx)
        · exact False.elim ((mem_erase.mp h).1 hxy)
      · intro h
        apply h1
        unfold t scanNext
        rw [←hxy]
        simp [h]
    · have hlt : r y < r x := lt_of_le_of_ne (hm _ hx) (hr.ne (Ne.symm hxy))
      have hb : before r s T x = before r t T x := by
        apply Subset.antisymm (union_subset_union h3 (by rfl))
        intro v hv
        rcases mem_union.mp hv with h|h
        · rcases mem_insert.mp (scanNext_subset s y h) with hvy|h'
          · exact mem_union_right _ (mem_filter.mpr ⟨h1 h, by rwa [hvy]⟩)
          · exact mem_union_left _ h'
        · exact mem_union_right _ h
      have hdk : (d.erase y).card ≤ k := by
        have := card_erase_add_one hy
        omega
      have hds : Disjoint t (d.erase y) := by
        rw [disjoint_left]
        intro v hv he'
        obtain ⟨hn,hd'⟩ := mem_erase.mp he'
        exact disjoint_left.mp hdis ((mem_insert.mp (scanNext_subset s y hv)).resolve_left hn) hd'
      rw [hb]
      exact ih _ _ hdk ht hds (mem_erase.mpr ⟨hxy,hx⟩)

def Candidate (s : Finset G) (x : G) (B : Finset G) : Prop :=
  (∃ y ∈ available s, x ≠ y ∧ Conflict s x y ∧ B = {y}) ∨
  (∃ y ∈ available s, ∃ z ∈ available s,
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Triple x y z ∧ B = {y,z})

def earlierAccepted (s : Finset G) (r : G → V) (x y : G) : Prop :=
  r y < r x ∧ acceptedAt s y r = true

theorem earlier_iff {s : Finset G} (x y : G) (r : G → V) :
    y ∈ before r s (play r (available s).card (available s) s) x \ s ↔
    y ∈ available s ∧ earlierAccepted s r x y := by
  have hy : y ∈ play r (available s).card (available s) s → y ∈ s ∪ available s := by
    intro h
    by_cases hs : Legal s
    · exact (play_invariants _ _ _ _ hs).2.1 h
    · have he : available s = ∅ := by
        by_contra hn
        obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr hn
        exact hs (legal_mono (subset_insert z s) (mem_available.mp hz).2)
      simp [he,play] at h
      exact mem_union_left _ h
  rw [Finset.mem_sdiff]
  simp only [before,mem_union,mem_filter,earlierAccepted,acceptedAt,decide_eq_true_eq]
  constructor
  · rintro ⟨h,hn⟩
    obtain ⟨hm,hl⟩ := h.resolve_left hn
    exact ⟨(mem_union.mp (hy hm)).resolve_left hn,hl,hm⟩
  · rintro ⟨h,hl,hm⟩
    exact ⟨.inr ⟨hm,hl⟩,(mem_available.mp h).1⟩

/-- The real decision is characterized entirely by strictly earlier decisions.
    A binary candidate is a singleton and a triple contributes one unordered pair. -/
theorem blocker_equation {s : Finset G} (hs : Legal s) {x : G} (hx : x ∈ available s)
    (r : G → V) (hr : Function.Injective r) :
    acceptedAt s x r = true ↔
    ¬ ∃ B, Candidate s x B ∧ ∀ y ∈ B, earlierAccepted s r x y := by
  let T := play r (available s).card (available s) s
  let t := before r s T x
  have hd : Disjoint s (available s) := disjoint_left.mpr (fun _ h ha => (mem_available.mp ha).1 h)
  obtain ⟨hst,_,hl⟩ := play_invariants r (available s).card (available s) s hs
  have ht : Legal t := legal_mono (union_subset hst (filter_subset _ _)) hl
  have hn : x ∉ t := by
    intro h
    rcases mem_union.mp h with h|h
    · exact (mem_available.mp hx).1 h
    · exact lt_irrefl _ (mem_filter.mp h).2
  have hn' : ∀ y ∈ t \ s, x ≠ y := fun y hy e => hn (e.symm ▸ (Finset.mem_sdiff.mp hy).1)
  rw [acceptedAt,decide_eq_true_eq,play_before r hr _ _ s le_rfl hs hd hx,
    mixed_update (show s ⊆ t from subset_union_left) ht hx]
  constructor
  · rintro ⟨_,h1,h2⟩ ⟨B,hB,he⟩
    rcases hB with ⟨y,hy,_,hc,rfl⟩|⟨y,hy,z,hz,_,_,hne,hc,rfl⟩
    · exact h1 y ((earlier_iff _ _ _).mpr ⟨hy,he _ (by simp)⟩) hc
    · exact h2 y ((earlier_iff _ _ _).mpr ⟨hy,he _ (by simp)⟩)
        z ((earlier_iff _ _ _).mpr ⟨hz,he _ (by simp)⟩) hne hc
  · intro h
    refine ⟨hn,?_,?_⟩
    · intro y hy hc
      obtain ⟨ha,hb⟩ := (earlier_iff _ _ _).mp hy
      exact h ⟨{y},.inl ⟨y,ha,hn' _ hy,hc,rfl⟩,by simpa using hb⟩
    · intro y hy z hz hne hc
      obtain ⟨ha,hb⟩ := (earlier_iff _ _ _).mp hy
      obtain ⟨ha',hb'⟩ := (earlier_iff _ _ _).mp hz
      refine h ⟨{y,z},.inr ⟨y,ha,z,ha',hn' _ hy,hn' _ hz,hne,hc,rfl⟩,?_⟩
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl <;> assumption

/-- A finite decision certificate. For a rejected pair test one failed child
    suffices. This permits the chronological race to stop before resolving
    the other child. -/
def Certified (s : Finset G) (r : G → V) : ℕ → G → Bool → Prop
  | 0, _, _ => False
  | k+1, x, true => x ∈ available s ∧ ∀ B, Candidate s x B → ∃ y ∈ B,
      r x ≤ r y ∨ (r y < r x ∧ Certified s r k y false)
  | k+1, x, false => x ∈ available s ∧ ∃ B, Candidate s x B ∧
      ∀ y ∈ B, r y < r x ∧ Certified s r k y true

theorem Certified.sound {s : Finset G} (hs : Legal s) {r : G → V} (hr : Function.Injective r)
    {k : ℕ} {x : G} {b : Bool} (proof : Certified s r k x b) : acceptedAt s x r = b := by
  induction k generalizing x b with
  | zero => simp [Certified] at proof
  | succ k ih =>
    cases b with
    | true =>
      obtain ⟨hx,fail⟩ := proof
      rw [blocker_equation hs hx r hr]
      rintro ⟨B,hB,he⟩
      obtain ⟨y,hy,h⟩ := fail B hB
      rcases h with h | ⟨_,h⟩
      · exact (not_lt.mpr h) (he _ hy).1
      · exact Bool.false_ne_true ((ih h).symm.trans (he _ hy).2)
    | false =>
      obtain ⟨hx,B,hB,success⟩ := proof
      apply Bool.eq_false_iff.mpr
      intro h
      exact (blocker_equation hs hx r hr).mp h ⟨B,hB,fun y hy => ⟨(success _ hy).1, ih (success _ hy).2⟩⟩

theorem candidate_available {s : Finset G} {x : G} {B : Finset G}
    (h : Candidate s x B) : B ⊆ available s := by
  rcases h with ⟨y,hy,_,_,rfl⟩|⟨y,hy,z,hz,_,_,_,_,rfl⟩
  · exact singleton_subset_iff.mpr hy
  · exact insert_subset hy (singleton_subset_iff.mpr hz)

theorem certified_complete {m : ℕ} {r : G → Fin m} (hr : Function.Injective r)
    {s : Finset G} (hs : Legal s) (k : ℕ) {x : G} (hx : x ∈ available s)
    (hk : (r x).val < k) : Certified s r k x (acceptedAt s x r) := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    cases he : acceptedAt s x r with
    | true =>
      have hh := (blocker_equation hs hx r hr).mp he
      refine ⟨hx,?_⟩
      intro B hB
      by_contra hn
      apply hh
      refine ⟨B,hB,?_⟩
      intro y hy
      have hcomp : r y < r x := lt_of_not_ge (fun h => hn ⟨y,hy,.inl h⟩)
      have hp := ih (candidate_available hB hy)
        (by have : (r y).val < (r x).val := hcomp; omega)
      refine ⟨hcomp,?_⟩
      cases hf : acceptedAt s y r with
      | true => rfl
      | false => exact (hn ⟨y,hy,.inr ⟨hcomp,by rwa [hf] at hp⟩⟩).elim
    | false =>
      have hh : ¬ acceptedAt s x r = true := by simp [he]
      rw [blocker_equation hs hx r hr, not_not] at hh
      obtain ⟨B,hB,h⟩ := hh
      refine ⟨hx,B,hB,?_⟩
      intro y hy
      obtain ⟨hcomp,htrue⟩ := h y hy
      refine ⟨hcomp,?_⟩
      rw [← htrue]
      exact ih (candidate_available hB hy) (by have : (r y).val < (r x).val := hcomp; omega)

variable {L : Type} [Fintype L] [DecidableEq L]

/-- Use disjoint slots for ideal occurrences and real labels. The only
    semantic check for a successful leaf is its finite local certificate. -/
structure CheckedSearch (L : Type) [Fintype L] [DecidableEq L] (s : Finset G) (x : G) where
  tree : ClockRead L (Fin (Fintype.card (L ⊕ G))) (Option Bool)
  label : L → G
  fresh_occ : (tree.relabel (Sum.inl : L → L ⊕ G)).fresh ∅
  fresh_real : (tree.relabel (fun v => (Sum.inr (label v) : L ⊕ G))).fresh ∅
  certificate : ∀ r : L ⊕ G → Fin (Fintype.card (L ⊕ G)), ∀ b,
    Function.Injective r →
    (tree.relabel (fun v => (Sum.inr (label v) : L ⊕ G))).evaluate r = some b →
    ∃ k, Certified s (r ∘ Sum.inr) k x b

variable {s : Finset G} {x : G}

def CheckedSearch.mass (P : CheckedSearch L s x) (f : Option Bool → ℝ) : ℝ :=
  ∑ r, uniformRanks (L ⊕ G) r * f ((P.tree.relabel (Sum.inl : L → L ⊕ G)).evaluate r)

theorem CheckedSearch.coupling (P : CheckedSearch L s x) (hs : Legal s) :
    ∃ c : RootCoupling s x, c.reference = P.mass successful ∧ c.failure = P.mass aborted := by
  obtain ⟨hw,ht,hsym,hinj⟩ := uniformRanks_spec (L ⊕ G)
  apply ranked_clock_coupling s x Sum.inr Sum.inr_injective P.tree Sum.inl P.label
    P.fresh_occ P.fresh_real _ hw ht hsym hinj
  intro i b hi h
  obtain ⟨k,hk⟩ := P.certificate i b hi h
  exact Certified.sound hs (hi.comp Sum.inr_injective) hk

theorem bennett_of_checked_searches
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (loss : ∀ k, Finset (Residues k) → Residues k → ℝ)
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hbad : Filter.Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅)
      Filter.atTop (nhds 0))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      ∀ x ∈ available t, ∃ m : ℕ, ∃ P : CheckedSearch (Fin m) t x,
        P.mass successful ≤ 2*Real.log (1+d k)/d k ∧ P.mass aborted ≤ loss k t x)
    (hl : ∀ᶠ k in Filter.atTop, restricted (trackingGuard r g k)
      (badRate (loss k)) (cutoff r k) 0 ∅ ≤ 1/(4*d k)) :
    Bennett := by
  apply bennett_of_bad_read_rate r p d g loss hr hsmall hscale hbad _ hl
  filter_upwards [hc] with k hk
  intro t ht
  obtain ⟨hlegal,hq,hsearch⟩ := hk t ht
  refine ⟨hlegal,hq,?_⟩
  intro x hx
  obtain ⟨_,P,hi,hf⟩ := hsearch x hx
  obtain ⟨c,h1,h2⟩ := P.coupling hlegal
  exact ⟨c,h1.le.trans hi,h2.le.trans hf⟩

end
end Response.SumFree

/-! ## Chronological mixed races -/

namespace Response.SumFree
open Finset
noncomputable section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}

abbrev Event (G : Type*) := G × Finset G

def activation (r : G → Fin m) (e : Event G) : ℕ :=
  e.2.sup (fun y => (r y).val)

open scoped Classical in
def possibilities (s targets : Finset G) : Finset (Event G) :=
  univ.filter fun e => e.1 ∈ targets ∧ Candidate s e.1 e.2

def agenda (s : Finset G) (r : G → Fin m) (targets : Finset G) : List (Event G) := by
  classical
  exact (((possibilities s targets).filter fun e => ∀ y ∈ e.2, r y < r e.1).toList).mergeSort
    (fun a b => decide (activation r a ≤ activation r b))

theorem mem_agenda (s : Finset G) (r : G → Fin m) (targets : Finset G) (e : Event G) :
    e ∈ agenda s r targets ↔
      (e.1 ∈ targets ∧ Candidate s e.1 e.2) ∧ ∀ y ∈ e.2, r y < r e.1 := by
  simp [agenda,possibilities]

theorem agenda_ordered (s : Finset G) (r : G → Fin m) (targets : Finset G) :
    (agenda s r targets).Pairwise (fun a b => activation r a ≤ activation r b) := by
  classical
  let le := fun a b => decide (activation r a ≤ activation r b)
  have ht : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le,decide_eq_true_eq]
    exact fun _ _ _ h h' => h.trans h'
  have htot : ∀ a b, (le a b || le b a) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  unfold agenda
  simpa only [le,decide_eq_true_eq] using List.pairwise_mergeSort ht htot
    (((possibilities s targets).filter fun e => ∀ y ∈ e.2, r y < r e.1).toList)

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
def race (test : Event G → Option Bool) : List (Event G) → Option Bool
  | [] => some true
  | e :: es => match test e with
    | none => none
    | some true => some false
    | some false => race test es

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem race_accept (test : Event G → Option Bool) (es : List (Event G)) :
    race test es = some true ↔ ∀ e ∈ es, test e = some false := by
  induction es with
  | nil => simp [race]
  | cons e es ih =>
    cases he : test e with
    | none => simp [race,he]
    | some b => cases b <;> simp [race,he,ih]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem race_reject (test : Event G → Option Bool) (es : List (Event G))
    (h : race test es = some false) : ∃ e ∈ es, test e = some true := by
  induction es with
  | nil => simp [race] at h
  | cons e es ih =>
    cases he : test e with
    | none => simp [race,he] at h
    | some b =>
      cases b with
      | true => exact ⟨e,by simp,he⟩
      | false =>
        obtain ⟨e',hm,ht⟩ := ih (by simpa [race,he] using h)
        exact ⟨e',List.mem_cons_of_mem _ hm,ht⟩

def search (s : Finset G) (r : G → Fin m) : ℕ → Finset G → Option Bool
  | 0, _ => none
  | k+1, targets =>
    race (fun e => search s r k e.2) (agenda s r targets)

def Proves (s : Finset G) (r : G → Fin m) (k : ℕ) (targets : Finset G) : Bool → Prop
  | true => ∀ x ∈ targets, Certified s r k x true
  | false => ∃ x ∈ targets, Certified s r k x false

theorem search_certificate (s : Finset G) (r : G → Fin m)
    (k : ℕ) (targets : Finset G) (ht : targets ⊆ available s) {b : Bool}
    (h : search s r k targets = some b) : Proves s r k targets b := by
  induction k generalizing targets b with
  | zero => simp [search] at h
  | succ k ih =>
    rw [search] at h
    cases b with
    | true =>
      intro x hx
      refine ⟨ht hx,?_⟩
      intro B hB
      by_cases hl : ∀ y ∈ B, r y < r x
      · have hm := (mem_agenda s r targets (x,B)).mpr ⟨⟨hx,hB⟩,hl⟩
        have hh := (race_accept _ _).mp h (x,B) hm
        obtain ⟨y,hy,hf⟩ := ih B (candidate_available hB) hh
        exact ⟨y,hy,.inr ⟨hl _ hy,hf⟩⟩
      · push Not at hl
        obtain ⟨y,hy,hgt⟩ := hl
        exact ⟨y,hy,.inl hgt⟩
    | false =>
      obtain ⟨e,he,hb⟩ := race_reject _ _ h
      obtain ⟨⟨hx,hc⟩,hl⟩ := (mem_agenda _ _ _ _).mp he
      have hh := ih e.2 (candidate_available hc) hb
      exact ⟨e.1,hx,ht hx,e.2,hc,fun y hy => ⟨hl _ hy,hh y hy⟩⟩

theorem Candidate.nonempty {s : Finset G} {x : G} {B : Finset G}
    (h : Candidate s x B) : B.Nonempty := by
  rcases h with ⟨y,_,_,_,rfl⟩|⟨y,_,z,_,_,_,_,_,rfl⟩ <;> exact ⟨y,by simp⟩

theorem decreasing_activation (s : Finset G) (r : G → Fin m)
    (e e' : Event G) (he : e' ∈ agenda s r e.2) :
    activation r e' < activation r e := by
  obtain ⟨⟨hx,hc⟩,hl⟩ := (mem_agenda _ _ _ _).mp he
  obtain ⟨y,hy⟩ := hc.nonempty
  have hp : (⊥ : ℕ) < (r e'.1).val := lt_of_le_of_lt (Nat.zero_le _) (hl _ hy)
  unfold activation
  exact lt_of_lt_of_le ((Finset.sup_lt_iff hp).mpr (fun _ hz => hl _ hz)) (Finset.le_sup (f := fun y => (r y).val) hx)

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem race_resolves (test : Event G → Option Bool) (es : List (Event G))
    (h : ∀ e ∈ es, test e ≠ none) : race test es ≠ none := by
  induction es with
  | nil => simp [race]
  | cons e es ih =>
    have hh := h e (by simp)
    have hf := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    cases he : test e with
    | none => exact False.elim (hh he)
    | some v => cases v <;> simp [race,he,hf]

theorem search_resolves (s : Finset G) (r : G → Fin m)
    (k : ℕ) (targets : Finset G) (hn : targets.Nonempty)
    (ht : ∀ x ∈ targets, (r x).val < k) :
    search s r k targets ≠ none := by
  induction k generalizing targets with
  | zero =>
    obtain ⟨x,hx⟩ := hn
    exact False.elim (Nat.not_lt_zero _ (ht _ hx))
  | succ k ih =>
    rw [search]
    apply race_resolves
    intro e he
    obtain ⟨⟨hx,hc⟩,hl⟩ := (mem_agenda _ _ _ _).mp he
    apply ih _ hc.nonempty
    intro y hy
    have h1 : (r y).val < (r e.1).val := hl _ hy
    have h2 := ht _ hx
    omega

theorem search_singleton (s : Finset G) (hs : Legal s) (r : G → Fin m)
    (hr : Function.Injective r) (x : G) (hx : x ∈ available s) :
    search s r m {x} = some (acceptedAt s x r) := by
  have hu := search_resolves s r m {x} (singleton_nonempty _) (fun y _ => (r y).isLt)
  cases he : search s r m {x} with
  | none => exact (hu he).elim
  | some b =>
    have hp := search_certificate s r m {x} (singleton_subset_iff.mpr hx) he
    cases b with
    | true => rw [Certified.sound hs hr (hp x (by simp))]
    | false =>
      obtain ⟨y,hy,hy'⟩ := hp
      obtain rfl := mem_singleton.mp hy
      rw [Certified.sound hs hr hy']

end
end Response.SumFree

/-! ## The stopped adaptive race on the actual prefix -/

namespace Response.SumFree
open Finset
noncomputable section

namespace ClockRead
variable {L V : Type*} [DecidableEq L]

def prune : ClockRead L V (Option Bool) → Finset L → ClockRead L V (Option Bool)
  | .done a, _ => .done a
  | .ask x next, used => if x ∈ used then .done none else
      .ask x (fun v => (next v).prune (insert x used))

theorem prune_fresh (p : ClockRead L V (Option Bool)) (used : Finset L) :
    (p.prune used).fresh used := by
  induction p generalizing used with
  | done => trivial
  | ask x next ih =>
    rw [prune]
    split
    · trivial
    · exact ⟨by assumption,fun v => ih v _⟩

theorem prune_ok (p : ClockRead L V (Option Bool)) (used : Finset L)
    (table : L → V) (b : Bool) (h : (p.prune used).evaluate table = some b) :
    p.evaluate table = some b := by
  induction p generalizing used with
  | done => exact h
  | ask x next ih =>
    rw [prune] at h
    split at h
    · contradiction
    · exact ih _ _ h

theorem fresh_injective {L' : Type*} [DecidableEq L']
    (p : ClockRead L V (Option Bool)) (used : Finset L)
    (f : L → L') (hf : Function.Injective f) (h : p.fresh used) :
    (p.relabel f).fresh (used.image f) := by
  induction p generalizing used with
  | done => trivial
  | ask x next ih =>
    simp only [relabel,fresh] at h ⊢
    refine ⟨?_,fun v => ?_⟩
    · intro hm
      obtain ⟨y,hy,he⟩ := mem_image.mp hm
      exact h.1 (hf he ▸ hy)
    · simpa [image_insert] using ih v _ (h.2 v)

omit [DecidableEq L] in
def continueWith (f : Bool → ClockRead L V (Option Bool)) :
    ClockRead L V (Option Bool) → ClockRead L V (Option Bool)
  | .done none => .done none
  | .done (some b) => f b
  | .ask x next => .ask x (fun v => (next v).continueWith f)

omit [DecidableEq L] in
theorem continue_eval (p : ClockRead L V (Option Bool)) (f : Bool → ClockRead L V (Option Bool))
    (r : L → V) :
    (p.continueWith f).evaluate r = (p.evaluate r).bind (fun b => (f b).evaluate r) := by
  induction p with
  | done b => cases b <;> rfl
  | ask x next ih => exact ih _

def load (k : (L → V) → ClockRead L V (Option Bool)) :
    List L → (L → V) → ClockRead L V (Option Bool)
  | [], env => k env
  | y :: ys, env => .ask y (fun v => load k ys (Function.update env y v))

theorem load_eval (k : (L → V) → ClockRead L V (Option Bool))
    (ys : List L) (env r : L → V) :
    ∃ env', (∀ y, y ∈ ys ∨ env y = r y → env' y = r y) ∧
      (load k ys env).evaluate r = (k env').evaluate r := by
  induction ys generalizing env with
  | nil => exact ⟨env,by simp,rfl⟩
  | cons y ys ih =>
    obtain ⟨env',he,h⟩ := ih (Function.update env y (r y))
    refine ⟨env',?_,h⟩
    intro z hz
    by_cases hzy : z = y
    · exact he z (.inr (by simp [hzy]))
    · apply he z
      simpa [List.mem_cons,hzy,Function.update_of_ne] using hz

end ClockRead

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}

def slots (s targets parent : Finset G) : List G :=
  (((possibilities s targets).filter (fun e => insert e.1 e.2 ≠ parent)).toList).flatMap
    (fun e => e.2.toList)

theorem slots_cover {s targets parent : Finset G} {r env env' : G → Fin m}
    (ht : ∀ y ∈ targets, env y = r y) (hp : ∀ y ∈ parent, env y = r y)
    (he : ∀ y, y ∈ slots s targets parent ∨ env y = r y → env' y = r y)
    {x : G} (hx : x ∈ targets) {B : Finset G} (h : Candidate s x B) :
    ∀ y ∈ insert x B, env' y = r y := by
  classical
  intro y hy
  apply he y
  by_cases hb : insert x B = parent
  · exact .inr (hp y (hb ▸ hy))
  rcases mem_insert.mp hy with rfl|hy
  · exact .inr (ht _ hx)
  refine .inl (List.mem_flatMap.mpr ⟨(x,B),?_,?_⟩)
  · exact mem_toList.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx,h⟩,hb⟩)
  · exact mem_toList.mpr hy

def runAgenda (child : Event G → ClockRead G (Fin m) (Option Bool)) :
    List (Event G) → ClockRead G (Fin m) (Option Bool)
  | [] => .done (some true)
  | e :: es => (child e).continueWith (fun b => if b then .done (some false) else runAgenda child es)

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem agenda_eval (child : Event G → ClockRead G (Fin m) (Option Bool))
    (es : List (Event G)) (r : G → Fin m) :
    (runAgenda child es).evaluate r = race (fun e => (child e).evaluate r) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [runAgenda,ClockRead.continue_eval,race]
    cases (child e).evaluate r with
    | none => rfl
    | some b => cases b <;> first | exact ih | rfl

def adaptive (s : Finset G) (allow : Finset G → Finset G → Bool) :
    ℕ → Finset G → Finset G → (G → Fin m) → ClockRead G (Fin m) (Option Bool)
  | 0, _, _, _ => .done none
  | k+1, targets, parent, env =>
    if allow targets parent then
      ClockRead.load (fun env' => runAgenda
        (fun e => adaptive s allow k e.2 (insert e.1 e.2) env')
        (agenda s env' targets)) (slots s targets parent) env
    else .done none

theorem adaptive_certificate (s : Finset G) (allow : Finset G → Finset G → Bool)
    (k : ℕ) (targets parent : Finset G) (env r : G → Fin m)
    (ht : ∀ y ∈ targets, env y = r y) (hp : ∀ y ∈ parent, env y = r y)
    (hQ : targets ⊆ available s) {b : Bool}
    (h : (adaptive s allow k targets parent env).evaluate r = some b) :
    Proves s r k targets b := by
  induction k generalizing targets parent env b with
  | zero => contradiction
  | succ k ih =>
    rw [adaptive] at h
    split at h
    case isFalse => contradiction
    obtain ⟨env',he,heval⟩ := ClockRead.load_eval
      (fun t => runAgenda (fun e => adaptive s allow k e.2 (insert e.1 e.2) t)
        (agenda s t targets)) (slots s targets parent) env r
    rw [heval,agenda_eval] at h
    cases b with
    | true =>
      intro x hx
      refine ⟨hQ hx,?_⟩
      intro B hB
      have hv := slots_cover ht hp he hx hB
      have h0 := hv x (mem_insert_self _ _)
      have h1 : ∀ y ∈ B, env' y = r y := fun y hy => hv y (mem_insert_of_mem hy)
      by_cases hl : ∀ y ∈ B, r y < r x
      · have hm := (mem_agenda s env' targets (x,B)).mpr ⟨⟨hx,hB⟩,
          fun y hy => by change env' y < env' x; rw [h0,h1 y hy]; exact hl _ hy⟩
        have hh := (race_accept _ _).mp h (x,B) hm
        obtain ⟨y,hy,hf⟩ := ih B (insert x B) env' h1 hv (candidate_available hB) hh
        exact ⟨y,hy,.inr ⟨hl _ hy,hf⟩⟩
      · push Not at hl
        obtain ⟨y,hy,hgt⟩ := hl
        exact ⟨y,hy,.inl hgt⟩
    | false =>
      obtain ⟨e,hm,hb⟩ := race_reject _ _ h
      obtain ⟨⟨hx,hc⟩,hl⟩ := (mem_agenda _ _ _ _).mp hm
      have hv := slots_cover ht hp he hx hc
      have h0 := hv e.1 (mem_insert_self _ _)
      have h1 : ∀ y ∈ e.2, env' y = r y := fun y hy => hv y (mem_insert_of_mem hy)
      have hh := ih e.2 (insert e.1 e.2) env' h1 hv (candidate_available hc) hb
      refine ⟨e.1,hx,hQ hx,e.2,hc,?_⟩
      intro y hy
      exact ⟨by rw [←h0,←h1 y hy]; exact hl _ hy,hh y hy⟩

section Concrete
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

def rootTree (s : Finset H) (x : H) (allow : Finset H → Finset H → Bool)
    (k : ℕ) : ClockRead H (Fin (Fintype.card (H ⊕ H))) (Option Bool) :=
  .ask x (fun v => adaptive s allow k {x} ∅ (fun _ => v))

def raceProgram (s : Finset H) (x : H) (hx : x ∈ available s)
    (allow : Finset H → Finset H → Bool) (k : ℕ) : CheckedSearch H s x where
  tree := (rootTree s x allow k).prune ∅
  label := id
  fresh_occ := by
    simpa using ClockRead.fresh_injective _ ∅ (Sum.inl : H → H ⊕ H)
      Sum.inl_injective ((rootTree s x allow k).prune_fresh ∅)
  fresh_real := by
    simpa using ClockRead.fresh_injective _ ∅ (Sum.inr : H → H ⊕ H)
      Sum.inr_injective ((rootTree s x allow k).prune_fresh ∅)
  certificate := by
    intro table b _ he
    let r := table ∘ (Sum.inr : H → H ⊕ H)
    rw [ClockRead.relabel_evaluate] at he
    have h := ClockRead.prune_ok (rootTree s x allow k) ∅ r b he
    have hp := adaptive_certificate s allow k {x} ∅ (fun _ => r x) r
      (by simp) (by simp) (singleton_subset_iff.mpr hx) h
    refine ⟨k,?_⟩
    cases b with
    | true => exact hp x (by simp)
    | false =>
      obtain ⟨y,hy,hc⟩ := hp
      obtain rfl := mem_singleton.mp hy
      exact hc

theorem raceProgram_bound (s : Finset H) (hs : Legal s) (x : H) (hx : x ∈ available s)
    (allow : Finset H → Finset H → Bool) (k : ℕ) :
    realAccept s x ≤ (raceProgram s x hx allow k).mass successful +
      (raceProgram s x hx allow k).mass aborted := by
  obtain ⟨c,h1,h2⟩ := (raceProgram s x hx allow k).coupling hs
  rw [← h1, ← h2]
  exact c.compare

def clean (s : Finset H) (x : H) : Prop :=
  x ≠ -x ∧ -x ∉ s ∧ -x ∉ available s

def SafeRows (s targets : Finset H) : Prop :=
  ∀ x ∈ targets, clean s x ∧
    (∀ B, Candidate s x B → ∀ y ∈ B, clean s y) ∧
    (∀ y ∈ available s, x ≠ y → Conflict s x y →
      x+x ≠ y ∧ y+y ≠ x ∧ ∀ a ∈ s, (a,y) ∈ link x → clean s a)

open scoped Classical in
def safeMask (s targets parent : Finset H) : Bool :=
  decide (SafeRows s targets ∧ (slots s targets parent).Nodup ∧
    ∀ y ∈ slots s targets parent, y ∉ targets ∧ y ∉ parent)

def raceMass (k : ℕ) (s : Finset H) (x : H) (f : Option Bool → ℝ) : ℝ :=
  if hx : x ∈ available s then (raceProgram s x hx (safeMask s) k).mass f else 0

def raceLoss (k : ℕ) (s : Finset H) (x : H) := raceMass k s x aborted

theorem raceMass_bound (s : Finset H) (hs : Legal s) (x : H) (hx : x ∈ available s) (k : ℕ) :
    realAccept s x ≤ raceMass k s x successful + raceLoss k s x := by
  simpa only [raceLoss, raceMass, hx, ↓reduceDIte] using raceProgram_bound s hs x hx (safeMask s) k

/-- Both terminal estimates now concern a fully specified finite search, with
    the comparison coupling built internally. -/
theorem bennett_of_races
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop) (depth : ℕ → ℕ)
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hbad : Filter.Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅)
      Filter.atTop (nhds 0))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      ∀ x ∈ available t, raceMass (depth k) t x successful ≤ 2*Real.log (1+d k)/d k)
    (hl : ∀ᶠ k in Filter.atTop, restricted (trackingGuard r g k)
      (badRate (raceLoss (depth k))) (cutoff r k) 0 ∅ ≤ 1/(4*d k)) :
    Bennett := by
  apply bennett_of_bad_read_rate r p d g (fun k => raceLoss (depth k)) hr hsmall hscale hbad _ hl
  filter_upwards [hc] with k hk
  intro t ht
  obtain ⟨hlegal,hq,hi⟩ := hk t ht
  refine ⟨hlegal,hq,?_⟩
  intro x hx
  obtain ⟨c,h1,h2⟩ := (raceProgram t x hx (safeMask t) (depth k)).coupling hlegal
  refine ⟨c,?_,?_⟩
  · rw [h1]
    simpa only [raceMass,hx,↓reduceDIte] using hi x hx
  · simp only [h2,raceLoss,raceMass,hx,↓reduceDIte,le_refl]

end Concrete

end
end Response.SumFree

/-! ## Independent finite clocks and conditioning on distinct ranks -/

namespace Response.SumFree
open Finset
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Nonempty V]

def tieRead (x y : I) : ClockRead I V Bool :=
  .ask x fun u => .ask y fun v => .done (decide (u=v))

theorem tie_mass {x y : I} (hx : x ≠ y) :
    (∑ t : I → V, if t x = t y then (1 : ℝ) else 0) / Fintype.card (I → V) =
      1 / Fintype.card V := by
  have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : (tieRead (V := V) x y).fresh ∅ := by
    simp [tieRead,ClockRead.fresh,Ne.symm hx]
  have he := ClockRead.deferred _ _ h (fun b => if b then (1:ℝ) else 0)
  simpa [tieRead,ClockRead.average,ClockRead.evaluate,ClockRead.draw,mul_div_cancel₀ _ hc] using he

open scoped Classical in
def tied (t : I → V) : ℝ := if Function.Injective t then 0 else 1

def equalityHit (x y : I) (t : I → V) : ℝ :=
  if x = y then 0 else if t x = t y then 1 else 0

omit [Fintype V] [Nonempty V] in
theorem tie_union (t : I → V) :
    tied t ≤ ∑ x, ∑ y, equalityHit x y t := by
  have hn : ∀ x y, 0 ≤ equalityHit x y t := by
    intro x y
    unfold equalityHit
    split_ifs <;> norm_num
  unfold tied
  split
  · exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hn _ _))
  · rename_i ht
    unfold Function.Injective at ht
    push Not at ht
    obtain ⟨x,y,he,hxy⟩ := ht
    apply le_trans _ (single_le_sum (f := fun a => ∑ b, equalityHit a b t)
      (fun _ _ => sum_nonneg (fun _ _ => hn _ _)) (mem_univ x))
    apply le_trans _ (single_le_sum (f := fun b => equalityHit x b t)
      (fun _ _ => hn _ _) (mem_univ y))
    simp [equalityHit,hxy,he]

theorem tied_rate :
    (∑ t : I → V, tied t) / Fintype.card (I → V) ≤
      (Fintype.card I : ℝ)^2 / Fintype.card V := by
  have h : ∀ x y : I, (∑ t : I → V, equalityHit x y t) ≤
      (1 / Fintype.card V : ℝ) * Fintype.card (I → V) := by
    intro x y
    by_cases hx : x = y
    · simp only [equalityHit,hx,↓reduceIte,sum_const_zero]
      positivity
    have hc : (Fintype.card (I → V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simpa only [equalityHit,hx,↓reduceIte] using ((div_eq_iff hc).mp (tie_mass (V := V) hx)).le
  have hc : 0 < (Fintype.card (I → V) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc]
  refine (sum_le_sum (fun t _ => tie_union t)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : I, ∑ _ : I, (1 / Fintype.card V : ℝ) * Fintype.card (I → V) := by
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      exact sum_le_sum fun y _ => h x y
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring

def freeWeight (t : I → V) : ℝ := 1 - tied t

def retained (I V : Type*) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] : ℝ :=
  ∑ t : I → V, freeWeight t

def rankGrid (t : I → V) : ℝ := freeWeight t / retained I V

theorem retained_lower
    (hsize : 4 * (Fintype.card I : ℝ)^2 ≤ Fintype.card V) :
    3/4 * (Fintype.card (I → V) : ℝ) ≤ retained I V := by
  have hc : 0 < (Fintype.card (I → V) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hv : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hu : (Fintype.card I : ℝ)^2 / Fintype.card V ≤ 1/4 :=
    (div_le_iff₀ hv).mpr (by linarith)
  have he := (div_le_iff₀ hc).mp (tied_rate.trans hu)
  unfold retained freeWeight
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  linarith

omit [Fintype V] [Nonempty V] [DecidableEq I] in
theorem freeWeight_bounds (t : I → V) : 0 ≤ freeWeight t ∧ freeWeight t ≤ 1 := by
  unfold freeWeight tied
  split <;> norm_num

theorem rankGrid_spec
    (hsize : 4 * (Fintype.card I : ℝ)^2 ≤ Fintype.card V) :
    (∀ t : I → V, 0 ≤ rankGrid t) ∧ (∑ t : I → V, rankGrid t) = 1 ∧
    ClockRead.Symmetric (rankGrid (I := I) (V := V)) ∅ ∧
    ∀ t : I → V, rankGrid t ≠ 0 → Function.Injective t := by
  have hc : 0 < (Fintype.card (I → V) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : 0 < retained I V :=
    lt_of_lt_of_le (by positivity) (retained_lower hsize)
  refine ⟨?_,?_,?_,?_⟩
  · exact fun t => div_nonneg (freeWeight_bounds t).1 hr.le
  · unfold rankGrid
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hr.ne'
  · intro x _ y _ t
    have h : Function.Injective (t ∘ Equiv.swap x y) ↔ Function.Injective t := by
      constructor
      · intro hi a b he
        exact (Equiv.swap x y).injective (hi (by simpa using he))
      · exact fun hi => hi.comp (Equiv.swap x y).injective
    simp only [rankGrid,freeWeight,tied,h]
  · intro t ht
    by_contra hn
    simp [rankGrid,freeWeight,tied,hn] at ht

theorem rankGrid_draw {A : Type*} (p : ClockRead I V A) (hf : p.fresh ∅)
    (pay : A → ℝ) (hp : ∀ a, 0 ≤ pay a)
    (hsize : 4 * (Fintype.card I : ℝ)^2 ≤ Fintype.card V) :
    (∑ t, rankGrid t * pay (p.evaluate t)) ≤ (4/3) * p.draw pay := by
  have hc : 0 < (Fintype.card (I → V) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : 0 < retained I V :=
    lt_of_lt_of_le (by positivity) (retained_lower hsize)
  rw [← ClockRead.deferred p ∅ hf]
  unfold rankGrid ClockRead.average
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul]
  have hu : (∑ t, freeWeight t * pay (p.evaluate t)) ≤ (∑ t, pay (p.evaluate t)) := by
    apply sum_le_sum
    intro t _
    exact mul_le_of_le_one_left (hp _) (freeWeight_bounds _).2
  have hh : (retained I V)⁻¹ ≤ 4/3 * (Fintype.card (I → V) : ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hr, mul_right_comm,← div_eq_mul_inv,le_div_iff₀ hc]
    linarith [retained_lower hsize]
  have hs : 0 ≤ (∑ t, pay (p.evaluate t)) := by exact sum_nonneg fun _ _ => hp _
  refine (mul_le_mul hu hh (inv_nonneg.mpr hr.le) hs).trans_eq ?_
  ring

section GridSearch
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ} [NeZero m]

def gridTree (m : ℕ) (s : Finset H) (x : H) (k : ℕ) : ClockRead H (Fin m) (Option Bool) :=
  ClockRead.prune (.ask x (fun v => adaptive s (safeMask s) k {x} ∅ (fun _ => v))) ∅

def gridPay (m : ℕ) (s : Finset H) (x : H) (k : ℕ) (f : Option Bool → ℝ) :=
  (gridTree m s x k).draw f

theorem grid_coupling (s : Finset H) (hs : Legal s) (x : H) (hx : x ∈ available s)
    (k : ℕ) (hm : 4 * (Fintype.card H : ℝ)^2 ≤ m) :
    ∃ c : RootCoupling s x,
      c.reference ≤ 4/3 * gridPay m s x k successful ∧
      c.failure ≤ 4/3 * gridPay m s x k aborted := by
  have hm' : 4 * (Fintype.card H : ℝ)^2 ≤ Fintype.card (Fin m) := by simpa
  obtain ⟨hw,ht,hsym,hinj⟩ := rankGrid_spec hm'
  let T := gridTree m s x k
  have hT : T.fresh ∅ := ClockRead.prune_fresh _ _
  have hf : (T.relabel (id : H → H)).fresh ∅ := by
    simpa using ClockRead.fresh_injective T ∅ id Function.injective_id hT
  have he : ∀ i : H → Fin m, ∀ b, Function.Injective i →
      (T.relabel id).evaluate i = some b → acceptedAt s x i = b := by
    intro i b hi hb
    rw [ClockRead.relabel_evaluate] at hb
    have h := ClockRead.prune_ok _ _ i b hb
    have hp := adaptive_certificate s (safeMask s) k {x} ∅ (fun _ => i x) i
      (by simp) (by simp) (singleton_subset_iff.mpr hx) h
    cases b with
    | true => exact Certified.sound hs hi (hp x (by simp))
    | false =>
      obtain ⟨y,hy,hc⟩ := hp
      obtain rfl := mem_singleton.mp hy
      exact Certified.sound hs hi hc
  obtain ⟨c,h1,h2⟩ := ranked_clock_coupling s x id Function.injective_id T id id
    hf hf _ hw ht hsym hinj he
  refine ⟨c,h1.le.trans ?_,h2.le.trans ?_⟩
  · have hn : ∀ a, 0 ≤ successful a := by rintro (_|(_|_)) <;> norm_num [successful]
    have h := rankGrid_draw (T.relabel id) hf successful hn hm'
    rwa [ClockRead.draw_relabel] at h
  · have hn : ∀ a, 0 ≤ aborted a := by rintro (_|(_|_)) <;> norm_num [aborted]
    have h := rankGrid_draw (T.relabel id) hf aborted hn hm'
    rwa [ClockRead.draw_relabel] at h

def gridLoss (m depth : ℕ) (s : Finset H) (x : H) : ℝ :=
  gridPay m s x depth aborted

theorem bennett_of_iid_grid
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ)
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in Filter.atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hbad : Filter.Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅)
      Filter.atTop (nhds 0))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      ∀ x ∈ available t, gridPay (M k) t x (depth k) successful ≤ 3*Real.log (1+d k)/(2*d k))
    (hl : ∀ᶠ k in Filter.atTop, restricted (trackingGuard r g k)
      (badRate (gridLoss (M k) (depth k))) (cutoff r k) 0 ∅ ≤ 3/(16*d k)) :
    Bennett := by
  let loss := fun k (s : Finset (Residues k)) x => 4/3 * gridLoss (M k) (depth k) s x
  apply bennett_of_bad_read_rate r p d g loss hr hsmall hscale hbad
  · filter_upwards [hc,hsize] with k hk hm
    intro t ht
    obtain ⟨hlegal,hq,hi⟩ := hk t ht
    refine ⟨hlegal,hq,?_⟩
    intro x hx
    have hpos : 0 < Fintype.card (Residues k) := Fintype.card_pos
    have : NeZero (M k) := ⟨by
      intro he
      rw [he,Nat.cast_zero] at hm
      exact (not_lt.mpr hm) (by positivity)⟩
    obtain ⟨c,h1,h2⟩ := grid_coupling t hlegal x hx (depth k) hm
    refine ⟨c,h1.trans ?_,h2⟩
    refine (mul_le_mul_of_nonneg_left (hi x hx) (by norm_num : (0 : ℝ) ≤ 4/3)).trans_eq ?_
    ring
  · filter_upwards [hl] with k hk
    have h : badRate (loss k) = fun s =>
        4/3 * badRate (gridLoss (M k) (depth k)) s := by
      funext s
      unfold loss badRate
      rw [← mul_sum,mul_div_assoc]
    rw [h,restricted_scale]
    refine (mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℝ) ≤ 4/3)).trans_eq ?_
    ring

end GridSearch

end
end Response.SumFree

/-! ## Two-sided comparisons under independently drawn clocks -/

namespace Response.SumFree
open Finset
noncomputable section
variable {L V G : Type*} [Fintype V] [Nonempty V]

def failed : Option Bool → ℝ
  | some false => 1
  | _ => 0

namespace ClockRead

theorem draw_nonneg {A : Type*} (p : ClockRead L V A) (f : A → ℝ)
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ p.draw f := by
  induction p with
  | done a => exact hf a
  | ask x next ih =>
    rw [draw]
    exact div_nonneg (sum_nonneg (fun _ _ => ih _)) (by positivity)

theorem prune_le [DecidableEq L] (p : ClockRead L V (Option Bool)) (used : Finset L)
    (f : Option Bool → ℝ) (hf : ∀ a, 0 ≤ f a) (h0 : f none = 0) :
    (p.prune used).draw f ≤ p.draw f := by
  induction p generalizing used with
  | done => exact le_rfl
  | ask x next ih =>
    rw [prune]
    split
    · rw [draw,h0]
      exact draw_nonneg _ f hf
    · rw [draw,draw]
      exact div_le_div_of_nonneg_right (sum_le_sum (fun v _ => ih v _)) (by positivity)

omit [Nonempty V] in
theorem draw_continue (p : ClockRead L V (Option Bool))
    (next : Bool → ClockRead L V (Option Bool))
    (f : Option Bool → ℝ) (h0 : f none = 0) :
    (p.continueWith next).draw f =
      p.draw successful * (next true).draw f + p.draw failed * (next false).draw f := by
  induction p with
  | done a =>
    rcases a with _|(_|_) <;> simp [continueWith,draw,successful,failed,h0]
  | ask x n ih =>
    simp only [continueWith,draw,ih,sum_add_distrib,← sum_mul]
    ring

end ClockRead

structure Bracket (p : ClockRead L V (Option Bool)) (u : ℝ) : Prop where
  accept : p.draw successful ≤ u
  reject : p.draw failed ≤ 1-u

theorem success_nonneg (o : Option Bool) : 0 ≤ successful o := by
  rcases o with _|(_|_) <;> norm_num [successful]

theorem failure_nonneg (o : Option Bool) : 0 ≤ failed o := by
  rcases o with _|(_|_) <;> norm_num [failed]

theorem Bracket.range {p : ClockRead L V (Option Bool)} {u : ℝ}
    (h : Bracket p u) : 0 ≤ u ∧ u ≤ 1 :=
  ⟨(p.draw_nonneg _ success_nonneg).trans h.accept,
    sub_nonneg.mp ((p.draw_nonneg _ failure_nonneg).trans h.reject)⟩

variable {m : ℕ} [NeZero m]

theorem agenda_bracket (es : List (Event G)) (child : Event G → ClockRead G (Fin m) (Option Bool))
    (q : Event G → ℝ) (h : ∀ e ∈ es, Bracket (child e) (q e)) :
    Bracket (runAgenda child es) (es.map (fun e => 1-q e)).prod := by
  induction es with
  | nil => constructor <;> simp [runAgenda, ClockRead.draw,successful,failed]
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun e' h' => h e' (List.mem_cons_of_mem _ h'))
    rw [runAgenda, List.map_cons,List.prod_cons]
    constructor
    · rw [ClockRead.draw_continue _ _ _ (by rfl)]
      simp only [↓reduceIte, Bool.false_eq_true,ClockRead.draw,successful,mul_zero,zero_add]
      exact mul_le_mul he.reject ht.accept (ClockRead.draw_nonneg _ _ success_nonneg)
        (sub_nonneg.mpr he.range.2)
    · rw [ClockRead.draw_continue _ _ _ (by rfl)]
      simp only [↓reduceIte,Bool.false_eq_true,ClockRead.draw,failed,mul_one]
      refine (add_le_add he.accept (mul_le_mul he.reject ht.reject
        (ClockRead.draw_nonneg _ _ failure_nonneg) (sub_nonneg.mpr he.range.2))).trans_eq ?_
      ring

end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
variable {L V : Type*} [DecidableEq L] [Fintype V] [Nonempty V]

def batch (F : (L → V) → ℝ) : List L → (L → V) → ℝ
  | [], env => F env
  | x :: xs, env => (∑ u, batch F xs (Function.update env x u)) / Fintype.card V

omit [Nonempty V] in
theorem batch_append (F : (L → V) → ℝ) (xs ys : List L) (env : L → V) :
    batch F (xs ++ ys) env = batch (batch F ys) xs env := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,batch,ih]

omit [Nonempty V] in
theorem batch_mono (F H : (L → V) → ℝ) (xs : List L) (env : L → V)
    (h : ∀ t, (∀ y ∉ xs, t y = env y) → F t ≤ H t) :
    batch F xs env ≤ batch H xs env := by
  induction xs generalizing env with
  | nil => exact h env (fun _ _ => rfl)
  | cons x xs ih =>
    rw [batch,batch]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro u _
    apply ih
    intro t ht
    apply h
    intro y hy
    simp only [List.mem_cons,not_or] at hy
    rw [ht y hy.2,Function.update_of_ne hy.1]

omit [Nonempty V] in
theorem batch_congr (F H : (L → V) → ℝ) (xs : List L) (env : L → V)
    (h : ∀ t, (∀ y ∉ xs, t y = env y) → F t = H t) :
    batch F xs env = batch H xs env :=
  (batch_mono _ _ _ _ fun t ht => (h t ht).le).antisymm
    (batch_mono _ _ _ _ fun t ht => (h t ht).symm.le)

theorem batch_const (a : ℝ) (xs : List L) (env : L → V) :
    batch (fun _ => a) xs env = a := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih =>
    have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [batch,ih,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hc]

omit [Nonempty V] in
theorem batch_scale (a : ℝ) (F : (L → V) → ℝ) (xs : List L) (env : L → V) :
    batch (fun t => a * F t) xs env = a * batch F xs env := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih => simp only [batch,ih,← mul_sum,mul_div_assoc]

theorem batch_complement (F : (L → V) → ℝ) (xs : List L) (env : L → V) :
    batch (fun t => 1 - F t) xs env = 1 - batch F xs env := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih =>
    have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [batch,ih,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      sub_div,mul_one,div_self hc]

omit [Nonempty V] in
theorem batch_fresh (F : (L → V) → ℝ) (xs : List L) (env env' : L → V)
    (h : ∀ t u, (∀ y ∈ xs, t y = u y) → F t = F u) :
    batch F xs env = batch F xs env' := by
  suffices H : ∀ pre : List L, ∀ a b : L → V,
      (∀ t u, (∀ y ∈ pre, t y = u y) → (∀ y ∉ pre, t y = a y ∧ u y = b y) → F t = F u) →
      batch F pre a = batch F pre b from H xs env env' (fun t u ht _ => h t u ht)
  intro pre
  induction pre with
  | nil => exact fun a b hab => hab a b (by simp) (by simp)
  | cons x tail ih =>
    intro a b hab
    rw [batch,batch]
    congr 1
    apply sum_congr rfl
    intro v _
    apply ih
    intro t u ht hu
    apply hab
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hm
      · by_cases hmem : y ∈ tail
        · exact ht y hmem
        · obtain ⟨h1,h2⟩ := hu y hmem
          simpa using h1.trans (by rw [Function.update_self,← Function.update_self y v b,← h2])
      · exact ht y hm
    · intro y hy
      simp only [List.mem_cons,not_or] at hy
      simpa [Function.update_of_ne hy.1] using hu y hy.2

omit [Nonempty V] in
theorem batch_product {E : Type*} (es : List E) (slots : E → List L)
    (F : E → (L → V) → ℝ) (q : E → ℝ)
    (hdep : ∀ e ∈ es, ∀ t u, (∀ y ∈ slots e, t y = u y) → F e t = F e u)
    (havg : ∀ e ∈ es, ∀ env, batch (F e) (slots e) env = q e)
    (hn : (es.flatMap slots).Nodup) (env : L → V) :
    batch (fun t => (es.map (fun e => F e t)).prod) (es.flatMap slots) env =
      (es.map q).prod := by
  induction es generalizing env with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons,List.nodup_append] at hn
    obtain ⟨_,ht,hd⟩ := hn
    let rest := fun t => (es.map (fun a => F a t)).prod
    have hr : ∀ t, batch (fun u => F e u * rest u) (es.flatMap slots) t =
        (es.map q).prod * F e t := by
      intro t
      have h1 := ih (fun a ha => hdep a (List.mem_cons_of_mem _ ha))
        (fun a ha => havg a (List.mem_cons_of_mem _ ha)) ht t
      trans batch (fun u => F e t * rest u) (es.flatMap slots) t
      · apply batch_congr
        intro u hu
        rw [hdep e (by simp) u t (fun y hy => hu y (fun hm => hd y hy y hm rfl))]
      · rw [batch_scale, mul_comm]
        unfold rest
        rw [h1]
    simp only [List.map_cons,List.prod_cons,List.flatMap_cons]
    rw [batch_append]
    change batch (batch (fun u => F e u * rest u) (es.flatMap slots)) (slots e) env = _
    rw [funext hr,batch_scale,havg e (by simp),mul_comm]

omit [Nonempty V] in
theorem batch_singletons (B : Finset L) (F : L → V → ℝ) (env : L → V) :
    batch (fun t => ∏ y ∈ B, F y (t y)) B.toList env =
      ∏ y ∈ B, ((∑ u, F y u) / Fintype.card V) := by
  have h := batch_product B.toList (fun y => [y]) (fun y t => F y (t y))
    (fun y => (∑ u, F y u) / Fintype.card V)
    (by intro e _ t u he; rw [he e (by simp)])
    (by intro e _ t; simp [batch])
    (by simpa using B.nodup_toList) env
  simpa [prod_toList] using h

omit [Nonempty V] in
theorem draw_load (xs : List L) (next : (L → V) → ClockRead L V (Option Bool))
    (env : L → V) (pay : Option Bool → ℝ) :
    (ClockRead.load next xs env).draw pay =
      batch (fun t => (next t).draw pay) xs env := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih => simp only [ClockRead.load,ClockRead.draw,batch,ih]

end
end Response.SumFree

/-! ## Independent occurrence messages for the actual residual host -/

namespace Response.SumFree
open Finset
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ} [NeZero m]

abbrev Message (H : Type) (m : ℕ) := Finset H → H → Fin m → ℝ

def rows (s T P : Finset H) :=
  (possibilities s T).filter (fun e => insert e.1 e.2 ≠ P)

def childMass (M : Message H m) (r : H → Fin m) (e : Event H) :=
  ∏ y ∈ e.2, M (insert e.1 e.2) y (r y)

def rawGate (M : Message H m) (u : Fin m) (e : Event H) (r : H → Fin m) :=
  1 - ∏ y ∈ e.2, if r y < u then M (insert e.1 e.2) y (r y) else 0

def gate (M : Message H m) (u : Fin m) (e : Event H) :=
  1 - ∏ y ∈ e.2,
    ((∑ v : Fin m, if v < u then M (insert e.1 e.2) y v else 0) / Fintype.card (Fin m))

def Ready (T P : Finset H) (r : H → Fin m) : Prop :=
  P = ∅ ∨ ∀ x ∈ T, ∃ y ∈ P, r x < r y

structure ValidMessage (s : Finset H) (M : Message H m) : Prop where
  bounds : ∀ P x u, 0 ≤ M P x u ∧ M P x u ≤ 1
  equation : ∀ P x u, SafeRows s {x} →
    M P x u = ∏ e ∈ rows s {x} P, gate M u e

omit [NeZero m] in
theorem message_rows (s T P : Finset H) (r : H → Fin m) (M : Message H m)
    (h : ValidMessage s M) (hs : SafeRows s T) :
    (∏ e ∈ rows s T P, gate M (r e.1) e) = ∏ x ∈ T, M P x (r x) := by
  classical
  have hm : ∀ e ∈ rows s T P, e.1 ∈ T := by
    intro e he
    exact (mem_filter.mp (mem_filter.mp he).1).2.1
  rw [← prod_fiberwise_of_maps_to (g := Prod.fst) hm]
  apply prod_congr rfl
  intro x hx
  have h1 : SafeRows s {x} := by
    intro y hy
    exact hs y ((singleton_subset_iff.mpr hx) hy)
  rw [h.equation P x (r x) h1]
  have he : (rows s T P).filter (fun e => e.1 = x) = rows s {x} P := by
    classical
    ext e
    simp only [rows,possibilities,mem_filter,mem_singleton]
    grind
  rw [he]
  apply prod_congr rfl
  intro e he'
  have hh : e.1 = x := mem_singleton.mp (mem_filter.mp (mem_filter.mp he').1).2.1
  rw [hh]

omit [NeZero m] in
theorem agenda_gate (s T P : Finset H) (r env : H → Fin m) (M : Message H m)
    (h : Ready T P r) (he : ∀ x ∈ T, r x = env x) :
    ((agenda s r T).map (fun e => 1 - childMass M r e)).prod =
      ∏ e ∈ rows s T P, rawGate M (env e.1) e r := by
  classical
  let A := (possibilities s T).filter fun e => ∀ y ∈ e.2, r y < r e.1
  have h1 : ((agenda s r T).map (fun e => 1 - childMass M r e)).prod =
      ∏ e ∈ A, (1 - childMass M r e) := by
    have hh : (agenda s r T).Perm A.toList := List.mergeSort_perm _ _
    rw [(hh.map (fun e => 1 - childMass M r e)).prod_eq]
    simp
  have hs : A ⊆ rows s T P := by
    intro e hm
    obtain ⟨hp,hlt⟩ := mem_filter.mp hm
    obtain ⟨_,hx,hc⟩ := mem_filter.mp hp
    apply mem_filter.mpr
    refine ⟨hp,?_⟩
    intro eq
    rcases h with rfl | h
    · exact (insert_ne_empty _ _) eq
    obtain ⟨y,hy,hl⟩ := h _ hx
    rw [← eq] at hy
    rcases mem_insert.mp hy with e'|hy
    · exact lt_irrefl _ (by rwa [e'] at hl)
    · exact (not_lt.mpr hl.le) (hlt _ hy)
  rw [h1]
  trans ∏ e ∈ A, rawGate M (env e.1) e r
  · apply prod_congr rfl
    intro e hm
    obtain ⟨hp,hlt⟩ := mem_filter.mp hm
    have hx := (mem_filter.mp hp).2.1
    rw [← he e.1 hx]
    unfold childMass rawGate
    rw [prod_ite_of_true hlt]
  · apply prod_subset hs
    intro e hr hn
    have hp := (mem_filter.mp hr).1
    have hx := (mem_filter.mp hp).2.1
    have hf : ¬ ∀ y ∈ e.2, r y < r e.1 := fun hh => hn (mem_filter.mpr ⟨hp,hh⟩)
    push Not at hf
    obtain ⟨y,hy,hl⟩ := hf
    rw [← he e.1 hx]
    unfold rawGate
    rw [prod_eq_zero hy (by simp [not_lt.mpr hl]),sub_zero]

theorem batch_gates (s T P : Finset H) (env : H → Fin m) (M : Message H m)
    (hM : ValidMessage s M) (hs : SafeRows s T) (hd : (slots s T P).Nodup) :
    batch (fun r => ∏ e ∈ rows s T P, rawGate M (env e.1) e r) (slots s T P) env =
      ∏ x ∈ T, M P x (env x) := by
  let es := (rows s T P).toList
  let F := fun e : Event H => rawGate M (env e.1) e
  let q := fun e : Event H => gate M (env e.1) e
  have hdep : ∀ e ∈ es, ∀ t u, (∀ y ∈ e.2.toList, t y = u y) → F e t = F e u := by
    intro e _ t u he
    unfold F rawGate
    congr 1
    apply prod_congr rfl
    intro y hy
    rw [he y (mem_toList.mpr hy)]
  have havg : ∀ e ∈ es, ∀ r, batch (F e) e.2.toList r = q e := by
    intro e _ r
    unfold F rawGate q gate
    rw [batch_complement]
    congr 1
    exact batch_singletons e.2
      (fun y v => if v < env e.1 then M (insert e.1 e.2) y v else 0) r
  have he := batch_product es (fun e => e.2.toList) F q hdep havg hd env
  rw [← message_rows s T P env M hM hs]
  simp only [es,F,q] at he
  simpa [slots,rows] using he

omit [NeZero m] in
theorem target_bounds (s T P : Finset H) (env : H → Fin m) (M : Message H m)
    (hM : ValidMessage s M) :
    0 ≤ (∏ x ∈ T, M P x (env x)) ∧ (∏ x ∈ T, M P x (env x)) ≤ 1 := by
  constructor
  · exact prod_nonneg fun _ _ => (hM.bounds _ _ _).1
  · have hh := prod_le_prod₀ (s := T) (f := fun x => M P x (env x)) (g := fun _ => 1)
      (fun _ _ => (hM.bounds _ _ _).1) (fun _ _ => (hM.bounds _ _ _).2)
    simpa using hh

theorem adaptive_bracket (s T P : Finset H) (env : H → Fin m) (M : Message H m)
    (hM : ValidMessage s M) (hready : Ready T P env) (k : ℕ) :
    Bracket (adaptive s (safeMask s) k T P env) (∏ x ∈ T, M P x (env x)) := by
  induction k generalizing T P env with
  | zero =>
    have h := target_bounds s T P env M hM
    exact ⟨h.1,sub_nonneg.mpr h.2⟩
  | succ k ih =>
    rw [adaptive]
    split
    case isFalse =>
      have h := target_bounds s T P env M hM
      exact ⟨h.1,sub_nonneg.mpr h.2⟩
    rename_i mask
    simp only [safeMask,decide_eq_true_eq] at mask
    obtain ⟨hs,hd,hf⟩ := mask
    let child := fun (r : H → Fin m) (e : Event H) => adaptive s (safeMask s) k e.2 (insert e.1 e.2) r
    let next := fun r => runAgenda (child r) (agenda s r T)
    let F := fun r => ∏ e ∈ rows s T P, rawGate M (env e.1) e r
    have hstep : ∀ r, (∀ y ∉ slots s T P, r y = env y) → Bracket (next r) (F r) := by
      intro r hr
      have ht : ∀ y ∈ T, r y = env y := fun y hy => hr y fun h => (hf y h).1 hy
      have hp : ∀ y ∈ P, r y = env y := fun y hy => hr y fun h => (hf y h).2 hy
      have hready' : Ready T P r := by
        rcases hready with he|he
        · exact .inl he
        right
        intro x hx
        obtain ⟨y,hy,hl⟩ := he _ hx
        exact ⟨y,hy,by rwa [ht _ hx,hp _ hy]⟩
      unfold next F
      rw [← agenda_gate s T P r env M hready' ht]
      apply agenda_bracket
      intro e he
      have ha := ((mem_agenda _ _ _ _).mp he).2
      exact ih _ _ r (.inr fun y hy => ⟨e.1,mem_insert_self _ _,ha _ hy⟩)
    have hprod : batch F (slots s T P) env = ∏ x ∈ T, M P x (env x) :=
      batch_gates s T P env M hM hs hd
    change Bracket (ClockRead.load next (slots s T P) env) _
    rw [← hprod]
    constructor
    · rw [draw_load]
      exact batch_mono _ _ _ _ (fun r hr => (hstep r hr).accept)
    · rw [draw_load,← batch_complement]
      exact batch_mono _ _ _ _ (fun r hr => (hstep r hr).reject)

def rootMean (M : Message H m) (x : H) : ℝ :=
  (∑ u : Fin m, M ∅ x u) / Fintype.card (Fin m)

theorem independent_success (s : Finset H) (x : H) (k : ℕ) (M : Message H m)
    (hM : ValidMessage s M) :
    gridPay m s x k successful ≤ rootMean M x := by
  unfold gridPay gridTree
  refine (ClockRead.prune_le _ _ _ success_nonneg rfl).trans ?_
  rw [ClockRead.draw]
  unfold rootMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro u _
  simpa using (adaptive_bracket s {x} ∅ (fun _ => u) M hM (.inl rfl) k).accept

omit [NeZero m] in
theorem unit_product {α : Type*} (a : Finset α) (f : α → ℝ)
    (h : ∀ x ∈ a, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ (∏ x ∈ a, f x) ∧ (∏ x ∈ a, f x) ≤ 1 := by
  refine ⟨prod_nonneg (fun x hx => (h x hx).1),?_⟩
  have he := prod_le_prod₀ (s := a) (f := f) (g := fun _ => 1)
    (fun x hx => (h x hx).1) (fun x hx => (h x hx).2)
  simpa using he

omit [AddCommGroup H] [Fintype H] in
theorem gate_bounds (M : Message H m) (u : Fin m) (e : Event H)
    (h : ∀ P x v, 0 ≤ M P x v ∧ M P x v ≤ 1) :
    0 ≤ gate M u e ∧ gate M u e ≤ 1 := by
  let f := fun y v => if v < u then M (insert e.1 e.2) y v else 0
  have hf : ∀ y v, 0 ≤ f y v ∧ f y v ≤ 1 := by
    intro y v
    unfold f
    split
    · exact h _ _ _
    · norm_num
  have hg : ∀ y, 0 ≤ (∑ v, f y v) / Fintype.card (Fin m) ∧
      (∑ v, f y v) / Fintype.card (Fin m) ≤ 1 := by
    intro y
    have hc : 0 < (Fintype.card (Fin m) : ℝ) := by exact_mod_cast Fintype.card_pos
    refine ⟨div_nonneg (sum_nonneg (fun v _ => (hf y v).1)) hc.le,?_⟩
    rw [div_le_iff₀ hc]
    simpa using (sum_le_sum (s := univ) (f := f y) (g := fun _ => 1)
      (fun v _ => (hf y v).2))
  have hprod := unit_product e.2 (fun y => (∑ v, f y v) / Fintype.card (Fin m)) (fun y _ => hg y)
  exact ⟨sub_nonneg.mpr hprod.2,sub_le_self _ hprod.1⟩

omit [NeZero m] [AddCommGroup H] [Fintype H] in
theorem gate_congr {M M' : Message H m} (u : Fin m) (e : Event H)
    (he : ∀ P x v, v < u → M P x v = M' P x v) : gate M u e = gate M' u e := by
  unfold gate
  congr 1
  apply prod_congr rfl
  intro y _
  congr 1
  apply sum_congr rfl
  intro v _
  split
  · exact he _ _ _ (by assumption)
  · rfl

def iterMessage (host : Finset H → H → Finset (Event H)) : ℕ → Message H m
  | 0, _, _, _ => 0
  | k+1, P, x, u => ∏ e ∈ host P x, gate (iterMessage host k) u e

omit [AddCommGroup H] [Fintype H] in
theorem iter_bounds (host : Finset H → H → Finset (Event H)) (k : ℕ) :
    ∀ P x (u : Fin m), 0 ≤ iterMessage host k P x u ∧ iterMessage host k P x u ≤ 1 := by
  induction k with
  | zero => intros; simp [iterMessage]
  | succ k ih =>
    intro P x u
    rw [iterMessage]
    exact unit_product _ _ (fun e _ => gate_bounds _ u e ih)

omit [NeZero m] [AddCommGroup H] [Fintype H] in
theorem iter_stable (host : Finset H → H → Finset (Event H)) (k : ℕ) :
    ∀ P x (u : Fin m), u.val < k → iterMessage host (k+1) P x u = iterMessage host k P x u := by
  induction k with
  | zero => intro P x u hu; omega
  | succ k ih =>
    intro P x u hu
    rw [iterMessage]
    conv_rhs => rw [iterMessage]
    apply prod_congr rfl
    intro e _
    apply gate_congr
    intro Q y v hv
    exact ih Q y v (by have : v.val < u.val := hv; omega)

def treeMessage (host : Finset H → H → Finset (Event H)) : Message H m :=
  iterMessage host m

omit [NeZero m] [AddCommGroup H] [Fintype H] in
theorem tree_equation (host : Finset H → H → Finset (Event H))
    (P : Finset H) (x : H) (u : Fin m) :
    treeMessage host P x u = ∏ e ∈ host P x, gate (treeMessage host) u e := by
  unfold treeMessage
  exact (iter_stable host m P x u u.isLt).symm

theorem tree_valid (s : Finset H) (host : Finset H → H → Finset (Event H))
    (h : ∀ P x, SafeRows s {x} → host P x = rows s {x} P) :
    ValidMessage (m := m) s (treeMessage host) := by
  refine ⟨iter_bounds host m,?_⟩
  intro P x u hx
  rw [tree_equation,h _ _ hx]

def ordinary (s : Finset H) (x : H) : Prop := x ≠ -x ∧ -x ∉ s

open scoped Classical in
def idealHost (s P : Finset H) (x : H) :=
  (rows s {x} P).filter fun e =>
    ordinary s x ∧ (∀ y ∈ e.2, ordinary s y) ∧
    (∀ y, e.2 = {y} → x + y ∈ s ∨ x - y ∈ s ∨ y - x ∈ s)

omit [NeZero m] in
theorem ideal_rows (s P : Finset H) (x : H) (h : SafeRows s {x}) :
    idealHost s P x = rows s {x} P := by
  classical
  apply filter_eq_self.mpr
  rintro ⟨z,B⟩ he
  obtain ⟨hz,hb⟩ := (mem_filter.mp (mem_filter.mp he).1).2
  change z ∈ ({x} : Finset H) at hz
  obtain rfl := mem_singleton.mp hz
  obtain ⟨hx,hc,ha⟩ := h z (by simp)
  refine ⟨⟨hx.1,hx.2.1⟩,fun y hy => ⟨(hc B hb y hy).1,(hc B hb y hy).2.1⟩,?_⟩
  intro y heq
  change B = {y} at heq
  subst B
  rcases hb with ⟨u,hu,hzu,hu',he⟩ | ⟨u,_,v,_,_,_,huv,_,he⟩
  · have : y = u := singleton_inj.mp he
    subst y
    obtain ⟨h₁,h₂,_⟩ := ha u hu hzu hu'
    rcases hu' with h'|h'|h'|h'|h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr h')
    · exact (h₁ h').elim
    · exact (h₂ h').elim
  · change ({y} : Finset H) = {u,v} at he
    have hu : u = y := mem_singleton.mp (he.symm ▸ (show u ∈ ({u,v} : Finset H) by simp))
    have hv : v = y := mem_singleton.mp (he.symm ▸ (show v ∈ ({u,v} : Finset H) by simp))
    exact (huv (hu.trans hv.symm)).elim

open scoped Classical in
def maskedMean (m : ℕ) (s : Finset H) (x : H) :=
  if clean s x then rootMean (m := m) (treeMessage (idealHost s)) x else 0

theorem grid_success_le (s : Finset H) (x : H) (k : ℕ) :
    gridPay m s x k successful ≤ maskedMean m s x := by
  classical
  unfold maskedMean
  split
  · exact independent_success s x k _ (tree_valid s _ (ideal_rows s))
  next hx =>
    have hh : safeMask s {x} ∅ = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      exact hx ((of_decide_eq_true he).1 x (mem_singleton_self x)).1
    unfold gridPay gridTree
    refine (ClockRead.prune_le _ _ _ success_nonneg rfl).trans ?_
    cases k <;> simp [ClockRead.draw,adaptive,hh,successful]



theorem bennett_of_tree_messages
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ)
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in Filter.atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hbad : Filter.Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅)
      Filter.atTop (nhds 0))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      ∀ x ∈ available t, maskedMean (M k) t x ≤ 3*Real.log (1+d k)/(2*d k))
    (hl : ∀ᶠ k in Filter.atTop, restricted (trackingGuard r g k)
      (badRate (gridLoss (M k) (depth k))) (cutoff r k) 0 ∅ ≤ 3/(16*d k)) :
    Bennett := by
  refine bennett_of_iid_grid r p d g depth M hr hsmall hscale hsize hbad ?_ hl
  filter_upwards [hc,hsize] with k hk hm
  intro t ht
  obtain ⟨hlegal,hq,hi⟩ := hk t ht
  refine ⟨hlegal,hq,?_⟩
  intro x hx
  have hpos : 0 < Fintype.card (Residues k) := Fintype.card_pos
  have : NeZero (M k) := ⟨by
    intro he
    rw [he,Nat.cast_zero] at hm
    exact (not_lt.mpr hm) (by positivity)⟩
  exact (grid_success_le t x (depth k)).trans (hi x hx)

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

def flux (ρ z : ℝ) := exp (-z - ρ*z^2)

def scalarGrid (ρ h : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => scalarGrid ρ h i + h * flux ρ (scalarGrid ρ h i)

theorem scalar_increase {ρ h : ℝ} (hh : 0 ≤ h) (i : ℕ) :
    0 ≤ scalarGrid ρ h i := by
  induction i with
  | zero => simp [scalarGrid]
  | succ i ih =>
    rw [scalarGrid]
    exact add_nonneg ih (mul_nonneg hh (exp_pos _).le)

theorem scalar_exp {ρ h : ℝ} (hr : 0 ≤ ρ) (hh : 0 ≤ h) (ht : h ≤ 1/2) (i : ℕ) :
    exp (scalarGrid ρ h i) ≤ 1 + 2*h*i := by
  induction i with
  | zero => simp [scalarGrid]
  | succ i ih =>
    let z := scalarGrid ρ h i
    have hz : 0 ≤ z := scalar_increase hh i
    have hf : flux ρ z ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_nonneg hr (sq_nonneg z)])
    have hu : 0 ≤ h * flux ρ z := mul_nonneg hh (exp_pos _).le
    have hv : h * flux ρ z ≤ 1/2 := (mul_le_of_le_one_right hh hf).trans ht
    have he : exp (h * flux ρ z) ≤ 1 + 2*(h * flux ρ z) := by
      apply (exp_bound_div_one_sub_of_interval hu (by linarith)).trans
      rw [div_le_iff₀ (by linarith : 0 < 1 - h * flux ρ z)]
      nlinarith
    have hk : exp z * flux ρ z ≤ 1 := by
      rw [flux,← exp_add,exp_le_one_iff]
      linarith [mul_nonneg hr (sq_nonneg z)]
    rw [scalarGrid,exp_add,Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_left he (exp_pos z).le).trans ?_
    change exp z ≤ _ at ih
    nlinarith [mul_le_mul_of_nonneg_left hk hh]

theorem scalar_endpoint {ρ d : ℝ} {m : ℕ} [NeZero m] (hr : 0 ≤ ρ) (hd : 0 < d)
    (hm : d / m ≤ 1/2) (hl : 4 ≤ log (1+d)) :
    scalarGrid ρ (d / m) m + 1 ≤ 3*log (1+d)/2 := by
  have h := scalar_exp hr (by positivity) hm m
  have he : 1 + 2*(d / m)*m = 1 + 2*d := by
    rw [mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne m)]
  rw [he] at h
  have hu : scalarGrid ρ (d / m) m ≤ log (1+d)+1 := by
    rw [← exp_le_exp,exp_add,exp_log (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp 1) (show 0 ≤ 1+d by positivity)]
  linarith

variable {H : Type} {m : ℕ}

def cumulative (M : Message H m) (P : Finset H) (x : H) (i : ℕ) :=
  (∑ u : Fin m, if u.val < i then M P x u else 0) / Fintype.card (Fin m)

theorem cumulative_zero (M : Message H m) (P : Finset H) (x : H) :
    cumulative M P x 0 = 0 := by simp [cumulative]

theorem cumulative_succ (M : Message H m) (P : Finset H) (x : H) (u : Fin m) :
    cumulative M P x (u.val+1) = cumulative M P x u.val + M P x u / m := by
  have he : ∀ v : Fin m, (if v.val < u.val+1 then M P x v else 0) =
      (if v.val < u.val then M P x v else 0) + (if v = u then M P x v else 0) := by
    intro v
    by_cases h : v = u
    · simp [h]
    have : v.val ≠ u.val := fun a => h (Fin.ext a)
    simp [h,show v.val < u.val+1 ↔ v.val < u.val by omega]
  simp only [cumulative,he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,Fintype.card_fin,add_div]

theorem cumulative_full (M : Message H m) (x : H) :
    cumulative M ∅ x m = rootMean M x := by
  simp [cumulative,rootMean]

def deviation (M : Message H m) (d ρ : ℝ) (x : H) (i : ℕ) :=
  d * cumulative M ∅ x i - scalarGrid ρ (d/m) i

theorem deviation_succ (M : Message H m) (d ρ : ℝ) (x : H) (u : Fin m) :
    deviation M d ρ x (u.val+1) = deviation M d ρ x u.val +
      (d/m)*(M ∅ x u - flux ρ (scalarGrid ρ (d/m) u.val)) := by
  unfold deviation
  rw [cumulative_succ,scalarGrid]
  ring

theorem root_mean_bound [NeZero m] (M : Message H m) (x : H)
    {ρ d : ℝ} (hr : 0 ≤ ρ) (hd : 0 < d) (hm : d / m ≤ 1/2)
    (hl : 4 ≤ log (1+d)) (hx : deviation M d ρ x m ≤ 1) :
    rootMean M x ≤ 3*log (1+d)/(2*d) := by
  rw [deviation,cumulative_full] at hx
  rw [le_div_iff₀ (by positivity : 0 < 2*d)]
  linarith [scalar_endpoint hr hd hm hl]

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

theorem exp_minus_one {x a : ℝ} (ha : 0 ≤ a) (hx : x ≤ a) :
    |exp x - 1| ≤ exp a * |x| := by
  rcases le_total 0 x with hp | hn
  · rw [abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr (one_le_exp hp))]
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add,neg_add_cancel,exp_zero] at hh
    nlinarith [mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) hp]
  · rw [abs_of_nonpos hn,abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr hn))]
    nlinarith [add_one_le_exp x,mul_le_mul_of_nonneg_right (one_le_exp ha) (neg_nonneg.mpr hn)]

theorem scalar_contract {μ a t : ℝ} (hm : |μ| ≤ 1) (ha : 0 ≤ a) (hb : a ≤ 2)
    (ht : 0 ≤ t) (hu : t * exp 2 * 2 ≤ 1) :
    |μ + t * (exp (-μ*a)-1)| ≤ |μ| := by
  have hh : |-μ*a| ≤ 2*|μ| := by
    rw [abs_mul,abs_neg,abs_of_nonneg ha,mul_comm]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have he := exp_minus_one (by norm_num : (0 : ℝ) ≤ 2)
    (show -μ*a ≤ 2 by linarith [le_abs_self (-μ*a)])
  have h : |t * (exp (-μ*a)-1)| ≤ |μ| := by
    rw [abs_mul,abs_of_nonneg ht]
    calc
      _ ≤ t * (exp 2 * (2*|μ|)) := mul_le_mul_of_nonneg_left
        (he.trans (mul_le_mul_of_nonneg_left hh (exp_pos _).le)) ht
      _ = (t*exp 2*2)*|μ| := by ring
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hu
  rcases le_total 0 μ with hp | hn
  · have hs := mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) ha)))
    rw [abs_of_nonneg hp] at h ⊢
    rw [abs_le] at h ⊢
    constructor <;> linarith
  · have hs := mul_nonneg ht (sub_nonneg.mpr
      (one_le_exp (mul_nonneg (neg_nonneg.mpr hn) ha)))
    rw [abs_of_nonpos hn] at h ⊢
    rw [abs_le] at h ⊢
    constructor <;> linarith

variable {H : Type}

/-- On a finite support take absolute mean plus a norm of the centered vector. -/
structure Oscillation (A : Finset H) where
  mean : (H → ℝ) → ℝ
  energy : (H → ℝ) → ℝ
  cost : ℝ
  cost_pos : 0 ≤ cost
  zero : energy (fun _ => 0) = 0
  nonneg : ∀ x, 0 ≤ energy x
  mean_le : ∀ x, |mean x| ≤ energy x
  control : ∀ x v, v ∈ A → |x v| ≤ cost * energy x
  shift : ∀ x a, energy (fun v => x v + a) = energy x - |mean x| + |mean x + a|
  perturb : ∀ x y t, 0 ≤ t → energy (fun v => x v + t*y v) ≤ energy x + t*energy y

def discrepancy (M : Message H m) (d ρ μ : ℝ) (u : Fin m) (x : H) :=
  let z := scalarGrid ρ (d/m) u.val
  M ∅ x u / flux ρ z - exp (-μ*(1 + 2*ρ*z + ρ*μ))

def δrow (M : Message H m) (d ρ : ℝ) (i : ℕ) (x : H) := deviation M d ρ x i

theorem osc_step {A : Finset H} (O : Oscillation A) (M : Message H m)
    (d ρ : ℝ) (u : Fin m)
    (hm : |O.mean (δrow M d ρ u.val)| ≤ 1)
    (ha : let μ := O.mean (δrow M d ρ u.val)
          let z := scalarGrid ρ (d/m) u.val
          0 ≤ 1 + 2*ρ*z + ρ*μ ∧ 1 + 2*ρ*z + ρ*μ ≤ 2)
    (ht : 0 ≤ d / m * flux ρ (scalarGrid ρ (d/m) u.val))
    (hu : d / m * flux ρ (scalarGrid ρ (d/m) u.val) * exp 2 * 2 ≤ 1) :
    O.energy (δrow M d ρ (u.val+1)) ≤ O.energy (δrow M d ρ u.val) +
      (d/m * flux ρ (scalarGrid ρ (d/m) u.val)) *
        O.energy (discrepancy M d ρ (O.mean (δrow M d ρ u.val)) u) := by
  let x := δrow M d ρ u.val
  let z := scalarGrid ρ (d/m) u.val
  let μ := O.mean x
  let a := 1 + 2*ρ*z + ρ*μ
  let t := d/m * flux ρ z
  let c := t * (exp (-μ*a)-1)
  let y := discrepancy M d ρ μ u
  have hid : δrow M d ρ (u.val+1) = fun v => x v + c + t * y v := by
    funext v
    change deviation _ _ _ _ _ = _
    rw [deviation_succ]
    change x v + (d/m)*(M ∅ v u - flux ρ z) =
      x v + t * (exp (-μ*a)-1) + t * (M ∅ v u / flux ρ z - exp (-μ*a))
    unfold t
    have hp : flux ρ z ≠ 0 := (exp_pos _).ne'
    field_simp
    ring
  rw [hid]
  refine (O.perturb (fun v => x v + c) y t ht).trans ?_
  rw [O.shift]
  have hc : |O.mean x + c| ≤ |O.mean x| := scalar_contract hm ha.1 ha.2 ht hu
  exact add_le_add_left (by linarith : O.energy x - |O.mean x| + |O.mean x + c| ≤ O.energy x) _

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

theorem scalar_mono {h ρ : ℝ} (hh : 0 ≤ h) : Monotone (scalarGrid ρ h) := by
  apply monotone_nat_of_le_succ
  intro i
  conv_rhs => rw [scalarGrid]
  exact le_add_of_nonneg_right (mul_nonneg hh (exp_pos _).le)

theorem iteration_barrier {a b r rateK ε z t : ℝ} (hε : 0 ≤ ε)
    (hl : 0 ≤ rateK) (ht : 0 ≤ t)
    (ha : a + ε ≤ ε * exp (rateK*z))
    (hr : r ≤ rateK * (a+ε)) (hb : b ≤ a + t*r) :
    b + ε ≤ ε * exp (rateK*(z+t)) := by
  calc
    _ ≤ (a+ε) * (rateK*t+1) := by nlinarith [mul_le_mul_of_nonneg_left hr ht]
    _ ≤ ε * exp (rateK*z) * (rateK*t+1) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ ε * exp (rateK*z) * exp (rateK*t) := mul_le_mul_of_nonneg_left
        (add_one_le_exp _) (by positivity)
    _ = _ := by rw [mul_assoc,← exp_add,mul_add]

variable {H : Type} {m : ℕ} {A : Finset H}

structure GridBudget (O : Oscillation A) (M : Message H m) (d ρ : ℝ) where
  rateK : ℝ
  ε : ℝ
  rate : 0 ≤ rateK
  noise : 0 ≤ ε
  positive : 0 < d
  mix : 0 ≤ ρ
  mesh : d / m * exp 2 * 2 ≤ 1
  slope : ρ*(2*scalarGrid ρ (d/m) m + 1) ≤ 1
  small : (O.cost + 1) * (ε * exp (rateK * scalarGrid ρ (d/m) m)) ≤ 1
  local_bound : ∀ u : Fin m, let x := δrow M d ρ u.val
    |O.mean x| ≤ 1 → (∀ v ∈ A, |x v| ≤ 1) →
      O.energy (discrepancy M d ρ (O.mean x) u) ≤ rateK * (O.energy x + ε)

namespace GridBudget
variable {O : Oscillation A} {M : Message H m} {d ρ : ℝ}
variable (b : GridBudget O M d ρ)

theorem inside (i : ℕ) (hi : i ≤ m)
    (h : O.energy (δrow M d ρ i) + b.ε ≤ b.ε * exp (b.rateK * scalarGrid ρ (d/m) i)) :
    |O.mean (δrow M d ρ i)| ≤ 1 ∧ ∀ v ∈ A, |δrow M d ρ i v| ≤ 1 := by
  have hh : 0 ≤ d / m := div_nonneg b.positive.le (by positivity)
  have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (scalar_mono (ρ := ρ) hh hi) b.rate)) b.noise
  have hx : O.energy (δrow M d ρ i) ≤ b.ε * exp (b.rateK * scalarGrid ρ (d/m) m) :=
    (le_add_of_nonneg_right b.noise).trans (h.trans he)
  have hh' := (mul_le_mul_of_nonneg_left hx (show 0 ≤ O.cost+1 by linarith [O.cost_pos])).trans b.small
  have hz := O.nonneg (δrow M d ρ i)
  constructor
  · exact (O.mean_le _).trans (by nlinarith [mul_nonneg O.cost_pos hz])
  intro v hv
  exact (O.control _ v hv).trans (by linarith)

theorem propagate (i : ℕ) (hi : i ≤ m) :
    O.energy (δrow M d ρ i) + b.ε ≤ b.ε * exp (b.rateK * scalarGrid ρ (d/m) i) := by
  induction i with
  | zero =>
    have he : δrow M d ρ 0 = fun _ => 0 := by
      funext x
      simp [δrow,deviation,cumulative_zero,scalarGrid]
    rw [he,O.zero]
    simp [scalarGrid]
  | succ i ih =>
    let u : Fin m := ⟨i,hi⟩
    have hi' : i ≤ m := by omega
    have he := ih hi'
    obtain ⟨hm,hx⟩ := b.inside i hi' he
    have hh : 0 ≤ d/m := div_nonneg b.positive.le (by positivity)
    let z := scalarGrid ρ (d/m) i
    let μ := O.mean (δrow M d ρ i)
    have hz : 0 ≤ z := scalar_increase hh _
    have ht : 0 ≤ d/m * flux ρ z := mul_nonneg hh (exp_pos _).le
    have hp : flux ρ z ≤ 1 := exp_le_one_iff.mpr (by linarith [mul_nonneg b.mix (sq_nonneg z)])
    have hu : d/m * flux ρ z * exp 2 * 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hh hp)
        (exp_pos _).le) (by norm_num : (0 : ℝ) ≤ 2)).trans b.mesh
    have H : z ≤ scalarGrid ρ (d/m) m := scalar_mono hh hi'
    have hs : ρ*(2*z+1) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) b.mix).trans b.slope
    have ha : 0 ≤ 1+2*ρ*z+ρ*μ ∧ 1+2*ρ*z+ρ*μ ≤ 2 := by
      obtain ⟨ha,hb⟩ := abs_le.mp (show |μ| ≤ 1 from hm)
      constructor <;> nlinarith [mul_nonneg b.mix hz,
        mul_le_mul_of_nonneg_left ha b.mix,mul_le_mul_of_nonneg_left hb b.mix]
    rw [scalarGrid]
    exact iteration_barrier b.noise b.rate ht he (b.local_bound u hm hx)
      (osc_step O M d ρ u hm ha ht hu)

include b in
theorem conclusion (x : H) (hx : x ∈ A) : |deviation M d ρ x m| ≤ 1 :=
  (b.inside m le_rfl (b.propagate m le_rfl)).2 x hx

include b in
theorem endpoint [NeZero m] (hl : 4 ≤ log (1+d)) (x : H) (hx : x ∈ A) :
    rootMean M x ≤ 3*log (1+d)/(2*d) := by
  have hh : 0 ≤ d/m := div_nonneg b.positive.le (by positivity)
  have hm : d/m ≤ 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (one_le_exp (by norm_num : (0 : ℝ) ≤ 2)) hh,b.mesh]
  exact root_mean_bound M x b.mix b.positive hm hl (le_trans (le_abs_self _) (b.conclusion x hx))

end GridBudget
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section

open scoped Classical in
def ordinarySet {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] (s : Finset H) :=
  (available s).filter (ordinary s)

theorem bennett_of_local_grid
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ)
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in Filter.atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hbad : Filter.Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅)
      Filter.atTop (nhds 0))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      4 ≤ Real.log (1+d k) ∧
      ∃ (ρ : ℝ) (O : Oscillation (ordinarySet t)),
        Nonempty (GridBudget O (treeMessage (m := M k) (idealHost t)) (d k) ρ))
    (hl : ∀ᶠ k in Filter.atTop, restricted (trackingGuard r g k)
      (badRate (gridLoss (M k) (depth k))) (cutoff r k) 0 ∅ ≤ 3/(16*d k)) :
    Bennett := by
  refine bennett_of_tree_messages r p d g depth M hr hsmall hscale hsize hbad ?_ hl
  filter_upwards [hc,hsize] with k hk hm
  intro t ht
  obtain ⟨hlegal,hq,hlog,ρ,O,⟨b⟩⟩ := hk t ht
  refine ⟨hlegal,hq,?_⟩
  intro x hx
  have hpos : 0 < Fintype.card (Residues k) := Fintype.card_pos
  have : NeZero (M k) := ⟨by
    intro he
    rw [he,Nat.cast_zero] at hm
    exact (not_lt.mpr hm) (by positivity)⟩
  classical
  unfold maskedMean
  split
  next h => exact b.endpoint hlog x (mem_filter.mpr ⟨hx,h.1,h.2.1⟩)
  next =>
    have := b.positive
    have : 0 < Real.log (1+d k) := by linarith
    positivity

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ}

theorem ideal_erase (s P : Finset H) (x : H) :
    idealHost s P x = (idealHost s ∅ x).filter (fun e => insert e.1 e.2 ≠ P) := by
  classical
  ext e
  simp only [idealHost,rows,mem_filter,insert_ne_empty,ne_eq,not_false_eq_true,and_true]
  tauto

theorem ideal_member (s : Finset H) (x : H) {e : Event H} (he : e ∈ idealHost s ∅ x) :
    e.1 = x ∧ x ∉ e.2 ∧ e.2.Nonempty ∧ e.2 ⊆ ordinarySet s ∧
      (e.2.card = 1 ∨ e.2.card = 2) := by
  classical
  obtain ⟨h,_,ho,_⟩ := mem_filter.mp he
  obtain ⟨hx,hc⟩ := (mem_filter.mp (mem_filter.mp h).1).2
  have ha := candidate_available hc
  have hx' := mem_singleton.mp hx
  refine ⟨hx',?_,hc.nonempty,fun y hy => mem_filter.mpr ⟨ha hy,ho y hy⟩,?_⟩
  · rw [← hx']
    rcases hc with ⟨y,_,hxy,_,he'⟩ | ⟨y,_,z,_,hxy,hxz,_,_,he'⟩
    · simp [he',hxy]
    · simp [he',hxy,hxz]
  · rcases hc with ⟨y,_,_,_,he'⟩ | ⟨y,_,z,_,_,_,hyz,_,he'⟩
    · simp [he']
    · simp [he',hyz]

theorem ideal_injective (s : Finset H) (x : H) (e f : Event H)
    (he : e ∈ idealHost s ∅ x) (hf : f ∈ idealHost s ∅ x)
    (h : insert e.1 e.2 = insert f.1 f.2) : e = f := by
  obtain ⟨he₁,he₂,_⟩ := ideal_member s x he
  obtain ⟨hf₁,hf₂,_⟩ := ideal_member s x hf
  rw [he₁,hf₁] at h
  apply Prod.ext (he₁.trans hf₁.symm)
  simpa [erase_insert he₂,erase_insert hf₂] using congrArg (fun T : Finset H => T.erase x) h

variable [NeZero m]

abbrev idealMessage (m : ℕ) (s : Finset H) : Message H m :=
  treeMessage (idealHost s)

theorem parent_comparison (s P : Finset H) (x : H) (u : Fin m)
    {b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ e ∈ idealHost s ∅ x, 1-b ≤ gate (idealMessage m s) u e) :
    let M := idealMessage m s
    (1-b)*M P x u ≤ M ∅ x u ∧ M ∅ x u ≤ M P x u := by
  let M := idealMessage m s
  let F := fun e => gate M u e
  let S := idealHost s ∅ x
  let T := S.filter (fun e => ¬ insert e.1 e.2 ≠ P)
  have he : M P x u * (∏ e ∈ T, F e) = M ∅ x u := by
    unfold M idealMessage
    rw [tree_equation,ideal_erase,tree_equation _ ∅]
    exact prod_filter_mul_prod_filter_not S (fun e => insert e.1 e.2 ≠ P) F
  have hm := (tree_valid (m := m) s _ (ideal_rows s)).bounds
  have hh : 1-b ≤ (∏ e ∈ T, F e) ∧ (∏ e ∈ T, F e) ≤ 1 := by
    rcases T.eq_empty_or_nonempty with h | ⟨e,h⟩
    · simp [h,hb]
    obtain ⟨he',hp⟩ := mem_filter.mp h
    rw [prod_eq_single_of_mem e h]
    · exact ⟨hg e he',(gate_bounds M u e hm).2⟩
    intro f hf hne
    obtain ⟨hf',hq⟩ := mem_filter.mp hf
    exact (hne (ideal_injective s x f e hf' he'
      ((not_not.mp hq).trans (not_not.mp hp).symm))).elim
  change (1-b)*M P x u ≤ M ∅ x u ∧ M ∅ x u ≤ M P x u
  rw [← he,mul_comm (M P x u)]
  exact ⟨mul_le_mul_of_nonneg_right hh.1 (hm P x u).1,
    mul_le_of_le_one_left (hm P x u).1 hh.2⟩

theorem small_gate (s : Finset H) (x : H) (u : Fin m) {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ 1)
    (h : ∀ P y, y ∈ ordinarySet s → cumulative (idealMessage m s) P y u.val ≤ b)
    (e : Event H) (he : e ∈ idealHost s ∅ x) :
    1-b ≤ gate (idealMessage m s) u e := by
  obtain ⟨_,_,_,hs,hc⟩ := ideal_member s x he
  let M := idealMessage m s
  let P := insert e.1 e.2
  have hm := (tree_valid (m := m) s _ (ideal_rows s)).bounds
  apply sub_le_sub_left
  change (∏ y ∈ e.2, cumulative M P y u.val) ≤ b
  have hn : ∀ y ∈ e.2, 0 ≤ cumulative M P y u.val := by
    intro y _
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro v _
    split
    · exact (hm P y v).1
    · exact le_rfl
  refine (prod_le_prod₀ (g := fun _ => b) hn (fun y hy => h P y (hs hy))).trans ?_
  rw [prod_const]
  rcases hc with hc | hc <;> rw [hc] <;> nlinarith

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ} [NeZero m]

theorem cumulative_mono (s P : Finset H) (x : H) :
    Monotone (cumulative (idealMessage m s) P x) := by
  intro i j hij
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro v _
  by_cases h : v.val < i
  · simp [h,lt_of_lt_of_le h hij]
  simp only [ite_eq_right h]
  split
  · exact ((tree_valid (m := m) s _ (ideal_rows s)).bounds P x v).1
  · exact le_rfl

theorem parent_integral (s : Finset H) {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ 1/4)
    (n : ℕ) (hn : n ≤ m)
    (h : ∀ x ∈ ordinarySet s, cumulative (idealMessage m s) ∅ x n ≤ b) :
    ∀ P x, x ∈ ordinarySet s →
      let M := idealMessage m s
      (1-2*b)*cumulative M P x n ≤ cumulative M ∅ x n ∧
      cumulative M ∅ x n ≤ cumulative M P x n ∧ cumulative M P x n ≤ 2*b := by
  induction n with
  | zero => simp [cumulative_zero,hb]
  | succ n ih =>
    let u : Fin m := ⟨n,hn⟩
    let M := idealMessage m s
    have hh : ∀ x ∈ ordinarySet s, cumulative M ∅ x n ≤ b := fun x hx =>
      (cumulative_mono s ∅ x (Nat.le_succ n)).trans (h x hx)
    have hprev := ih (by omega) hh
    intro P x hx
    obtain ⟨ha,hc,_⟩ := hprev P x hx
    have hg := small_gate s x u (by linarith : 0 ≤ 2*b) (by linarith)
      (fun Q y hy => (hprev Q y hy).2.2)
    obtain ⟨hs,hr⟩ := parent_comparison s P x u (by linarith : 0 ≤ 2*b) hg
    have hd : 0 ≤ (m : ℝ) := by positivity
    have ha' : (1-2*b)*cumulative M P x (n+1) ≤ cumulative M ∅ x (n+1) := by
      rw [cumulative_succ _ _ _ u,cumulative_succ _ _ _ u,mul_add,← mul_div_assoc]
      exact add_le_add ha (div_le_div_of_nonneg_right hs hd)
    refine ⟨ha',?_,?_⟩
    · rw [cumulative_succ _ _ _ u,cumulative_succ _ _ _ u]
      exact add_le_add hc (div_le_div_of_nonneg_right hr hd)
    · have h0 : 0 ≤ cumulative M P x (n+1) :=
        (cumulative_zero M P x).symm.le.trans (cumulative_mono s P x (Nat.zero_le _))
      nlinarith [ha'.trans (h x hx)]

theorem parent_error (s : Finset H) {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ 1/4)
    (n : ℕ) (hn : n ≤ m)
    (h : ∀ x ∈ ordinarySet s, cumulative (idealMessage m s) ∅ x n ≤ b)
    (P : Finset H) (x : H) (hx : x ∈ ordinarySet s) :
    |cumulative (idealMessage m s) P x n - cumulative (idealMessage m s) ∅ x n| ≤ 4*b^2 := by
  obtain ⟨hl,hr,hu⟩ := parent_integral s hb ht n hn h P x hx
  rw [abs_of_nonneg (sub_nonneg.mpr hr)]
  nlinarith

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

theorem log_gate_error {x y r : ℝ} (_hy : 0 ≤ y) (hs : y ≤ 1/2)
    (hx : x ≤ y) (hr : y-x ≤ r) : |log (1-y)+x| ≤ r+2*y^2 := by
  have hp : 0 < 1-y := by linarith
  have hu := log_le_sub_one_of_pos hp
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  have hb : (1-y)⁻¹-1 ≤ y + 2*y^2 := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 1 - 2*y by linarith)]
  rw [abs_le]
  constructor <;> nlinarith

theorem log_gate_pair {x y X Y b : ℝ} (hb : 0 ≤ b) (hs : b ≤ 1/4)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ b)
    (ha : x ≤ X) (hc : y ≤ Y) (hd : Y ≤ 2*b) (he : X ≤ 2*b)
    (hi : X-x ≤ 4*b^2) (hj : Y-y ≤ 4*b^2) :
    |log (1-X*Y)+x*y| ≤ 20*b^3 := by
  have hY := hy.trans hc
  have hX := hx.trans ha
  have hp := mul_nonneg hX hY
  have hu : X*Y ≤ 4*b^2 := by nlinarith [mul_le_mul he hd hY (by linarith)]
  have hr : X*Y-x*y ≤ 12*b^3 := by
    nlinarith [mul_le_mul hi hd hY (by positivity),mul_le_mul hj hx' hx (by positivity)]
  have hq : (X*Y)^2 ≤ 4*b^3 := by
    nlinarith [pow_le_pow_left₀ hp hu 2,mul_le_mul_of_nonneg_right hs (pow_nonneg hb 3)]
  exact (log_gate_error hp (by nlinarith) (mul_le_mul ha hc hy hX) hr).trans (by linarith)

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ} [NeZero m]

def eventHazard (M : Message H m) (i : ℕ) (e : Event H) :=
  ∏ y ∈ e.2, cumulative M ∅ y i

def gateCost (b : ℝ) (e : Event H) := if e.2.card = 1 then 12*b^2 else 20*b^3

theorem event_remainder (s : Finset H) {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ 1/4)
    (u : Fin m) (h : ∀ x ∈ ordinarySet s, cumulative (idealMessage m s) ∅ x u.val ≤ b)
    (x : H) (e : Event H) (he : e ∈ idealHost s ∅ x) :
    |log (gate (idealMessage m s) u e) + eventHazard (idealMessage m s) u.val e| ≤ gateCost b e := by
  let M := idealMessage m s
  let P := insert e.1 e.2
  let c := fun y => cumulative M ∅ y u.val
  let C := fun y => cumulative M P y u.val
  have hc : ∀ y ∈ e.2, 0 ≤ c y ∧ c y ≤ b ∧ c y ≤ C y ∧ C y ≤ 2*b ∧ C y-c y ≤ 4*b^2 := by
    intro y hy
    have hs := (ideal_member s x he).2.2.2.1 hy
    have h0 : 0 ≤ c y := (cumulative_zero M ∅ y).symm.le.trans
      (cumulative_mono s ∅ y (Nat.zero_le _))
    have hh := parent_integral s hb ht _ u.isLt.le h P y hs
    exact ⟨h0,h y hs,hh.2.1,hh.2.2,(le_abs_self _).trans (parent_error s hb ht _ u.isLt.le h P y hs)⟩
  change |log (1-∏ y ∈ e.2, C y)+(∏ y ∈ e.2, c y)| ≤
    if e.2.card = 1 then 12*b^2 else 20*b^3
  classical
  obtain ha := (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2.2
  rcases ha with ⟨y,_,_,_,hy⟩ | ⟨y,_,z,_,_,_,hyz,_,hy⟩
  · obtain ⟨h0,_,hl,hu,hr⟩ := hc y (by simp [hy])
    simp [hy]
    exact (log_gate_error (h0.trans hl) (by linarith) hl hr).trans (by nlinarith)
  · obtain ⟨h0,h1,h2,h3,h4⟩ := hc y (by simp [hy])
    obtain ⟨g0,_,g2,g3,g4⟩ := hc z (by simp [hy])
    simpa [hy,hyz] using log_gate_pair hb ht h0 g0 h1 h2 g2 g3 h3 h4 g4

theorem row_remainder (s : Finset H) {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ 1/4)
    (u : Fin m) (h : ∀ x ∈ ordinarySet s, cumulative (idealMessage m s) ∅ x u.val ≤ b)
    (x : H) :
    let M := idealMessage m s
    0 < M ∅ x u ∧ |log (M ∅ x u) + ∑ e ∈ idealHost s ∅ x, eventHazard M u.val e| ≤
      ∑ e ∈ idealHost s ∅ x, gateCost b e := by
  let M := idealMessage m s
  have hg : ∀ e ∈ idealHost s ∅ x, 0 < gate M u e := by
    intro e he
    have he' := small_gate s x u (by linarith : 0 ≤ 2*b) (by linarith)
      (fun P y hy => (parent_integral s hb ht _ u.isLt.le h P y hy).2.2) e he
    exact (show 0 < 1-2*b by linarith).trans_le he'
  dsimp only [idealMessage]
  rw [tree_equation]
  refine ⟨prod_pos hg,?_⟩
  rw [log_prod (fun e he => (hg e he).ne'),← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (event_remainder s hb ht u h x))

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

def profile (d z : ℝ) (x : H → ℝ) (e : Event H) :=
  ∏ y ∈ e.2, (z+x y)/d

def constantProfile (d z μ : ℝ) (e : Event H) :=
  ((z+μ)/d)^e.2.card

def centeredGraph (d μ : ℝ) (x : H → ℝ) (e : Event H) :=
  if e.2.card = 1 then (∑ y ∈ e.2, x y - μ)/d else 0

def tripleEnvelope (d Z μ : ℝ) (x : H → ℝ) (e : Event H) :=
  if e.2.card = 1 then 0 else ((Z+1)/d^2) * ∑ y ∈ e.2, |x y - μ|

theorem profile_pair {d z Z μ x y : ℝ} (hz : 0 ≤ z) (hZ : z ≤ Z)
    (hy : |y| ≤ 1) (hμ : |μ| ≤ 1) :
    |(z+x)/d*((z+y)/d) - ((z+μ)/d)^2| ≤
      ((Z+1)/d^2) * (|x-μ|+|y-μ|) := by
  have he : (z+x)/d*((z+y)/d) - ((z+μ)/d)^2 =
      ((z+y)*(x-μ) + (z+μ)*(y-μ))/d^2 := by ring
  have hy' : |z+y| ≤ Z+1 := (abs_add_le _ _).trans (add_le_add
    (by rwa [abs_of_nonneg hz]) hy)
  have hm' : |z+μ| ≤ Z+1 := (abs_add_le _ _).trans (add_le_add
    (by rwa [abs_of_nonneg hz]) hμ)
  rw [he,abs_div,abs_of_nonneg (sq_nonneg d),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hy' (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hm' (abs_nonneg _))

theorem profile_compare (s : Finset H) (v : H) (e : Event H) (he : e ∈ idealHost s ∅ v)
    {d z Z μ : ℝ} {x : H → ℝ} (hz : 0 ≤ z) (hZ : z ≤ Z)
    (hx : ∀ y ∈ ordinarySet s, |x y| ≤ 1) (hμ : |μ| ≤ 1) :
    |profile d z x e - constantProfile d z μ e - centeredGraph d μ x e| ≤
      tripleEnvelope d Z μ x e := by
  classical
  have hs := (ideal_member s v he).2.2.2.1
  obtain ha := (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2.2
  rcases ha with ⟨y,_,_,_,hy⟩ | ⟨y,_,w,_,_,_,hyw,_,hy⟩
  · simp [hy,profile,constantProfile,centeredGraph,tripleEnvelope]
    ring
  · have hw := hx w (hs (by simp [hy]))
    simpa [hy,hyw,div_mul_div_comm,← sq,profile,constantProfile,centeredGraph,tripleEnvelope] using
      profile_pair (x := x y) (d := d) hz hZ hw hμ

def hostSum (s : Finset H) (f : Event H → ℝ) (v : H) :=
  ∑ e ∈ idealHost s ∅ v, f e

theorem profile_sum (s : Finset H) (v : H)
    {d z Z μ : ℝ} {x : H → ℝ} (hz : 0 ≤ z) (hZ : z ≤ Z)
    (hx : ∀ y ∈ ordinarySet s, |x y| ≤ 1) (hμ : |μ| ≤ 1) :
    |hostSum s (profile d z x) v - hostSum s (constantProfile d z μ) v -
      hostSum s (centeredGraph d μ x) v| ≤ hostSum s (tripleEnvelope d Z μ x) v := by
  unfold hostSum
  rw [← sum_sub_distrib,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun e he => profile_compare s v e he hz hZ hx hμ))

theorem scalar_exp_compare {q z ρ μ G T R S F a : ℝ}
    (hq : 0 < q) (hlog : |log q + S| ≤ a)
    (hdeg : |F - ((z+μ) + ρ*(z+μ)^2)| ≤ a)
    (hlin : |S-F-G| ≤ T)
    (hmag : |G|+T+2*a ≤ R)
    (hμ : |μ| ≤ 1) (hs : |1+2*ρ*z+ρ*μ| ≤ 2) :
    |q / flux ρ z - exp (-μ*(1+2*ρ*z+ρ*μ))| ≤
      exp (2+R)*(|G|+T+2*a) := by
  let c := -μ*(1+2*ρ*z+ρ*μ)
  let w := log q + z + ρ*z^2 - c
  have hc : c ≤ 2 := by
    apply (le_abs_self _).trans
    unfold c
    rw [abs_mul,abs_neg]
    nlinarith [abs_nonneg μ,abs_nonneg (1+2*ρ*z+ρ*μ)]
  have hw : |w| ≤ |G|+T+2*a := by
    rw [abs_le] at hlog hdeg hlin ⊢
    unfold w c
    constructor <;> linarith [le_abs_self G,neg_le_abs G]
  have hR : 0 ≤ R := (abs_nonneg _).trans (hw.trans hmag)
  have he : q / flux ρ z - exp c = exp c * (exp w-1) := by
    rw [mul_sub,mul_one,← exp_add,flux]
    have : c+w = log q - (-z-ρ*z^2) := by unfold w; ring
    rw [this,exp_sub (log q),exp_log hq]
  rw [he,abs_mul,abs_of_pos (exp_pos _),exp_add]
  have hh := exp_minus_one hR ((le_abs_self _).trans (hw.trans hmag))
  rw [mul_assoc]
  exact mul_le_mul (exp_le_exp.mpr hc)
    (hh.trans (mul_le_mul_of_nonneg_left hw (exp_pos _).le)) (abs_nonneg _) (exp_pos _).le

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

structure HostBounds (s : Finset H) (O : Oscillation (ordinarySet s)) (d ρ Z : ℝ) where
  κ : ℝ
  a : ℝ
  R : ℝ
  ε : ℝ
  rate : 0 ≤ κ
  noise : 0 ≤ ε
  positive : 0 < d
  mix : 0 ≤ ρ
  slope : ρ*(2*Z+1) ≤ 1
  sparse : (Z+1)/d ≤ 1/4
  absorb : 2*a ≤ κ*ε
  cost : ∀ v ∈ ordinarySet s, hostSum s (gateCost ((Z+1)/d)) v ≤ a
  degree : ∀ v ∈ ordinarySet s, ∀ z μ : ℝ, 0 ≤ z → z ≤ Z → |μ| ≤ 1 →
    |hostSum s (constantProfile d z μ) v - ((z+μ) + ρ*(z+μ)^2)| ≤ a
  majorize : ∀ f g t : H → ℝ, (∀ v ∈ ordinarySet s,
      |f v| ≤ exp (2+R)*(|g v|+t v+2*a)) →
    O.energy f ≤ 3*exp (2+R)*(O.energy g + O.energy t + 2*a)
  centered : ∀ x : H → ℝ, |O.mean x| ≤ 1 → (∀ v ∈ ordinarySet s, |x v| ≤ 1) →
    let G := hostSum s (centeredGraph d (O.mean x) x)
    let T := hostSum s (tripleEnvelope d Z (O.mean x) x)
    O.energy G + O.energy T ≤ κ*O.energy x ∧
      ∀ v ∈ ordinarySet s, |G v|+T v+2*a ≤ R

namespace HostBounds
variable {s : Finset H} {O : Oscillation (ordinarySet s)} {d ρ Z : ℝ}
variable (B : HostBounds s O d ρ Z)

theorem profile_error {m : ℕ} [NeZero m] (u : Fin m)
    (hZ : scalarGrid ρ (d/m) u.val ≤ Z)
    (hx : ∀ v ∈ ordinarySet s, |δrow (idealMessage m s) d ρ u.val v| ≤ 1)
    (v : H) (hv : v ∈ ordinarySet s) :
    let z := scalarGrid ρ (d/m) u.val
    let x := δrow (idealMessage m s) d ρ u.val
    let q := idealMessage m s ∅ v u
    0 < q ∧ |log q + hostSum s (profile d z x) v| ≤ B.a := by
  let z := scalarGrid ρ (d/m) u.val
  let x := δrow (idealMessage m s) d ρ u.val
  have hd := B.positive
  have hz : 0 ≤ z := scalar_increase (by positivity) _
  have hb : 0 ≤ (Z+1)/d := div_nonneg (by linarith) hd.le
  have hc : ∀ y ∈ ordinarySet s, cumulative (idealMessage m s) ∅ y u.val ≤ (Z+1)/d := by
    intro y hy
    rw [le_div_iff₀ hd]
    have hh := (abs_le.mp (hx y hy)).2
    unfold δrow deviation at hh
    linarith
  obtain ⟨hp,he⟩ := row_remainder s hb B.sparse u hc v
  have hh : eventHazard (idealMessage m s) u.val = profile d z x := by
    funext e
    unfold eventHazard profile
    apply prod_congr rfl
    intro y _
    rw [eq_div_iff hd.ne']
    change _ = z + (d * cumulative (idealMessage m s) ∅ y u.val - z)
    ring
  rw [hh] at he
  exact ⟨hp,he.trans (B.cost v hv)⟩

theorem nonlinear {m : ℕ} [NeZero m] (u : Fin m)
    (hZ : scalarGrid ρ (d/m) u.val ≤ Z) :
    let x := δrow (idealMessage m s) d ρ u.val
    |O.mean x| ≤ 1 → (∀ v ∈ ordinarySet s, |x v| ≤ 1) →
      O.energy (discrepancy (idealMessage m s) d ρ (O.mean x) u) ≤
        (3*exp (2+B.R)*B.κ) * (O.energy x + B.ε) := by
  intro x hm hx
  let z := scalarGrid ρ (d/m) u.val
  let μ := O.mean x
  have hd := B.positive
  have hz : 0 ≤ z := scalar_increase (by positivity) _
  have hs : |1+2*ρ*z+ρ*μ| ≤ 2 := by
    have ht : ρ*(2*z+1) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) B.mix).trans B.slope
    obtain ⟨ha,hb⟩ := abs_le.mp (show |μ| ≤ 1 from hm)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg B.mix hz,
      mul_le_mul_of_nonneg_left ha B.mix,mul_le_mul_of_nonneg_left hb B.mix]
  let G := hostSum s (centeredGraph d μ x)
  let T := hostSum s (tripleEnvelope d Z μ x)
  obtain ⟨hG,hT⟩ := B.centered x hm hx
  refine (B.majorize _ G T ?_).trans ?_
  · intro v hv
    obtain ⟨hp,hlog⟩ := B.profile_error u hZ hx v hv
    exact scalar_exp_compare hp hlog (B.degree v hv z μ hz hZ hm)
      (profile_sum s v hz hZ hx hm) (hT v hv) hm hs
  · rw [mul_assoc _ B.κ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change O.energy G + O.energy T ≤ _ at hG
    linarith [B.absorb]

def toBudget {m : ℕ} [NeZero m] (mesh : d/m * exp 2 * 2 ≤ 1)
    (hZ : scalarGrid ρ (d/m) m ≤ Z)
    (small : (O.cost+1)*(B.ε * exp ((3*exp (2+B.R)*B.κ)*Z)) ≤ 1) :
    GridBudget O (idealMessage m s) d ρ where
  rateK := 3*exp (2+B.R)*B.κ
  ε := B.ε
  rate := mul_nonneg (by positivity) B.rate
  noise := B.noise
  positive := B.positive
  mix := B.mix
  mesh := mesh
  slope := (mul_le_mul_of_nonneg_left (by linarith) B.mix).trans B.slope
  small := by
    have hc : 0 ≤ O.cost + 1 := by linarith [O.cost_pos]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hZ (mul_nonneg (by positivity) B.rate)))
      B.noise) hc).trans small
  local_bound := fun u => B.nonlinear u
    ((scalar_mono (div_nonneg B.positive.le (by positivity)) u.isLt.le).trans hZ)

end HostBounds
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section

theorem bennett_of_static_host
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ)
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in Filter.atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hbad : Filter.Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅)
      Filter.atTop (nhds 0))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      4 ≤ Real.log (1+d k) ∧
      ∃ (ρ Z : ℝ) (O : Oscillation (ordinarySet t)) (B : HostBounds t O (d k) ρ Z),
        d k / M k * Real.exp 2 * 2 ≤ 1 ∧ scalarGrid ρ (d k / M k) (M k) ≤ Z ∧
        (O.cost+1)*(B.ε * Real.exp ((3*Real.exp (2+B.R)*B.κ)*Z)) ≤ 1)
    (hl : ∀ᶠ k in Filter.atTop, restricted (trackingGuard r g k)
      (badRate (gridLoss (M k) (depth k))) (cutoff r k) 0 ∅ ≤ 3/(16*d k)) :
    Bennett := by
  refine bennett_of_local_grid r p d g depth M hr hsmall hscale hsize hbad ?_ hl
  filter_upwards [hc,hsize] with k hk hm
  intro t ht
  obtain ⟨hlegal,hq,hlog,ρ,Z,O,B,hmesh,hZ,hε⟩ := hk t ht
  have hpos : 0 < Fintype.card (Residues k) := Fintype.card_pos
  have : NeZero (M k) := ⟨by
    intro he
    rw [he,Nat.cast_zero] at hm
    exact (not_lt.mpr hm) (by positivity)⟩
  exact ⟨hlegal,hq,hlog,ρ,O,⟨B.toBudget hmesh hZ hε⟩⟩

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} {A : Finset H} {p : ℝ}

def lpMean (A : Finset H) (x : H → ℝ) := (∑ v ∈ A, x v)/(A.card : ℝ)

def lpSize (A : Finset H) (p : ℝ) (x : H → ℝ) :=
  ((∑ v ∈ A, |x v|^p)/(A.card : ℝ))^p⁻¹

def lpCenter (A : Finset H) (x : H → ℝ) (v : H) := x v - lpMean A x

def lpEnergy (A : Finset H) (p : ℝ) (x : H → ℝ) :=
  |lpMean A x| + lpSize A p (lpCenter A x)

theorem lpSize_nonneg (A : Finset H) (p : ℝ) (x : H → ℝ) : 0 ≤ lpSize A p x := by
  unfold lpSize
  positivity

theorem lpSize_constant (ha : A.Nonempty) (hp : 1 ≤ p) (c : ℝ) :
    lpSize A p (fun _ => c) = |c| := by
  have h : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  unfold lpSize
  rw [sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ h.ne',rpow_rpow_inv (abs_nonneg _) (by linarith)]

theorem lpSize_add (A : Finset H) (hp : 1 ≤ p) (x y : H → ℝ) :
    lpSize A p (fun v => x v + y v) ≤ lpSize A p x + lpSize A p y := by
  unfold lpSize
  rw [div_rpow (by positivity) (by positivity),div_rpow (by positivity) (by positivity),
    div_rpow (by positivity) (by positivity),← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [one_div] using Lp_add_le A x y hp

theorem lpSize_scale (A : Finset H) (hp : 1 ≤ p) (x : H → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    lpSize A p (fun v => t*x v) = t*lpSize A p x := by
  unfold lpSize
  simp only [abs_mul,abs_of_nonneg ht,mul_rpow ht (abs_nonneg _)]
  rw [← mul_sum,mul_div_assoc,mul_rpow (by positivity) (by positivity),rpow_rpow_inv ht (by linarith)]

theorem lpSize_mono (hp : 1 ≤ p) {x y : H → ℝ} (hle : ∀ v ∈ A, |x v| ≤ |y v|) :
    lpSize A p x ≤ lpSize A p y := by
  have hp' : 0 < p := by linarith
  unfold lpSize
  apply rpow_le_rpow (by positivity) _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum (fun v hv => rpow_le_rpow (abs_nonneg _) (hle v hv) hp'.le)

theorem lpMean_le (ha : A.Nonempty) (hp : 1 ≤ p) (x : H → ℝ) :
    |lpMean A x| ≤ lpSize A p x := by
  have h : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  have hp' : 0 < p := by linarith
  unfold lpMean lpSize
  rw [abs_div,abs_of_pos h]
  apply (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) h.le).trans
  rw [← rpow_le_rpow_iff (by positivity) (by positivity) hp', rpow_inv_rpow (by positivity) hp'.ne',
    div_rpow (by positivity) h.le,div_le_iff₀ (by positivity)]
  have he := rpow_sum_le_const_mul_sum_rpow A x hp
  rw [rpow_sub h,rpow_one] at he
  exact he.trans_eq (by ring)

theorem lpEnergy_bounds (ha : A.Nonempty) (hp : 1 ≤ p) (x : H → ℝ) :
    lpSize A p x ≤ lpEnergy A p x ∧ lpEnergy A p x ≤ 3*lpSize A p x := by
  unfold lpEnergy
  have he := lpSize_add A hp (fun _ => lpMean A x) (lpCenter A x)
  rw [lpSize_constant ha hp] at he
  have hid : (fun v => lpMean A x + lpCenter A x v) = x := by
    funext v
    simp [lpCenter]
  rw [hid] at he
  have hh := lpSize_add A hp x (fun _ => -lpMean A x)
  rw [lpSize_constant ha hp,abs_neg] at hh
  change lpSize A p (lpCenter A x) ≤ _ at hh
  exact ⟨he,by linarith [lpMean_le ha hp x]⟩

theorem lpControl (ha : A.Nonempty) (hp : 1 ≤ p) (x : H → ℝ) (v : H) (hv : v ∈ A) :
    |x v| ≤ (A.card : ℝ)^p⁻¹ * lpEnergy A p x := by
  have h : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  have hp' : 0 < p := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (lpEnergy_bounds ha hp x).1 (by positivity))
  unfold lpSize
  rw [← mul_rpow h.le (by positivity),mul_div_cancel₀ _ h.ne']
  have he := rpow_le_rpow (by positivity : 0 ≤ |x v|^p)
    (single_le_sum (f := fun w => |x w|^p) (fun _ _ => by positivity) hv)
    (by positivity : 0 ≤ p⁻¹)
  rwa [rpow_rpow_inv (abs_nonneg _) hp'.ne'] at he

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} {A : Finset H} {p : ℝ}

theorem lpEnergy_shift (ha : A.Nonempty) (p : ℝ) (x : H → ℝ) (a : ℝ) :
    lpEnergy A p (fun v => x v+a) = lpEnergy A p x - |lpMean A x| + |lpMean A x + a| := by
  have h : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  have he : lpMean A (fun v => x v+a) = lpMean A x+a := by
    simp [lpMean,sum_add_distrib,add_div,h.ne']
  have hc : lpCenter A (fun v => x v+a) = lpCenter A x := by
    funext v
    simp [lpCenter,he]
  unfold lpEnergy
  rw [he,hc]
  ring

theorem lpEnergy_perturb (A : Finset H) (hp : 1 ≤ p) (x y : H → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    lpEnergy A p (fun v => x v+t*y v) ≤ lpEnergy A p x+t*lpEnergy A p y := by
  have he : lpMean A (fun v => x v+t*y v) = lpMean A x + t*lpMean A y := by
    simp [lpMean,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]
  have hc : lpCenter A (fun v => x v+t*y v) =
      fun v => lpCenter A x v + t*lpCenter A y v := by
    funext v
    unfold lpCenter
    rw [he]
    ring
  unfold lpEnergy
  rw [he,hc]
  have hh := lpSize_add A hp (lpCenter A x) (fun v => t*lpCenter A y v)
  rw [lpSize_scale A hp _ _ ht] at hh
  have hh' := abs_add_le (lpMean A x) (t*lpMean A y)
  rw [abs_mul,abs_of_nonneg ht] at hh'
  linarith

def lpOscillation (ha : A.Nonempty) (hp : 1 ≤ p) : Oscillation A where
  mean := lpMean A
  energy := lpEnergy A p
  cost := (A.card : ℝ)^p⁻¹
  cost_pos := by positivity
  zero := by
    have he : lpCenter A (fun _ => 0) = fun _ => 0 := by funext v; simp [lpCenter,lpMean]
    rw [lpEnergy,he,lpSize_constant ha hp]
    simp [lpMean]
  nonneg := fun x => (lpSize_nonneg A p x).trans (lpEnergy_bounds ha hp x).1
  mean_le := fun x => le_add_of_nonneg_right (lpSize_nonneg A p _)
  control := lpControl ha hp
  shift := lpEnergy_shift ha p
  perturb := lpEnergy_perturb A hp

theorem lpMajorize (ha : A.Nonempty) (hp : 1 ≤ p)
    (L a : ℝ) (hl : 0 ≤ L) (ha' : 0 ≤ a)
    (f g t : H → ℝ) (h : ∀ v ∈ A, |f v| ≤ L*(|g v|+t v+a)) :
    lpEnergy A p f ≤ 3*L*(lpEnergy A p g + lpEnergy A p t + a) := by
  let y := fun v => |g v|
  have h₁ := lpSize_mono (x := f) (y := fun v => L*(y v+t v+a)) hp
    (fun v hv => (h v hv).trans (le_abs_self _))
  rw [lpSize_scale A hp _ _ hl] at h₁
  have h₂ := lpSize_add A hp (fun v => y v+t v) (fun _ => a)
  rw [lpSize_constant ha hp,abs_of_nonneg ha'] at h₂
  have h₃ := lpSize_add A hp y t
  have hy : lpSize A p y = lpSize A p g := by simp [lpSize,y]
  rw [hy] at h₃
  have he : lpSize A p (fun v => y v+t v+a) ≤ lpEnergy A p g + lpEnergy A p t + a := by
    linarith [(lpEnergy_bounds ha hp g).1,(lpEnergy_bounds ha hp t).1]
  linarith [(lpEnergy_bounds ha hp f).2,mul_le_mul_of_nonneg_left he hl]

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} {A : Finset H} {p : ℝ}

theorem power_weighted (hp : 1 ≤ p) (w x : H → ℝ) (hw : ∀ v ∈ A, 0 ≤ w v)
    (hx : ∀ v ∈ A, 0 ≤ x v) (D : ℝ) (hD : ∑ v ∈ A, w v ≤ D) :
    (∑ v ∈ A, w v*x v)^p ≤ D^(p-1) * ∑ v ∈ A, w v * (x v)^p := by
  let W := ∑ v ∈ A, w v
  have hn : 0 ≤ W := sum_nonneg hw
  have hp' : 0 < p := by linarith
  have hs : 0 ≤ ∑ v ∈ A, w v*x v^p :=
    sum_nonneg (fun v hv => mul_nonneg (hw v hv) (rpow_nonneg (hx v hv) _))
  rcases hn.eq_or_lt with he | h
  · have hz := (sum_eq_zero_iff_of_nonneg hw).mp he.symm
    have hh : ∑ v ∈ A, w v*x v = 0 := sum_eq_zero (fun v hv => by rw [hz v hv,zero_mul])
    rw [hh,zero_rpow hp'.ne']
    exact mul_nonneg (rpow_nonneg (hn.trans hD) _) hs
  have hw' : ∑ v ∈ A, (w v / W) = 1 := by rw [← sum_div]; exact div_self h.ne'
  have he := rpow_arith_mean_le_arith_mean_rpow A (fun v => w v / W) x
    (fun v hv => div_nonneg (hw v hv) hn) hw' hx hp
  have hn' := sum_nonneg (s := A) (f := fun v => w v*x v) (fun v hv => mul_nonneg (hw v hv) (hx v hv))
  simp only [div_mul_eq_mul_div,← sum_div] at he
  rw [div_rpow hn' hn,div_le_iff₀ (by positivity)] at he
  refine he.trans ?_
  have hi : (∑ v ∈ A, w v*x v^p)/W*W^p = W^(p-1)*(∑ v ∈ A, w v*x v^p) := by
    rw [rpow_sub h,rpow_one];ring
  rw [hi]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow hn hD (by linarith)) hs

def applyMatrix (A : Finset H) (w : H → H → ℝ) (x : H → ℝ) (v : H) :=
  ∑ y ∈ A, w v y * |x y|

theorem lp_schur (hp : 1 ≤ p) (w : H → H → ℝ)
    (hw : ∀ v ∈ A, ∀ y ∈ A, 0 ≤ w v y)
    (hs : ∀ v ∈ A, ∀ y ∈ A, w v y = w y v)
    {D : ℝ} (hd : 0 < D) (hD : ∀ v ∈ A, ∑ y ∈ A, w v y ≤ D) (x : H → ℝ) :
    lpSize A p (applyMatrix A w x) ≤ D * lpSize A p x := by
  have hp' : 0 < p := by linarith
  have hb : (∑ v ∈ A, |applyMatrix A w x v|^p) ≤ D^p * ∑ v ∈ A, |x v|^p := by
    have he : ∀ v ∈ A, |applyMatrix A w x v|^p ≤ D^(p-1) * ∑ y ∈ A, w v y * |x y| ^ p := by
      intro v hv
      have hnn : 0 ≤ applyMatrix A w x v := sum_nonneg
        (fun y hy => mul_nonneg (hw v hv y hy) (abs_nonneg _))
      rw [abs_of_nonneg hnn]
      exact power_weighted hp (w v) (fun y => |x y|) (hw v hv) (fun _ _ => abs_nonneg _) D (hD v hv)
    refine (sum_le_sum he).trans ?_
    rw [← mul_sum,sum_comm]
    have hc : ∀ y ∈ A, (∑ v ∈ A, w v y * |x y|^p) ≤ D*|x y|^p := by
      intro y hy
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (sum_congr rfl (fun v hv => hs v hv y hy)).le.trans (hD y hy)
    refine (mul_le_mul_of_nonneg_left (sum_le_sum hc) (by positivity : 0 ≤ D^(p-1))).trans_eq ?_
    rw [← mul_sum,rpow_sub hd,rpow_one]
    field_simp
  unfold lpSize
  refine (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hb (by positivity))
    (by positivity : 0 ≤ p⁻¹)).trans_eq ?_
  rw [mul_div_assoc,mul_rpow (by positivity) (by positivity),rpow_rpow_inv hd.le hp'.ne']

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

def tripleAt (s : Finset H) (x y : H) :=
  (idealHost s ∅ x).filter (fun e => e.2.card ≠ 1 ∧ y ∈ e.2)

open scoped Classical in
def thirdLabels (s : Finset H) (x y : H) :=
  (ordinarySet s).filter (fun z => x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Triple x y z)

theorem third_comm (s : Finset H) (x y : H) : thirdLabels s x y = thirdLabels s y x := by
  classical
  ext z
  rw [thirdLabels,thirdLabels,mem_filter,mem_filter]
  simp only [Triple,add_comm x y,ne_comm (a := x) (b := y)]
  tauto

theorem triple_image {s : Finset H} {x y : H}
    (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) :
    tripleAt s x y = (thirdLabels s x y).image (fun z => (x,({y,z} : Finset H))) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp he
    obtain ⟨h1,_,_,hs,_⟩ := ideal_member s x ha
    obtain hq := (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).2.2
    rw [h1] at hq
    rcases hq with ⟨v,_,_,_,hv⟩ | ⟨v,_,z,_,hxv,hxz,hvz,ht,he⟩
    · simp [hv] at hb
    rw [he] at hc
    rcases mem_insert.mp hc with rfl | h
    · exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hs (by simp [he]),hxv,hxz,hvz,ht⟩,
        Prod.ext h1.symm he.symm⟩
    obtain rfl := mem_singleton.mp h
    have ht' : Triple x y v := by
      unfold Triple at *
      rw [add_comm y v]
      tauto
    refine mem_image.mpr ⟨v,mem_filter.mpr ⟨hs (by simp [he]),hxz,hxv,hvz.symm,ht'⟩,?_⟩
    exact Prod.ext h1.symm ((insert_comm y v ∅).trans he.symm)
  · intro he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    obtain ⟨hz',hxy,hxz,hyz,ht⟩ := mem_filter.mp hz
    obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
    obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz'
    have hc : Candidate s x {y,z} := Or.inr ⟨y,hy₁,z,hz₁,hxy,hxz,hyz,ht,rfl⟩
    refine mem_filter.mpr ⟨?_,by simp [hyz],by simp⟩
    refine mem_filter.mpr ⟨?_,(mem_filter.mp hx).2,?_,?_⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simp,hc⟩,by simp⟩
    · intro w hw
      simp at hw
      rcases hw with rfl | rfl <;> assumption
    intro w he
    have hc' := congrArg Finset.card he
    simp [hyz] at hc'

theorem triple_card {s : Finset H} {x y : H}
    (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) :
    (tripleAt s x y).card = (thirdLabels s x y).card := by
  classical
  rw [triple_image hx hy]
  apply card_image_of_injOn
  intro u hu v hv h
  have he : ({y,u} : Finset H) = {y,v} := congrArg Prod.snd h
  have hyu := (mem_filter.mp hu).2.2.2.1
  have hyv := (mem_filter.mp hv).2.2.2.1
  have hm := congrArg (fun T : Finset H => T.erase y) he
  simpa [hyu,hyv] using hm

def incidence (s : Finset H) (x y : H) : ℝ := (tripleAt s x y).card

theorem incidence_comm {s : Finset H} (x : H) (hx : x ∈ ordinarySet s)
    (y : H) (hy : y ∈ ordinarySet s) : incidence s x y = incidence s y x := by
  rw [incidence,incidence,triple_card hx hy,triple_card hy hx,third_comm]

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

def tripleDegree (s : Finset H) (v : H) : ℝ :=
  ((idealHost s ∅ v).filter (fun e => e.2.card ≠ 1)).card

def graphDegree (s : Finset H) (v : H) : ℝ :=
  ((idealHost s ∅ v).filter (fun e => e.2.card = 1)).card

theorem incidence_identity (s : Finset H) (v : H) (x : H → ℝ) :
    (∑ y ∈ ordinarySet s, incidence s v y * x y) =
      ∑ e ∈ idealHost s ∅ v, if e.2.card = 1 then 0 else ∑ y ∈ e.2, x y := by
  have he : ∀ y : H, incidence s v y * x y =
      ∑ e ∈ idealHost s ∅ v, if e.2.card ≠ 1 ∧ y ∈ e.2 then x y else 0 := by
    intro y
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  simp only [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he'
  have hs := (ideal_member s v he').2.2.2.1
  by_cases h : e.2.card = 1
  · simp [h]
  have hf : (ordinarySet s).filter (fun y => y ∈ e.2) = e.2 := by
    ext y
    exact mem_filter.trans (and_iff_right_of_imp (fun hy => hs hy))
  simp only [h,ne_eq,not_false_eq_true,true_and,ite_false,← sum_filter,hf]

theorem incidence_sum (s : Finset H) (v : H) :
    ∑ y ∈ ordinarySet s, incidence s v y = 2 * tripleDegree s v := by
  have hi := incidence_identity s v (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at hi
  rw [hi,mul_comm]
  have he : tripleDegree s v * 2 =
      ∑ e ∈ idealHost s ∅ v, if e.2.card ≠ 1 then (2 : ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [he]
  apply sum_congr rfl
  intro e he'
  rcases (ideal_member s v he').2.2.2.2 with h | h <;> simp [h]

theorem triple_identity (s : Finset H) (d Z μ : ℝ) (x : H → ℝ) :
    hostSum s (tripleEnvelope d Z μ x) = fun v =>
      ((Z+1)/d^2) * applyMatrix (ordinarySet s) (incidence s) (fun y => x y-μ) v := by
  funext v
  unfold hostSum applyMatrix
  rw [incidence_identity,mul_sum]
  apply sum_congr rfl
  intro e _
  simp [tripleEnvelope,mul_ite]

theorem triple_operator {s : Finset H} {d Z p D : ℝ} (ha : (ordinarySet s).Nonempty)
    (hp : 1 ≤ p) (hz : 0 ≤ Z) (hd : 0 < D)
    (hD : ∀ v ∈ ordinarySet s, 2*tripleDegree s v ≤ D) (x : H → ℝ) :
    lpEnergy (ordinarySet s) p (hostSum s (tripleEnvelope d Z (lpMean (ordinarySet s) x) x)) ≤
      (3*((Z+1)/d^2)*D) * lpEnergy (ordinarySet s) p x := by
  let A := ordinarySet s
  have hs := lp_schur (A := A) hp (incidence s)
    (fun _ _ _ _ => Nat.cast_nonneg _) incidence_comm hd
    (fun v hv => (incidence_sum s v).le.trans (hD v hv)) (lpCenter A x)
  apply (lpEnergy_bounds ha hp _).2.trans
  rw [triple_identity,lpSize_scale _ hp _ _ (by positivity)]
  have he : lpSize A p (lpCenter A x) ≤ lpEnergy A p x := le_add_of_nonneg_left (abs_nonneg _)
  have hh := hs.trans (mul_le_mul_of_nonneg_left he hd.le)
  rw [mul_assoc _ D,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity)) (by norm_num)

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

theorem host_count (s : Finset H) (v : H) (f : Event H → ℝ) (a b : ℝ)
    (h1 : ∀ e ∈ idealHost s ∅ v, e.2.card = 1 → f e = a)
    (h2 : ∀ e ∈ idealHost s ∅ v, e.2.card = 2 → f e = b) :
    hostSum s f v = graphDegree s v * a + tripleDegree s v * b := by
  unfold hostSum
  rw [← sum_filter_add_sum_filter_not _ (fun e => e.2.card = 1)]
  congr 1
  · rw [sum_congr rfl (g := fun _ => a)
        (fun e he => h1 e (mem_filter.mp he).1 (mem_filter.mp he).2),sum_const,nsmul_eq_mul]
    rfl
  · rw [sum_congr rfl (g := fun _ => b)
        (fun e he => h2 e (mem_filter.mp he).1
          ((ideal_member s v (mem_filter.mp he).1).2.2.2.2.resolve_left (mem_filter.mp he).2)),
      sum_const,nsmul_eq_mul]
    rfl

theorem row_cost (s : Finset H) (v : H) (b : ℝ) :
    hostSum s (gateCost b) v = graphDegree s v * (12*b^2) + tripleDegree s v * (20*b^3) := by
  apply host_count <;> intro e _ he <;> simp [gateCost,he]

theorem row_constant (s : Finset H) (v : H) (d z μ : ℝ) :
    hostSum s (constantProfile d z μ) v =
      graphDegree s v/d * (z+μ) + tripleDegree s v/d^2 * (z+μ)^2 := by
  rw [host_count s v _ ((z+μ)/d) (((z+μ)/d)^2)]
  · ring
  · intro e _ he; simp [constantProfile,he]
  · intro e _ he; simp [constantProfile,he]

theorem triple_pointwise {s : Finset H} {x : H → ℝ} {μ Z d : ℝ} (hz : 0 ≤ Z)
    (hx : ∀ y ∈ ordinarySet s, |x y| ≤ 1) (hm : |μ| ≤ 1) (v : H) :
    hostSum s (tripleEnvelope d Z μ x) v ≤ 4*((Z+1)/d^2)*tripleDegree s v := by
  rw [triple_identity]
  have h : applyMatrix (ordinarySet s) (incidence s) (fun y => x y-μ) v ≤ 4*tripleDegree s v := by
    unfold applyMatrix
    have he : ∀ y ∈ ordinarySet s, incidence s v y * |x y-μ| ≤ incidence s v y*2 :=
      fun y hy => mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (by linarith [hx y hy])) (Nat.cast_nonneg _)
    apply (sum_le_sum he).trans_eq
    rw [← sum_mul,incidence_sum]
    ring
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Z+1)/d^2)).trans_eq (by ring)

theorem graph_pointwise {s : Finset H} {x : H → ℝ} {μ d : ℝ} (hd : 0 < d)
    (hx : ∀ y ∈ ordinarySet s, |x y| ≤ 1) (hm : |μ| ≤ 1) (v : H) :
    |hostSum s (centeredGraph d μ x) v| ≤ graphDegree s v * (2/d) := by
  let f := fun e : Event H => if e.2.card = 1 then 2/d else 0
  have he : hostSum s f v = graphDegree s v * (2/d) := by
    rw [host_count s v f (2/d) 0]
    · ring
    · intro e _ he; simp [f,he]
    · intro e _ he; simp [f,he]
  rw [← he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e he'
  by_cases h : e.2.card = 1
  · simp [centeredGraph,f,h,abs_div,abs_of_pos hd]
    apply div_le_div_of_nonneg_right _ hd.le
    rw [show (∑ y ∈ e.2, x y) - μ = ∑ y ∈ e.2, (x y-μ) by simp [sum_sub_distrib,h]]
    refine (abs_sum_le_sum_abs (fun y => x y-μ) e.2).trans ?_
    have ht : ∀ y ∈ e.2, |x y-μ| ≤ 2 := fun y hy =>
      (abs_sub _ _).trans (by linarith [hx y ((ideal_member s v he').2.2.2.1 hy)])
    simpa [h] using sum_le_sum ht
  · simp [h,f,centeredGraph]

theorem degree_error {s : Finset H} {d Z η ρ z μ : ℝ} {v : H}
    (hg : |graphDegree s v/d - 1| ≤ η) (ht : |tripleDegree s v/d^2 - ρ| ≤ η)
    (hz : 0 ≤ z) (hZ : z ≤ Z) (hm : |μ| ≤ 1) :
    |hostSum s (constantProfile d z μ) v - ((z+μ)+ρ*(z+μ)^2)| ≤
      η*(Z+1) + η*(Z+1)^2 := by
  have hu := (abs_add_le z μ).trans (add_le_add (by rwa [abs_of_nonneg hz] : |z| ≤ Z) hm)
  have he := (abs_nonneg _).trans hg
  rw [row_constant]
  have hh : graphDegree s v / d * (z+μ) + tripleDegree s v / d^2 * (z+μ)^2 -
      ((z+μ)+ρ*(z+μ)^2) = (graphDegree s v/d-1)*(z+μ)+(tripleDegree s v/d^2-ρ)*(z+μ)^2 := by ring
  rw [hh]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_pow]
  exact add_le_add (mul_le_mul hg hu (abs_nonneg _) he)
    (mul_le_mul ht (pow_le_pow_left₀ (abs_nonneg _) hu 2) (sq_nonneg _) he)

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

structure SpectralHost (s : Finset H) (d ρ Z : ℝ) where
  nonempty : (ordinarySet s).Nonempty
  p : ℝ
  power : 1 ≤ p
  η : ℝ
  E : ℝ
  D : ℝ
  γ : ℝ
  a : ℝ
  ε : ℝ
  rate : 0 ≤ γ
  noise : 0 ≤ ε
  positive : 0 < d
  mix : 0 ≤ ρ
  horizon : 0 ≤ Z
  slope : ρ*(2*Z+1) ≤ 1
  sparse : (Z+1)/d ≤ 1/4
  cap : 0 < D
  error : 0 ≤ a
  absorb : 2*a ≤ (3*γ+3*((Z+1)/d^2)*D)*ε
  taylor : E*(12*((Z+1)/d)^2)+(D/2)*(20*((Z+1)/d)^3) ≤ a
  bias : η*(Z+1) + η*(Z+1)^2 ≤ a
  degrees : ∀ v ∈ ordinarySet s, graphDegree s v ≤ E ∧ 2*tripleDegree s v ≤ D ∧
    |graphDegree s v/d - 1| ≤ η ∧ |tripleDegree s v/d^2 - ρ| ≤ η
  graph : ∀ x : H → ℝ, let A := ordinarySet s
    lpSize A p (hostSum s (centeredGraph d (lpMean A x) x)) ≤ γ * lpSize A p (lpCenter A x)

namespace SpectralHost
variable {s : Finset H} {d ρ Z : ℝ} (B : SpectralHost s d ρ Z)

def κ := 3*B.γ+3*((Z+1)/d^2)*B.D
def radius := B.E*(2/d) + 4*((Z+1)/d^2)*(B.D/2) + 2*B.a

def bounds : HostBounds s (lpOscillation B.nonempty B.power) d ρ Z where
  κ := B.κ
  a := B.a
  R := B.radius
  ε := B.ε
  rate := by
    have := B.horizon
    have := B.rate
    have := B.cap
    unfold κ
    positivity
  noise := B.noise
  positive := B.positive
  mix := B.mix
  slope := B.slope
  sparse := B.sparse
  absorb := B.absorb
  cost := by
    intro v hv
    obtain ⟨hg,ht,_⟩ := B.degrees v hv
    have := B.horizon
    have := B.positive
    rw [row_cost]
    exact (add_le_add (mul_le_mul_of_nonneg_right hg (by positivity))
      (mul_le_mul_of_nonneg_right (by linarith : tripleDegree s v ≤ B.D/2)
        (by positivity))).trans B.taylor
  degree := by
    intro v hv z μ hz hZ hμ
    obtain ⟨_,_,hg,ht⟩ := B.degrees v hv
    exact (degree_error hg ht hz hZ hμ).trans B.bias
  majorize := lpMajorize B.nonempty B.power _ _ (exp_pos _).le (by linarith [B.error])
  centered := by
    intro x hm hx G T
    let A := ordinarySet s
    have hD : ∀ v ∈ A, 2*tripleDegree s v ≤ B.D := fun v hv => (B.degrees v hv).2.1
    have hg : lpEnergy A B.p G ≤ 3*B.γ * lpEnergy A B.p x := by
      apply (lpEnergy_bounds B.nonempty B.power G).2.trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (B.graph x).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (abs_nonneg _)) B.rate)
    constructor
    · unfold κ
      rw [add_mul]
      exact add_le_add hg (triple_operator B.nonempty B.power B.horizon B.cap hD x)
    intro v hv
    have hd := B.positive
    have hz := B.horizon
    have hV : tripleDegree s v ≤ B.D/2 := by linarith [hD v hv]
    exact add_le_add_left (add_le_add
      ((graph_pointwise hd hx hm v).trans (mul_le_mul_of_nonneg_right
        (B.degrees v hv).1 (by positivity)))
      ((triple_pointwise hz hx hm v).trans (mul_le_mul_of_nonneg_left hV (by positivity)))) _

end SpectralHost
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section

theorem bennett_of_spectral_host
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ)
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in Filter.atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hbad : Filter.Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅)
      Filter.atTop (nhds 0))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      4 ≤ Real.log (1+d k) ∧
      ∃ (ρ Z : ℝ) (B : SpectralHost t (d k) ρ Z),
        d k / M k * Real.exp 2 * 2 ≤ 1 ∧ scalarGrid ρ (d k / M k) (M k) ≤ Z ∧
        (((ordinarySet t).card : ℝ)^B.p⁻¹+1) *
          (B.ε * Real.exp ((3*Real.exp (2+B.radius)*B.κ)*Z)) ≤ 1)
    (hl : ∀ᶠ k in Filter.atTop, restricted (trackingGuard r g k)
      (badRate (gridLoss (M k) (depth k))) (cutoff r k) 0 ∅ ≤ 3/(16*d k)) :
    Bennett := by
  refine bennett_of_static_host r p d g depth M hr hsmall hscale hsize hbad ?_ hl
  filter_upwards [hc] with k hk
  intro t ht
  obtain ⟨hlegal,hq,hlog,ρ,Z,B,hmesh,hZ,hε⟩ := hk t ht
  exact ⟨hlegal,hq,hlog,ρ,Z,_,B.bounds,hmesh,hZ,hε⟩

end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace ClockRead

variable {L V : Type} [Fintype V] [Nonempty V] [DecidableEq L]

def visits (y : L) : ClockRead L V (Option Bool) → ℝ
  | .done _ => 0
  | .ask x next => (if x = y then 1 else 0) +
      (∑ v, (next v).visits y) / Fintype.card V

def pairs : ClockRead L V (Option Bool) → ℝ
  | .done _ => 0
  | .ask x next => (∑ v, ((next v).pairs + (next v).visits x)) / Fintype.card V

def charge (p : ClockRead L V (Option Bool)) := p.draw aborted + p.pairs

theorem visits_nonneg (p : ClockRead L V (Option Bool)) (y : L) : 0 ≤ p.visits y := by
  induction p with
  | done a => exact le_rfl
  | ask x next ih =>
    rw [visits]
    exact add_nonneg (by split <;> norm_num)
      (div_nonneg (sum_nonneg (fun v _ => ih v)) (by positivity))

theorem pairs_nonneg (p : ClockRead L V (Option Bool)) : 0 ≤ p.pairs := by
  induction p with
  | done a => exact le_rfl
  | ask x next ih =>
    rw [pairs]
    exact div_nonneg (sum_nonneg (fun v _ => add_nonneg (ih v)
      ((next v).visits_nonneg x))) (by positivity)

theorem charge_nonneg (p : ClockRead L V (Option Bool)) : 0 ≤ p.charge :=
  add_nonneg (p.draw_nonneg _ (fun a => by cases a <;> norm_num [aborted])) p.pairs_nonneg

omit [Nonempty V] in
theorem charge_ask (x : L) (next : V → ClockRead L V (Option Bool)) :
    (ask x next).charge = (∑ v, ((next v).charge + (next v).visits x)) / Fintype.card V := by
  simp only [charge,draw,pairs,sum_add_distrib,add_div,add_assoc]

omit [Nonempty V] in
theorem visit_advance (x : L) (next : V → ClockRead L V (Option Bool))
    (used : Finset L) :
    ∑ y ∈ used, (ask x next).visits y =
      (if x ∈ used then 1 else 0) + (∑ v, ∑ y ∈ used, (next v).visits y) / Fintype.card V := by
  simp only [visits,sum_add_distrib,← sum_div]
  rw [sum_comm]
  simp

theorem prune_charge (p : ClockRead L V (Option Bool)) (used : Finset L) :
    (p.prune used).draw aborted ≤ p.charge + ∑ y ∈ used, p.visits y := by
  induction p generalizing used with
  | done a => simp [prune,draw,charge,pairs,visits]
  | ask x next ih =>
    rw [prune,visit_advance]
    split
    next hx =>
      have h : 0 ≤ (∑ v, ∑ y ∈ used, (next v).visits y) / (Fintype.card V : ℝ) :=
        div_nonneg (sum_nonneg (fun v _ => sum_nonneg
          (fun y _ => visits_nonneg _ y))) (by positivity)
      rw [draw,aborted]
      linarith [(ask x next).charge_nonneg]
    next hx =>
      rw [draw,charge_ask,zero_add,← add_div,← sum_add_distrib]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro v _
      simpa [sum_insert hx,add_assoc] using ih v (insert x used)

def proceed (q : ClockRead L V (Option Bool)) (b : Bool) : ClockRead L V (Option Bool) :=
  if b then .done (some false) else q

omit [Nonempty V] in
theorem visits_continue (p q : ClockRead L V (Option Bool)) (y : L) :
    (p.continueWith (proceed q)).visits y = p.visits y + p.draw failed * q.visits y := by
  induction p with
  | done a =>
    rcases a with _|(_|_) <;> simp [continueWith,proceed,visits,draw,failed]
  | ask x next ih =>
    simp only [continueWith,visits,ih,draw,sum_add_distrib,← sum_mul]
    ring

variable [Fintype L]

theorem charge_continue (p q : ClockRead L V (Option Bool)) :
    (p.continueWith (proceed q)).charge ≤ p.charge + p.draw failed * q.charge +
      ∑ y, p.visits y * q.visits y := by
  induction p with
  | done a =>
    rcases a with _|(_|_) <;> simp [continueWith,proceed,visits,draw,failed,charge,pairs,aborted]
  | ask x next ih =>
    have hc : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have he : (∑ y, (ask x next).visits y * q.visits y) =
        q.visits x + (∑ v, ∑ y, (next v).visits y*q.visits y) / Fintype.card V := by
      simp only [visits,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,div_mul_eq_mul_div,
        ← sum_div]
      rw [sum_comm]
      simp [sum_mul]
    have hh : (ask x next).draw failed ≤ 1 := by
      have ha : ∀ p : ClockRead L V (Option Bool), p.draw failed ≤ 1 := by
        intro p
        induction p with
        | done a => rcases a with _|(_|_) <;> norm_num [draw,failed]
        | ask z n hi =>
          rw [draw,div_le_iff₀ hc]
          simpa using sum_le_sum (s := univ) (g := fun _ => (1 : ℝ)) (fun v _ => hi v)
      exact ha _
    have hq := mul_le_of_le_one_left (q.visits_nonneg x) hh
    rw [draw] at hq
    rw [continueWith,charge_ask,he,charge_ask,draw]
    refine (div_le_div_of_nonneg_right (sum_le_sum
      (fun v _ => add_le_add (ih v) (visits_continue (next v) q x).le)) hc.le).trans ?_
    simp only [sum_add_distrib,← sum_mul,add_div,div_mul_eq_mul_div] at hq ⊢
    linarith

end ClockRead
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
structure ReadBill (L : Type) where
  visits : L → ℝ
  mask : ℝ
  depth : ℝ
  collision : ℝ

namespace ReadBill
variable {L V : Type} [DecidableEq L] [Fintype V] [Nonempty V]

def total (a : ReadBill L) := a.mask+a.depth+a.collision

structure Covers (a : ReadBill L) (p : ClockRead L V (Option Bool)) : Prop where
  visit : ∀ y, p.visits y ≤ a.visits y
  loss : p.charge ≤ a.total

def stop (mask depth : ℝ) : ReadBill L := ⟨fun _ => 0,mask,depth,0⟩

def average (f : V → ReadBill L) : ReadBill L :=
  ⟨fun y => (∑ v, (f v).visits y) / Fintype.card V,
    (∑ v, (f v).mask) / Fintype.card V,
    (∑ v, (f v).depth) / Fintype.card V,
    (∑ v, (f v).collision) / Fintype.card V⟩

def record (x : L) (b : ReadBill L) : ReadBill L :=
  ⟨fun y => (if x = y then 1 else 0) + b.visits y,b.mask,b.depth,b.collision+b.visits x⟩

theorem record_covers (x : L) (p : V → ClockRead L V (Option Bool))
    (b : V → ReadBill L) (h : ∀ v, (b v).Covers (p v)) :
    (record x (average b)).Covers (.ask x p) := by
  constructor
  · intro y
    rw [ClockRead.visits]
    exact add_le_add_right (div_le_div_of_nonneg_right
      (sum_le_sum (fun v _ => (h v).visit y)) (by positivity : 0 ≤ (Fintype.card V : ℝ))) _
  · rw [ClockRead.charge_ask]
    refine (div_le_div_of_nonneg_right (sum_le_sum
      (fun v _ => add_le_add (h v).loss ((h v).visit x))) (by positivity : 0 ≤ (Fintype.card V : ℝ))).trans_eq ?_
    simp [total,record,average,sum_add_distrib,add_div,add_assoc]

def loadBill (k : (L → V) → ReadBill L) : List L → (L → V) → ReadBill L
  | [], env => k env
  | x :: xs, env => record x (average (fun v => loadBill k xs (Function.update env x v)))

theorem load_covers (p : (L → V) → ClockRead L V (Option Bool))
    (b : (L → V) → ReadBill L) (xs : List L) (env : L → V)
    (h : ∀ r, (b r).Covers (p r)) :
    (loadBill b xs env).Covers (ClockRead.load p xs env) := by
  induction xs generalizing env with
  | nil => exact h _
  | cons x xs ih =>
    rw [loadBill,ClockRead.load]
    exact record_covers x _ _ (fun _ => ih _)

variable [Fintype L]

def sequence (a b : ReadBill L) (t : ℝ) : ReadBill L :=
  ⟨fun y => a.visits y+t*b.visits y,a.mask+t*b.mask,a.depth+t*b.depth,
    a.collision+t*b.collision+∑ y, a.visits y*b.visits y⟩

theorem sequence_covers (a b : ReadBill L) (p q : ClockRead L V (Option Bool))
    (ha : a.Covers p) (hb : b.Covers q) (t : ℝ) (ht : p.draw failed ≤ t) :
    (sequence a b t).Covers (p.continueWith (ClockRead.proceed q)) := by
  have hn := (p.draw_nonneg failed failure_nonneg).trans ht
  constructor
  · intro y
    rw [ClockRead.visits_continue]
    exact add_le_add (ha.visit y) (mul_le_mul ht (hb.visit y) (q.visits_nonneg y) hn)
  · have he : ∀ y : L, p.visits y * q.visits y ≤ a.visits y * b.visits y :=
      fun y => mul_le_mul (ha.visit y) (hb.visit y) (q.visits_nonneg y)
        ((p.visits_nonneg y).trans (ha.visit y))
    refine (p.charge_continue q).trans ?_
    refine (add_le_add (add_le_add ha.loss (mul_le_mul ht hb.loss q.charge_nonneg hn))
      (sum_le_sum (fun y _ => he y))).trans_eq ?_
    unfold total sequence
    dsimp
    ring

end ReadBill
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace ReadBill
variable {H : Type} [Fintype H] [DecidableEq H] {m : ℕ} [NeZero m]

def agendaBill (b : Event H → ReadBill H) (q : Event H → ℝ) : List (Event H) → ReadBill H
  | [] => stop 0 0
  | e :: es => sequence (b e) (agendaBill b q es) (1-q e)

theorem agenda_covers (child : Event H → ClockRead H (Fin m) (Option Bool))
    (b : Event H → ReadBill H) (q : Event H → ℝ) (es : List (Event H))
    (h : ∀ e ∈ es, (b e).Covers (child e) ∧ Bracket (child e) (q e)) :
    (agendaBill b q es).Covers (runAgenda child es) := by
  induction es with
  | nil =>
    constructor <;> simp [agendaBill,runAgenda,total,stop,ClockRead.visits,
      ClockRead.charge,ClockRead.pairs,ClockRead.draw,aborted]
  | cons e es ih =>
    obtain ⟨ha,hh⟩ := h e (by simp)
    rw [agendaBill,runAgenda]
    exact sequence_covers _ _ _ _ ha (ih (fun a ha => h a (by simp [ha]))) _ hh.reject

variable [AddCommGroup H]

def tests (s : Finset H) :
    ℕ → Finset H → Finset H → (H → Fin m) → ReadBill H
  | 0, _, _, _ => stop 0 1
  | k+1, T, P, env =>
    if safeMask s T P then
      loadBill (fun r => agendaBill
        (fun e => tests s k e.2 (insert e.1 e.2) r)
        (childMass (idealMessage m s) r) (agenda s r T)) (slots s T P) env
    else stop 1 0

theorem tests_covers (s T P : Finset H) (env : H → Fin m) (k : ℕ) :
    (tests s k T P env).Covers (adaptive s (safeMask s) k T P env) := by
  induction k generalizing T P env with
  | zero =>
    constructor <;> simp [tests,adaptive,total,stop,ClockRead.visits,ClockRead.charge,
      ClockRead.pairs,ClockRead.draw,aborted]
  | succ k ih =>
    rw [tests,adaptive]
    split
    case isFalse =>
      constructor <;> simp [total,stop,ClockRead.visits,ClockRead.charge,
        ClockRead.pairs,ClockRead.draw,aborted]
    apply load_covers
    intro r
    apply agenda_covers
    intro e he
    have ha := ((mem_agenda _ _ _ _).mp he).2
    exact ⟨ih _ _ _,adaptive_bracket s _ _ r _ (tree_valid s _ (ideal_rows s))
      (.inr fun y hy => ⟨e.1,mem_insert_self _ _,ha y hy⟩) k⟩

def root (m k : ℕ) (s : Finset H) (x : H) :=
  record x (average (fun u : Fin m => tests s k {x} ∅ (fun _ => u)))

theorem grid_bound (k : ℕ) (s : Finset H) (x : H) :
    gridLoss m k s x ≤ (root m k s x).total := by
  unfold gridLoss gridPay gridTree
  refine (ClockRead.prune_charge _ ∅).trans ?_
  rw [sum_empty,add_zero]
  exact (record_covers x _ _ (fun v => tests_covers s {x} ∅ (fun _ => v) k)).loss

end ReadBill
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

def readRate (m depth : ℕ) (guard : ℕ → Finset H → Prop) (j : ℕ) (f : ReadBill H → ℝ) :=
  restricted guard (badRate (fun s x => f (ReadBill.root m depth s x))) j 0 ∅

theorem readRate_add (m depth : ℕ) (guard : ℕ → Finset H → Prop) (j : ℕ)
    (f g : ReadBill H → ℝ) :
    readRate m depth guard j (fun b => f b+g b) =
      readRate m depth guard j f + readRate m depth guard j g := by
  let a := badRate (fun s x => f (ReadBill.root m depth s x))
  let b := badRate (fun s x => g (ReadBill.root m depth s x))
  have he : badRate (fun s x => f (ReadBill.root m depth s x)+g (ReadBill.root m depth s x)) =
      fun s => a s+1*b s := by
    funext s
    simp [a,b,badRate,sum_add_distrib,add_div]
  unfold readRate
  rw [he,restricted_linear,one_mul]

theorem rate_of_read_counts {m : ℕ} [NeZero m] (depth : ℕ)
    (guard : ℕ → Finset H → Prop) (j : ℕ) :
    restricted guard (badRate (gridLoss m depth)) j 0 ∅ ≤
      readRate m depth guard j ReadBill.mask + readRate m depth guard j ReadBill.depth +
        readRate m depth guard j ReadBill.collision := by
  rw [← readRate_add,← readRate_add]
  apply restricted_mono
  intro t
  exact div_le_div_of_nonneg_right (sum_le_sum
    (fun x _ => ReadBill.grid_bound depth t x)) (by positivity)

theorem bennett_of_read_counts
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ)
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in Filter.atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hbad : Filter.Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅)
      Filter.atTop (nhds 0))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      4 ≤ Real.log (1+d k) ∧
      ∃ (ρ Z : ℝ) (B : SpectralHost t (d k) ρ Z),
        d k / M k * Real.exp 2 * 2 ≤ 1 ∧ scalarGrid ρ (d k / M k) (M k) ≤ Z ∧
        (((ordinarySet t).card : ℝ)^B.p⁻¹+1) *
          (B.ε * Real.exp ((3*Real.exp (2+B.radius)*B.κ)*Z)) ≤ 1)
    (hl : ∀ᶠ k in Filter.atTop,
      let r₀ := readRate (M k) (depth k) (trackingGuard r g k) (cutoff r k)
      r₀ ReadBill.mask ≤ 1/(16*d k) ∧ r₀ ReadBill.depth ≤ 1/(16*d k) ∧
        r₀ ReadBill.collision ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_spectral_host r p d g depth M hr hsmall hscale hsize hbad hc ?_
  filter_upwards [hl,hsize] with k hk hm
  have hpos : 0 < Fintype.card (Residues k) := Fintype.card_pos
  have : NeZero (M k) := ⟨by
    intro he
    rw [he,Nat.cast_zero] at hm
    exact (not_lt.mpr hm) (by positivity)⟩
  refine (rate_of_read_counts (depth k) _ _).trans ?_
  obtain ⟨h₁,h₂,h₃⟩ := hk
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  ring

end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
variable {H : Type} [DecidableEq H] {m : ℕ}

def cascade (q f : Event H → ℝ) : List (Event H) → ℝ
  | [] => 0
  | e :: es => f e + (1-q e)*cascade q f es

def earlierProduct (r : H → Fin m) (q : Event H → ℝ)
    (S : Finset (Event H)) (e : Event H) :=
  ∏ a ∈ S, if activation r a < activation r e then 1-q a else 1

theorem cascade_bound (r : H → Fin m) (q f : Event H → ℝ) (es : List (Event H))
    (hq : ∀ e ∈ es, 0 ≤ q e ∧ q e ≤ 1) (hf : ∀ e ∈ es, 0 ≤ f e)
    (hn : es.Nodup) (ho : es.Pairwise (fun a b => activation r a ≤ activation r b)) :
    cascade q f es ≤ ∑ e ∈ es.toFinset, earlierProduct r q es.toFinset e * f e := by
  induction es with
  | nil => simp [cascade]
  | cons e es ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hord,ho⟩ := List.pairwise_cons.mp ho
    obtain ⟨ha,hb⟩ := hq e (by simp)
    have hh := ih (fun a h => hq a (by simp [h])) (fun a h => hf a (by simp [h])) hn ho
    have he : e ∉ es.toFinset := by simpa using hne
    have ht : earlierProduct r q (insert e es.toFinset) e = 1 := by
      apply prod_eq_one
      intro a h
      split
      · rename_i hlt
        exfalso
        rcases mem_insert.mp h with rfl | h
        · exact lt_irrefl _ hlt
        exact not_lt.mpr (hord _ (List.mem_toFinset.mp h)) hlt
      · rfl
    rw [cascade,List.toFinset_cons,sum_insert he,ht,one_mul]
    apply add_le_add_right
    apply (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hb)).trans
    rw [mul_sum]
    apply sum_le_sum
    intro a h
    have hp : 0 ≤ earlierProduct r q es.toFinset a := by
      apply prod_nonneg
      intro b h'
      split
      · exact sub_nonneg.mpr (hq b (List.mem_cons_of_mem _ (List.mem_toFinset.mp h'))).2
      · norm_num
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hf a (List.mem_cons_of_mem _ (List.mem_toFinset.mp h)))
    unfold earlierProduct
    rw [prod_insert he]
    apply mul_le_mul_of_nonneg_right _ hp
    split
    · exact le_rfl
    exact sub_le_self _ ha

namespace ReadBill
variable [Fintype H]

omit [DecidableEq H] in
theorem agenda_mask (b : Event H → ReadBill H) (q : Event H → ℝ) (es : List (Event H)) :
    (agendaBill b q es).mask = cascade q (fun e => (b e).mask) es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [agendaBill,sequence,cascade,ih]

omit [DecidableEq H] in
theorem agenda_depth (b : Event H → ReadBill H) (q : Event H → ℝ) (es : List (Event H)) :
    (agendaBill b q es).depth = cascade q (fun e => (b e).depth) es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [agendaBill,sequence,cascade,ih]

omit [DecidableEq H] in
theorem agenda_visits (b : Event H → ReadBill H) (q : Event H → ℝ) (es : List (Event H)) (y : H) :
    (agendaBill b q es).visits y = cascade q (fun e => (b e).visits y) es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [agendaBill,sequence,cascade,ih]

end ReadBill

variable [Fintype H] [AddCommGroup H]

theorem active_rows (s T P : Finset H) (r : H → Fin m) (h : Ready T P r) :
    (agenda s r T).toFinset = (rows s T P).filter (fun e => ∀ y ∈ e.2, r y < r e.1) := by
  classical
  ext e
  rw [List.mem_toFinset,mem_agenda,mem_filter,rows,mem_filter,possibilities,mem_filter]
  constructor
  · rintro ⟨⟨hx,hc⟩,hlt⟩
    refine ⟨⟨⟨mem_univ _,hx,hc⟩,?_⟩,hlt⟩
    intro eq
    rcases h with rfl | h
    · exact (insert_ne_empty _ _) eq
    obtain ⟨y,hy,hl⟩ := h _ hx
    rw [← eq] at hy
    rcases mem_insert.mp hy with e'|hy
    · exact lt_irrefl _ (by rwa [e'] at hl)
    · exact (not_lt.mpr hl.le) (hlt _ hy)
  exact fun h' => ⟨h'.1.1.2,h'.2⟩

theorem agenda_nodup (s T : Finset H) (r : H → Fin m) : (agenda s r T).Nodup := by
  classical
  unfold agenda
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_toList _)

end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
variable {H : Type} [DecidableEq H] [AddCommGroup H] [Fintype H] {m : ℕ}

def clampRank (r : H → Fin m) (t : ℕ) (x : H) : Fin m :=
  ⟨min t (r x).val,(min_le_right _ _).trans_lt (r x).isLt⟩

theorem earlier_factor (s T P : Finset H) (r env : H → Fin m) (M : Message H m)
    (h : Ready T P r) (he : ∀ x ∈ T, r x = env x) (e : Event H) :
    earlierProduct r (childMass M r) (agenda s r T).toFinset e =
      ∏ a ∈ rows s T P, rawGate M (clampRank env (activation r e) a.1) a r := by
  classical
  rw [earlierProduct,active_rows s T P r h,prod_filter]
  apply prod_congr rfl
  intro a ha
  obtain ⟨hx,hc⟩ := (mem_filter.mp (mem_filter.mp ha).1).2
  have hi : (∀ y ∈ a.2, r y < clampRank env (activation r e) a.1) ↔
      activation r a < activation r e ∧ ∀ y ∈ a.2, r y < r a.1 := by
    have hl : activation r a < activation r e ↔ ∀ y ∈ a.2, (r y).val < activation r e := by
      constructor
      · intro h y hy
        exact lt_of_le_of_lt (Finset.le_sup (f := fun y => (r y).val) hy) h
      intro h
      obtain ⟨y,hy,heq⟩ := exists_mem_eq_sup a.2 hc.nonempty (fun y => (r y).val)
      exact heq.trans_lt (h y hy)
    rw [he a.1 hx,hl]
    simp only [Fin.lt_def,clampRank,lt_min_iff,forall_and]
  unfold rawGate
  by_cases hm : ∀ y ∈ a.2, r y < clampRank env (activation r e) a.1
  · obtain ⟨h₁,h₂⟩ := hi.mp hm
    rw [prod_ite_of_true hm]
    simp only [h₁,ite_true,childMass]
    split
    · rfl
    · contradiction
  have hh := mt hi.mpr hm
  push Not at hm
  obtain ⟨y,hy,hl⟩ := hm
  rw [prod_eq_zero hy (by simp [not_lt.mpr hl]),sub_zero]
  split
  next h => simp [show ¬ activation r a < activation r e from fun h' => hh ⟨h',h⟩]
  rfl

theorem local_average (s T P : Finset H) (env : H → Fin m)
    (F : Event H → (H → Fin m) → ℝ) (hd : (slots s T P).Nodup)
    (h : ∀ e ∈ rows s T P, ∀ t u, (∀ y ∈ e.2, t y = u y) → F e t = F e u) :
    batch (fun r => ∏ e ∈ rows s T P, F e r) (slots s T P) env =
      ∏ e ∈ rows s T P, batch (F e) e.2.toList env := by
  let E := (rows s T P).toList
  have he : ∀ e ∈ E, ∀ t u, (∀ y ∈ e.2.toList, t y = u y) → F e t = F e u := by
    intro e hm t u hu
    exact h _ (mem_toList.mp hm) t u (fun y hy => hu _ (mem_toList.mpr hy))
  have h' := batch_product E (fun e => e.2.toList) F
    (fun e => batch (F e) e.2.toList env) he
    (fun e hm r => batch_fresh _ _ _ _ (he e hm)) hd env
  simpa [E,slots,rows] using h'

variable [NeZero m]

theorem batch_marked (s T P : Finset H) (env time : H → Fin m) (M : Message H m)
    (e : Event H) (he : e ∈ rows s T P) (hd : (slots s T P).Nodup)
    (f : (H → Fin m) → ℝ) (hf : ∀ t u, (∀ y ∈ e.2, t y = u y) → f t = f u) :
    batch (fun r => f r * ∏ a ∈ (rows s T P).erase e, rawGate M (time a.1) a r)
      (slots s T P) env =
      batch f e.2.toList env * ∏ a ∈ (rows s T P).erase e, gate M (time a.1) a := by
  let F := fun a : Event H => if a = e then f else rawGate M (time a.1) a
  have hh : ∀ a ∈ rows s T P, ∀ t u, (∀ y ∈ a.2, t y = u y) → F a t = F a u := by
    intro a _ t u h
    by_cases ha : a = e
    · subst a
      simpa [F] using hf t u h
    simp [F,ha,rawGate]
    apply prod_congr rfl
    intro y hy
    rw [h y hy]
  have hi : ∀ r, (∏ a ∈ rows s T P, F a r) =
      f r * ∏ a ∈ (rows s T P).erase e, rawGate M (time a.1) a r := by
    intro r
    rw [← mul_prod_erase _ _ he]
    simp only [F,ite_true]
    congr 1
    apply prod_congr rfl
    intro a ha
    simp [(mem_erase.mp ha).1]
  have hc := local_average s T P env F hd hh
  simp only [hi] at hc
  rw [hc,← mul_prod_erase _ _ he]
  congr 1
  · simp [F]
  apply prod_congr rfl
  intro a ha
  simp [F,(mem_erase.mp ha).1]
  unfold rawGate gate
  rw [batch_complement]
  congr 1
  exact batch_singletons a.2 (fun y v => if v < time a.1 then M (insert a.1 a.2) y v else 0) env

end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section

theorem batch_sum {L V A : Type} [DecidableEq L] [Fintype V] (S : Finset A)
    (F : A → (L → V) → ℝ) (xs : List L) (env : L → V) :
    batch (fun r => ∑ a ∈ S, F a r) xs env = ∑ a ∈ S, batch (F a) xs env := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih =>
    simp only [batch,ih,← sum_div]
    rw [sum_comm]

variable {H : Type} [DecidableEq H] [AddCommGroup H] [Fintype H] {m : ℕ} [NeZero m]

def markedValue (env : H → Fin m) (f : Event H → (H → Fin m) → ℝ)
    (e : Event H) (t : ℕ) (r : H → Fin m) :=
  if activation r e = t ∧ t < (env e.1).val then f e r else 0

def markedTerm (s T P : Finset H) (env : H → Fin m) (M : Message H m)
    (f : Event H → (H → Fin m) → ℝ) (e : Event H) (t : ℕ) (r : H → Fin m) :=
  markedValue env f e t r * ∏ a ∈ (rows s T P).erase e, rawGate M (clampRank env t a.1) a r

omit [NeZero m] [AddCommGroup H] [Fintype H] [DecidableEq H] in
theorem marked_local (env : H → Fin m) (f : Event H → (H → Fin m) → ℝ)
    (e : Event H) (t : ℕ)
    (hf : ∀ a b, (∀ y ∈ e.2, a y = b y) → f e a = f e b)
    (a b : H → Fin m) (h : ∀ y ∈ e.2, a y = b y) :
    markedValue env f e t a = markedValue env f e t b := by
  have he : activation a e = activation b e := by
    apply Finset.sup_congr rfl
    intro y hy
    rw [h y hy]
  simp [markedValue,he,hf a b h]

omit [NeZero m] in
theorem marked_row (s T P : Finset H) (env r : H → Fin m) (M : Message H m)
    (f : Event H → (H → Fin m) → ℝ) (e : Event H) (he : e ∈ rows s T P)
    (h : Ready T P r) (hr : ∀ x ∈ T, r x = env x) :
    (∑ t ∈ range m, markedTerm s T P env M f e t r) =
      if ∀ y ∈ e.2, r y < r e.1 then
        earlierProduct r (childMass M r) (agenda s r T).toFinset e * f e r else 0 := by
  classical
  obtain ⟨hx,hc⟩ := (mem_filter.mp (mem_filter.mp he).1).2
  obtain ⟨y,hy,hh⟩ := exists_mem_eq_sup e.2 hc.nonempty (fun y => (r y).val)
  change activation r e = (r y).val at hh
  have ht : activation r e ∈ range m := mem_range.mpr (hh.trans_lt (r y).isLt)
  rw [sum_eq_single_of_mem _ ht]
  · have hi : activation r e < (env e.1).val ↔ ∀ z ∈ e.2, r z < r e.1 := by
      rw [← hr _ hx]
      constructor
      · intro h z hz
        change (r z).val < (r e.1).val
        exact lt_of_le_of_lt (Finset.le_sup (f := fun z => (r z).val) hz) h
      intro h
      exact hh.trans_lt (h y hy)
    have hg : rawGate M (clampRank env (activation r e) e.1) e r = 1 := by
      have hn : ¬ r y < clampRank env (activation r e) e.1 := by
        rw [Fin.lt_def,hh]
        exact not_lt.mpr (min_le_left _ _)
      unfold rawGate
      rw [prod_eq_zero hy (by simp [hn]),sub_zero]
    rw [earlier_factor s T P r env M h hr,← mul_prod_erase _ _ he,hg,one_mul]
    unfold markedTerm markedValue
    simp only [true_and,hi]
    split
    · exact mul_comm _ _
    · exact zero_mul _
  · intro t _ hne
    simp [markedTerm,markedValue,Ne.symm hne]

omit [NeZero m] in
theorem cascade_pointwise (s T P : Finset H) (env r : H → Fin m) (M : Message H m)
    (f : Event H → (H → Fin m) → ℝ) (hM : ValidMessage s M)
    (hf : ∀ e ∈ rows s T P, 0 ≤ f e r) (h : Ready T P r) (hr : ∀ x ∈ T, r x = env x) :
    cascade (childMass M r) (fun e => f e r) (agenda s r T) ≤
      ∑ e ∈ rows s T P, ∑ t ∈ range m, markedTerm s T P env M f e t r := by
  classical
  have hq : ∀ e ∈ agenda s r T, 0 ≤ childMass M r e ∧ childMass M r e ≤ 1 :=
    fun e _ => unit_product e.2 _ (fun _ _ => hM.bounds _ _ _)
  have hfn : ∀ e ∈ agenda s r T, 0 ≤ f e r := by
    intro e he
    rw [← List.mem_toFinset,active_rows s T P r h] at he
    exact hf e (mem_filter.mp he).1
  refine (cascade_bound r _ _ _ hq hfn (agenda_nodup _ _ _) (agenda_ordered _ _ _)).trans_eq ?_
  symm
  refine (sum_congr rfl (fun e he => marked_row s T P env r M f e he h hr)).trans ?_
  rw [← sum_filter,← active_rows s T P r h]

end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
variable {H : Type} [DecidableEq H] [AddCommGroup H] [Fintype H] {m : ℕ} [NeZero m]

def raceKernel (s T P : Finset H) (env : H → Fin m) (M : Message H m)
    (f : Event H → (H → Fin m) → ℝ) :=
  ∑ e ∈ rows s T P, ∑ t ∈ range m, batch (markedValue env f e t) e.2.toList env *
    ∏ a ∈ (rows s T P).erase e, gate M (clampRank env t a.1) a

theorem batch_cascade (s T P : Finset H) (env : H → Fin m) (M : Message H m)
    (f : Event H → (H → Fin m) → ℝ) (hM : ValidMessage s M)
    (hf : ∀ e ∈ rows s T P, ∀ r, 0 ≤ f e r)
    (hlocal : ∀ e ∈ rows s T P, ∀ a b, (∀ y ∈ e.2, a y = b y) → f e a = f e b)
    (h : Ready T P env) (hd : (slots s T P).Nodup)
    (hs : ∀ y ∈ slots s T P, y ∉ T ∧ y ∉ P) :
    batch (fun r => cascade (childMass M r) (fun e => f e r) (agenda s r T)) (slots s T P) env ≤
      raceKernel s T P env M f := by
  trans batch (fun r => ∑ e ∈ rows s T P, ∑ t ∈ range m, markedTerm s T P env M f e t r)
    (slots s T P) env
  · apply batch_mono
    intro r hr
    have ht : ∀ y ∈ T, r y = env y := fun y hy => hr y fun h => (hs y h).1 hy
    have hp : ∀ y ∈ P, r y = env y := fun y hy => hr y fun h => (hs y h).2 hy
    have hready : Ready T P r := by
      rcases h with he|he
      · exact .inl he
      right
      intro x hx
      obtain ⟨y,hy,hl⟩ := he _ hx
      exact ⟨y,hy,by rwa [ht _ hx,hp _ hy]⟩
    exact cascade_pointwise s T P env r M f hM (fun e he => hf e he r) hready ht
  apply le_of_eq
  unfold raceKernel
  rw [batch_sum]
  apply sum_congr rfl
  intro e he
  rw [batch_sum]
  apply sum_congr rfl
  intro t _
  exact batch_marked s T P env (clampRank env t) M e he hd _
    (marked_local env f e t (hlocal e he))

theorem raceKernel_drop (s T P : Finset H) (env : H → Fin m) (M : Message H m)
    (f : Event H → (H → Fin m) → ℝ) (hM : ValidMessage s M)
    (hf : ∀ e ∈ rows s T P, ∀ r, 0 ≤ f e r) (hs : SafeRows s T)
    (hg : ∀ e ∈ rows s T P, ∀ u, 1/2 ≤ gate M u e) :
    raceKernel s T P env M f ≤
      ∑ e ∈ rows s T P, ∑ t ∈ range m, batch (markedValue env f e t) e.2.toList env *
        (2*∏ x ∈ T, M P x (clampRank env t x)) := by
  apply sum_le_sum
  intro e he
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left
  · rw [← message_rows s T P (clampRank env t) M hM hs,← mul_prod_erase _ _ he]
    have hp : 0 ≤ ∏ a ∈ (rows s T P).erase e, gate M (clampRank env t a.1) a :=
      prod_nonneg (fun a _ => (gate_bounds M _ a hM.bounds).1)
    nlinarith [mul_le_mul_of_nonneg_right (hg e he (clampRank env t e.1)) hp]
  rw [← batch_const (0 : ℝ) e.2.toList env]
  apply batch_mono
  intro r _
  unfold markedValue
  split
  · exact hf _ he _
  · exact le_rfl

end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
variable {H : Type} {m : ℕ}

theorem cascade_mono (q f g : Event H → ℝ) (es : List (Event H))
    (hq : ∀ e ∈ es, q e ≤ 1) (h : ∀ e ∈ es, f e ≤ g e) :
    cascade q f es ≤ cascade q g es := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    rw [cascade,cascade]
    exact add_le_add (h _ (by simp)) (mul_le_mul_of_nonneg_left
      (ih (fun a ha => hq a (by simp [ha])) (fun a ha => h a (by simp [ha])))
      (sub_nonneg.mpr (hq e (by simp))))

namespace ReadBill
variable [DecidableEq H]

theorem load_depth {V : Type} [Fintype V] (b : (H → V) → ReadBill H) (xs : List H) (env : H → V) :
    (loadBill b xs env).depth = batch (fun r => (b r).depth) xs env := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih => simp [loadBill,record,average,batch,ih]

theorem load_mask {V : Type} [Fintype V] (b : (H → V) → ReadBill H) (xs : List H) (env : H → V) :
    (loadBill b xs env).mask = batch (fun r => (b r).mask) xs env := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih => simp [loadBill,record,average,batch,ih]

variable [AddCommGroup H] [Fintype H] [NeZero m]

theorem depth_step (s T P : Finset H) (env : H → Fin m) (k : ℕ)
    (f : Event H → (H → Fin m) → ℝ)
    (hf : ∀ e ∈ rows s T P, ∀ r, 0 ≤ f e r)
    (hl : ∀ e ∈ rows s T P, ∀ a b, (∀ y ∈ e.2, a y = b y) → f e a = f e b)
    (h : Ready T P env) (hs : safeMask s T P = true)
    (hh : ∀ e ∈ rows s T P, ∀ r, (∀ y ∈ e.2, r y < r e.1) →
      (tests s k e.2 (insert e.1 e.2) r).depth ≤ f e r) :
    (tests s (k+1) T P env).depth ≤ raceKernel s T P env (idealMessage m s) f := by
  classical
  rw [tests]
  split
  case isFalse => contradiction
  rw [load_depth]
  simp only [safeMask,decide_eq_true_eq] at hs
  obtain ⟨_,hd,hf'⟩ := hs
  have hM := tree_valid (m := m) s _ (ideal_rows s)
  refine le_trans ?_ (batch_cascade s T P env _ f hM hf hl h hd hf')
  apply batch_mono
  intro r hr
  rw [agenda_depth]
  apply cascade_mono
  · intro e _
    exact (unit_product e.2 _ (fun _ _ => hM.bounds _ _ _)).2
  intro e he
  have ht : ∀ y ∈ T, r y = env y := fun y hy => hr y fun h => (hf' y h).1 hy
  have hp : ∀ y ∈ P, r y = env y := fun y hy => hr y fun h => (hf' y h).2 hy
  have hready : Ready T P r := by
    rcases h with he|he
    · exact .inl he
    right
    intro x hx
    obtain ⟨y,hy,hl⟩ := he _ hx
    exact ⟨y,hy,by rwa [ht _ hx,hp _ hy]⟩
  rw [← List.mem_toFinset,active_rows s T P r hready] at he
  exact hh e (mem_filter.mp he).1 r (mem_filter.mp he).2

end ReadBill
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

def weight (h : ℝ) (i : ℕ) := 1+h*i

theorem weight_pos {h : ℝ} (hh : 0 ≤ h) (i : ℕ) : 0 < weight h i := by
  unfold weight
  positivity

theorem weight_mono {h : ℝ} (hh : 0 ≤ h) : Monotone (weight h) :=
  fun _ _ hij => add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) hh) _

theorem scalar_lower {h ρ : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ ρ) (i : ℕ) :
    weight h i ≤ exp (scalarGrid ρ h i + ρ*(scalarGrid ρ h i)^2) := by
  induction i with
  | zero => simp [weight,scalarGrid]
  | succ i ih =>
    let z := scalarGrid ρ h i
    let t := h * flux ρ z
    have hz : 0 ≤ z := scalar_increase hh _
    have ht : 0 ≤ t := mul_nonneg hh (exp_pos _).le
    have he : exp (z+ρ*z^2)*t = h := by
      unfold t flux
      rw [mul_left_comm,← exp_add]
      ring_nf
      simp
    have hc : z+ρ*z^2 + t ≤ z+t+ρ*(z+t)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hz (le_add_of_nonneg_right ht) 2) hr]
    rw [scalarGrid]
    refine le_trans ?_ (exp_le_exp.mpr hc)
    rw [exp_add (z+ρ*z^2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
    rw [mul_add,he,mul_one]
    change weight h i ≤ exp (z+ρ*z^2) at ih
    unfold weight at *
    rw [Nat.cast_succ]
    linarith

theorem scalar_survival {h ρ : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ ρ) (i : ℕ) :
    flux ρ (scalarGrid ρ h i) ≤ 1 / weight h i := by
  rw [flux,← neg_add',exp_neg,← one_div]
  exact one_div_le_one_div_of_le (weight_pos hh i) (scalar_lower hh hr i)

theorem weight_harmonic {h : ℝ} (hh : 0 ≤ h) (i : ℕ) :
    h * (∑ j ∈ range (i+1), 1 / weight h j) ≤ h + log (weight h i) := by
  induction i with
  | zero => simp [weight]
  | succ i ih =>
    have hp := weight_pos hh i
    have hq := weight_pos hh (i+1)
    have he := log_le_sub_one_of_pos (div_pos hp hq)
    rw [log_div hp.ne' hq.ne'] at he
    have hd : weight h i / weight h (i+1) - 1 = -h/weight h (i+1) := by
      field_simp
      unfold weight
      push_cast
      ring
    rw [hd,neg_div] at he
    rw [sum_range_succ _ (i+1),mul_add,← mul_div_assoc,mul_one]
    linarith

theorem weight_power {h : ℝ} (hh : 0 ≤ h) (i a : ℕ) :
    ((a:ℝ)+1)*h * (∑ j ∈ range i, weight h j ^ a) ≤ weight h i^(a+1)-1 := by
  have hi : ∀ j, ((a:ℝ)+1)*h * weight h j ^ a ≤ weight h (j+1)^(a+1)-weight h j^(a+1) := by
    intro j
    have hp := weight_pos hh j
    have ht := one_add_mul_le_pow (show -2 ≤ h / weight h j by
      linarith [div_nonneg hh hp.le]) (a+1)
    have hc := mul_le_mul_of_nonneg_right ht (pow_nonneg hp.le (a+1))
    rw [← mul_pow] at hc
    have he : (1+h/weight h j)*weight h j = weight h (j+1) := by
      rw [add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
      unfold weight
      push_cast
      ring
    rw [he,Nat.cast_succ,add_mul,one_mul,pow_succ (weight h j)] at hc
    have haux : ((a:ℝ)+1) * (h/weight h j) * (weight h j^a*weight h j) =
        ((a:ℝ)+1)*h*weight h j^a := by field_simp
    rw [haux] at hc
    rw [pow_succ (weight h j)]
    linarith
  rw [mul_sum]
  refine (sum_le_sum (fun j _ => hi j)).trans_eq ?_
  rw [sum_range_sub (fun j => weight h j^(a+1))]
  simp [weight]

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ} [NeZero m]

structure PathHost (s : Finset H) (m : ℕ) (d E D C : ℝ) : Prop where
  positive : 0 < d
  binary : 0 ≤ E
  triple : 0 ≤ D
  factor : 1 ≤ C
  degrees : ∀ v ∈ ordinarySet s, graphDegree s v ≤ E ∧ 2*tripleDegree s v ≤ D
  gate : ∀ x e, e ∈ idealHost s ∅ x → ∀ u, 1/2 ≤ Response.SumFree.gate (idealMessage m s) u e
  survival : ∀ x ∈ ordinarySet s, ∀ P u,
    idealMessage m s P x u ≤ C/weight (d/m) u.val

namespace HostBounds
variable {s : Finset H} {O : Oscillation (ordinarySet s)} {d ρ Z : ℝ}
variable (B : HostBounds s O d ρ Z)

theorem survival (u : Fin m)
    (hZ : scalarGrid ρ (d/m) u.val ≤ Z)
    (hm : |O.mean (δrow (idealMessage m s) d ρ u.val)| ≤ 1)
    (hx : ∀ v ∈ ordinarySet s, |δrow (idealMessage m s) d ρ u.val v| ≤ 1)
    (v : H) (hv : v ∈ ordinarySet s) :
    idealMessage m s ∅ v u ≤ exp (2+B.R)/weight (d/m) u.val := by
  let z := scalarGrid ρ (d/m) u.val
  let x := δrow (idealMessage m s) d ρ u.val
  let μ := O.mean x
  have hd := B.positive
  have hz : 0 ≤ z := scalar_increase (by positivity) _
  have hs : -μ*(1+2*ρ*z+ρ*μ) ≤ 2 := by
    have ht : ρ*(2*z+1) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) B.mix).trans B.slope
    obtain ⟨ha,hb⟩ := abs_le.mp (show |μ| ≤ 1 from hm)
    have h : 0 ≤ 1+2*ρ*z+ρ*μ ∧ 1+2*ρ*z+ρ*μ ≤ 2 := by
      constructor <;> nlinarith [mul_nonneg B.mix hz,
        mul_le_mul_of_nonneg_left ha B.mix,mul_le_mul_of_nonneg_left hb B.mix]
    exact (mul_le_of_le_one_left h.1 (by linarith)).trans h.2
  obtain ⟨hp,hlog⟩ := B.profile_error u hZ hx v hv
  have hdeg := B.degree v hv z μ hz hZ hm
  have hl := profile_sum (d := d) s v hz hZ hx hm
  have hr := (B.centered x hm hx).2 v hv
  apply le_trans _ (show exp (2+B.R)*flux ρ z ≤ exp (2+B.R)/weight (d/m) u.val by
    simpa [div_eq_mul_inv,z] using mul_le_mul_of_nonneg_left
      (scalar_survival (show 0 ≤ d/m by positivity) B.mix u.val) (exp_pos (2+B.R)).le)
  rw [flux,← exp_add,← log_le_iff_le_exp hp]
  have hg := neg_le_abs (hostSum s (centeredGraph d μ x) v)
  rw [abs_le] at hlog hdeg hl
  change |hostSum s (centeredGraph d μ x) v| + hostSum s (tripleEnvelope d Z μ x) v + 2*B.a ≤ B.R at hr
  change -(B.a) ≤ log _ + hostSum s (profile d z x) v ∧ log _ + hostSum s (profile d z x) v ≤ B.a at hlog
  linarith

end HostBounds
namespace SpectralHost
variable {s : Finset H} {d ρ Z : ℝ} (B : SpectralHost s d ρ Z)

theorem path_host (mesh : d/m * exp 2 * 2 ≤ 1)
    (hZ : scalarGrid ρ (d/m) m ≤ Z)
    (small : (((ordinarySet s).card : ℝ)^B.p⁻¹+1) *
      (B.ε * exp ((3*exp (2+B.radius)*B.κ)*Z)) ≤ 1) :
    PathHost s m d B.E B.D (2*exp (2+B.radius)) := by
  have hd := B.positive
  have hh : 0 ≤ d/m := by positivity
  have hz := B.horizon
  have he : 0 ≤ B.E := by
    obtain ⟨v,hv⟩ := B.nonempty
    exact (show 0 ≤ graphDegree s v from Nat.cast_nonneg _).trans (B.degrees v hv).1
  have hr : 0 ≤ B.radius := by
    have := B.error
    have := B.cap
    unfold radius
    positivity
  let b := B.bounds.toBudget mesh hZ small
  let M := idealMessage m s
  have hg : ∀ x e, e ∈ idealHost s ∅ x → ∀ u, 1/2 ≤ gate M u e := by
    intro x e he u
    have hu := b.inside u.val u.isLt.le (b.propagate _ u.isLt.le)
    have ht := (scalar_mono (ρ := ρ) hh u.isLt.le).trans hZ
    have hc : ∀ v ∈ ordinarySet s, cumulative M ∅ v u.val ≤ (Z+1)/d := by
      intro v hv
      rw [le_div_iff₀ hd]
      have h : |d * cumulative M ∅ v u.val - scalarGrid ρ (d/m) u.val| ≤ 1 := hu.2 v hv
      linarith [(abs_le.mp h).2]
    have hb : 0 ≤ (Z+1)/d := by positivity
    have hv := small_gate s x u (by positivity : 0 ≤ 2*((Z+1)/d)) (by linarith [B.sparse])
      (fun P y hy => (parent_integral s hb B.sparse _ u.isLt.le hc P y hy).2.2) e he
    exact (show 1/2 ≤ 1-2*((Z+1)/d) by linarith [B.sparse]).trans hv
  refine ⟨hd,he,B.cap.le,by linarith [one_le_exp (show 0 ≤ 2+B.radius by linarith)],
    fun v hv => ⟨(B.degrees v hv).1,(B.degrees v hv).2.1⟩,hg,?_⟩
  intro x hx P u
  have hu := b.inside u.val u.isLt.le (b.propagate _ u.isLt.le)
  have ht := (scalar_mono (ρ := ρ) hh u.isLt.le).trans hZ
  have hs : M ∅ x u ≤ exp (2+B.radius)/weight (d/m) u.val :=
    B.bounds.survival u ht hu.1 hu.2 x hx
  have hp : (1-1/2) * M P x u ≤ M ∅ x u :=
    (parent_comparison s P x u (by norm_num : (0 : ℝ) ≤ 1/2)
      (fun e he => (by norm_num : (1:ℝ)-1/2 ≤ 1/2).trans (hg x e he u))).1
  rw [mul_div_assoc]
  change M P x u ≤ _
  linarith

end SpectralHost
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] {m : ℕ}

def topRank (T : Finset H) (r : H → Fin m) := T.sup (fun x => (r x).val)

def potential (h : ℝ) (a : ℕ) (T : Finset H) (r : H → Fin m) :=
  weight h (topRank T r)^(a+3) / ∏ y ∈ T, weight h (r y).val

omit [DecidableEq H] in
theorem potential_pos {h : ℝ} (hh : 0 ≤ h) (a : ℕ) (T : Finset H) (r : H → Fin m) :
    0 < potential h a T r := by
  exact div_pos (pow_pos (weight_pos hh _) _) (prod_pos (fun y _ => weight_pos hh _))

omit [DecidableEq H] in
theorem potential_local (h : ℝ) (a : ℕ) (T : Finset H) (r r' : H → Fin m)
    (he : ∀ y ∈ T, r y = r' y) : potential h a T r = potential h a T r' := by
  have ht : topRank T r = topRank T r' := by
    apply Finset.sup_congr rfl
    intro y hy
    rw [he y hy]
  unfold potential
  rw [ht]
  congr 1
  apply prod_congr rfl
  intro y hy
  rw [he y hy]

omit [DecidableEq H] in
theorem weight_upper {h : ℝ} (hh : 0 ≤ h) (T : Finset H) (r : H → Fin m) :
    (∏ y ∈ T, weight h (r y).val) ≤ weight h (topRank T r)^T.card := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun y _ => (weight_pos hh _).le)
    (fun y hy => weight_mono hh (le_sup (f := fun x => (r x).val) hy))

omit [DecidableEq H] in
theorem potential_unit {h : ℝ} (hh : 0 ≤ h) (a : ℕ) (T : Finset H) (r : H → Fin m)
    (ht : T.card ≤ 2) : 1 ≤ potential h a T r := by
  rw [potential,le_div_iff₀ (prod_pos (fun y _ => weight_pos hh _)),one_mul]
  apply (weight_upper hh T r).trans
  apply pow_le_pow_right₀ _ (by omega)
  exact le_add_of_nonneg_right (by positivity)

def atom (h : ℝ) (i : ℕ) (x y : H) (u : Fin m) : ℝ :=
  if x = y then (if u.val = i then 1 else 0)
  else if u.val ≤ i then 1/weight h u.val else 0

theorem atom_nonneg {h : ℝ} (hh : 0 ≤ h) (i : ℕ) (x y : H) (u : Fin m) :
    0 ≤ atom h i x y u := by
  unfold atom
  split
  · split <;> norm_num
  split
  · exact one_div_nonneg.mpr (weight_pos hh _).le
  exact le_rfl

theorem potential_atom (h : ℝ) (hh : 0 ≤ h) (a : ℕ) (e : Event H)
    (r : H → Fin m) (x : H) (hx : x ∈ e.2) (hm : activation r e = (r x).val) :
    potential h a e.2 r = weight h (activation r e)^(a+2) *
      ∏ y ∈ e.2, atom h (activation r e) x y (r y) := by
  let t := activation r e
  have ht : topRank e.2 r = t := rfl
  have he : (∏ y ∈ e.2, atom h t x y (r y)) =
      1 / (∏ y ∈ e.2.erase x, weight h (r y).val) := by
    rw [← mul_prod_erase _ _ hx]
    have ha : atom h t x x (r x) = 1 := by simp [atom,show (r x).val = t from hm.symm]
    rw [ha,one_mul,one_div,← prod_inv_distrib]
    apply prod_congr rfl
    intro y hy
    have hxy := (mem_erase.mp hy).1.symm
    have hu : (r y).val ≤ t := le_sup (f := fun y => (r y).val) (mem_erase.mp hy).2
    simp [atom,hxy,hu]
  change potential h a e.2 r = weight h t ^ (a+2) * _
  rw [potential,ht,he,← mul_prod_erase _ _ hx,← hm]
  have hw := weight_pos hh t
  change weight h t ^ (a+3) / (weight h t * _) = _
  rw [pow_succ _ (a+2),mul_comm _ (weight h t),mul_div_mul_left _ _ hw.ne',← mul_div_assoc,mul_one]

theorem marked_potential {h : ℝ} (hh : 0 ≤ h) (a k : ℕ) (e : Event H)
    (he : e.2.Nonempty) (env : H → Fin m) (i : ℕ) (r : H → Fin m) :
    markedValue env (fun e r => (1/2:ℝ)^k * potential h a e.2 r) e i r ≤
      (1/2:ℝ)^k * weight h i^(a+2) * ∑ x ∈ e.2, ∏ y ∈ e.2, atom h i x y (r y) := by
  have hn : ∀ x ∈ e.2, 0 ≤ ∏ y ∈ e.2, atom h i x y (r y) :=
    fun _ _ => prod_nonneg (fun _ _ => atom_nonneg hh _ _ _ _)
  have hp := weight_pos hh i
  unfold markedValue
  split
  next hi =>
    obtain ⟨x,hx,hm⟩ := exists_mem_eq_sup e.2 he (fun y => (r y).val)
    dsimp only
    rw [potential_atom h hh a e r x hx hm,hi.1,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (single_le_sum hn hx) (by positivity)
  exact mul_nonneg (by positivity) (sum_nonneg hn)

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] {m : ℕ} [NeZero m]

def beta (d : ℝ) (m : ℕ) := (d/m + log (1+d))/d

omit [NeZero m] in
theorem atom_self (h : ℝ) (i : ℕ) (hi : i < m) (x : H) :
    (∑ u : Fin m, atom h i x x u)/(Fintype.card (Fin m) : ℝ) = 1/(m:ℝ) := by
  have he : ∀ u : Fin m, atom h i x x u = if u = ⟨i,hi⟩ then 1 else 0 := by
    intro u
    simp [atom,Fin.ext_iff]
  simp [he]

theorem atom_other {d : ℝ} (hd : 0 < d) (i : ℕ) (hi : i < m) (x y : H) (hne : x ≠ y) :
    (∑ u : Fin m, atom (d/m) i x y u)/(Fintype.card (Fin m) : ℝ) ≤ beta d m := by
  let h := d / m
  have hh : 0 ≤ h := by unfold h; positivity
  have he : (∑ u : Fin m, atom h i x y u) = ∑ j ∈ range (i+1), 1 / weight h j := by
    simp only [atom,hne,ite_false]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ i then 1 / weight h j else 0),
      ← sum_filter]
    congr 1
    ext j
    simp only [mem_filter,mem_range]
    omega
  have hm : weight h m = 1+d := by
    unfold weight h
    rw [div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne m)]
  have ht := log_le_log (weight_pos hh i) ((weight_mono hh hi.le).trans_eq hm)
  rw [Fintype.card_fin,he,beta,le_div_iff₀ hd]
  have he' : (∑ j ∈ range (i+1), 1 / weight h j)/(m:ℝ)*d =
      h * (∑ j ∈ range (i+1), 1 / weight h j) := by unfold h;ring
  rw [he']
  exact (weight_harmonic hh i).trans (add_le_add_right ht _)

theorem atom_batch {d : ℝ} (hd : 0 < d) (i : ℕ) (hi : i < m) (x : H)
    (S : Finset H) (hx : x ∈ S) (env : H → Fin m) :
    batch (fun r => ∏ y ∈ S, atom (d/m) i x y (r y)) S.toList env ≤
      (1/(m:ℝ)) * beta d m ^ (S.card-1) := by
  rw [batch_singletons S (atom (d/m) i x),← mul_prod_erase _ _ hx,atom_self _ i hi x]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh : 0 ≤ d/m := by positivity
  have he := prod_le_prod₀ (s := S.erase x)
    (f := fun y => (∑ u : Fin m, atom (d/m) i x y u)/(Fintype.card (Fin m) : ℝ))
    (fun y _ => div_nonneg (sum_nonneg (fun u _ => atom_nonneg hh i x y u)) (by positivity))
    (g := fun _ => beta d m)
    (fun y hy => atom_other hd i hi x y (mem_erase.mp hy).1.symm)
  simpa [prod_const,card_erase_of_mem hx] using he

def perEvent (d : ℝ) (m : ℕ) (e : Event H) :=
  (e.2.card:ℝ)*((1/(m:ℝ))*beta d m^(e.2.card-1))

def leafBound (d : ℝ) (m a k : ℕ) (e : Event H) (r : H → Fin m) :=
  (1/2:ℝ)^k * potential (d/m) a e.2 r

theorem event_batch {d : ℝ} (hd : 0 < d) (a k : ℕ) (e : Event H) (he : e.2.Nonempty)
    (env : H → Fin m) (i : ℕ) (hi : i < m) :
    batch (markedValue env (leafBound d m a k) e i) e.2.toList env ≤
      (1/2:ℝ)^k * weight (d/m) i^(a+2) * perEvent d m e := by
  have hh : 0 ≤ d/m := by positivity
  refine (batch_mono _ _ _ _ (fun r _ => marked_potential hh a k e he env i r)).trans ?_
  rw [batch_scale,batch_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (pow_nonneg (weight_pos hh _).le _))
  exact (sum_le_sum (fun x hx => atom_batch hd i hi x e.2 hx env)).trans_eq
    (by rw [sum_const,nsmul_eq_mul]; rfl)

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] [Fintype H] [AddCommGroup H] {m : ℕ} [NeZero m]
variable {s : Finset H} {d E D C : ℝ}

theorem row_ideal {T P : Finset H} (hs : SafeRows s T)
    (e : Event H) (he : e ∈ rows s T P) :
    e.1 ∈ T ∧ e ∈ idealHost s ∅ e.1 := by
  classical
  obtain ⟨hx,hc⟩ := (mem_filter.mp (mem_filter.mp he).1).2
  have ha : SafeRows s {e.1} := fun y hy => hs y ((singleton_subset_iff.mpr hx) hy)
  rw [ideal_rows _ _ _ ha]
  exact ⟨hx,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,hc⟩,insert_ne_empty _ _⟩⟩

omit [NeZero m] in
theorem beta_nonneg (hd : 0 < d) (m : ℕ) : 0 ≤ beta d m :=
  div_nonneg (add_nonneg (by positivity) (log_nonneg (by linarith))) hd.le

omit [DecidableEq H] [Fintype H] [AddCommGroup H] [NeZero m] in
theorem perEvent_nonneg (hd : 0 < d) (m : ℕ) (e : Event H) : 0 ≤ perEvent d m e := by
  have := beta_nonneg hd m
  unfold perEvent
  positivity

namespace PathHost
variable (B : PathHost s m d E D C)

include B in
omit [NeZero m] in
theorem row_total {T P : Finset H} (hs : SafeRows s T) (ht : T ⊆ ordinarySet s) (hn : T.card ≤ 2) :
    ∑ e ∈ rows s T P, perEvent d m e ≤ 2*(E+D*beta d m)/m := by
  have hd := B.positive
  have he := B.binary
  have hD := B.triple
  have hb := beta_nonneg hd m
  have hr : ∀ e ∈ rows s T P, e.1 ∈ T := fun e h => (row_ideal hs e h).1
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hr]
  have hv : ∀ v ∈ T, ∑ e ∈ (rows s T P).filter (fun e => e.1 = v), perEvent d m e ≤
      (E+D*beta d m)/m := by
    intro v hx
    have hh : (rows s T P).filter (fun e => e.1 = v) ⊆ idealHost s ∅ v := by
      intro e h
      obtain ⟨hm,heq⟩ := mem_filter.mp h
      rw [← heq]
      exact (row_ideal hs _ hm).2
    obtain ⟨hg,ht'⟩ := B.degrees v (ht hx)
    refine (sum_le_sum_of_subset_of_nonneg hh (fun e _ _ => perEvent_nonneg hd _ e)).trans ?_
    change hostSum s (perEvent d m) v ≤ _
    rw [host_count s v _ (1/m) (2*((1/m)*beta d m))]
    · have hf : graphDegree s v*(1/m)+tripleDegree s v*(2*((1/m)*beta d m)) =
          (graphDegree s v+2*tripleDegree s v*beta d m)/m := by ring
      rw [hf]
      exact div_le_div_of_nonneg_right
        (add_le_add hg (mul_le_mul_of_nonneg_right ht' hb)) (by positivity)
    · intro e _ h; simp [perEvent,h]
    · intro e _ h; norm_num [perEvent,h]
  refine (sum_le_sum hv).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hn : (T.card:ℝ) ≤ 2) (by positivity)) (by positivity)

include B in
theorem targets {T : Finset H} (ht : T ⊆ ordinarySet s) (hn : T.card ≤ 2) (P : Finset H)
    (env : H → Fin m) (i : ℕ) (hi : i ≤ topRank T env) :
    (∏ y ∈ T, idealMessage m s P y (clampRank env i y)) ≤
      (C * weight (d/m) (topRank T env) / weight (d/m) i)^2 /
        ∏ y ∈ T, weight (d/m) (env y).val := by
  let h := d/m
  let U := topRank T env
  have hd := B.positive
  have hh : 0 ≤ h := by unfold h; positivity
  have hw := weight_pos hh
  have hc := B.factor
  have hU : 1 ≤ C * weight h U / weight h i := by
    rw [le_div_iff₀ (hw i),one_mul]
    exact (weight_mono hh hi).trans (le_mul_of_one_le_left (hw _).le hc)
  rw [le_div_iff₀ (prod_pos (fun _ _ => (hw _))),← prod_mul_distrib]
  refine le_trans ?_ (pow_le_pow_right₀ hU hn)
  rw [← prod_const]
  have hm := (tree_valid (m := m) s _ (ideal_rows s)).bounds
  apply prod_le_prod₀
  · exact fun y _ => mul_nonneg (hm _ _ _).1 (hw _).le
  intro y hy
  apply (mul_le_mul_of_nonneg_right (B.survival _ (ht hy) P _) (hw _).le).trans
  have hu : (env y).val ≤ U := le_sup (f := fun y => (env y).val) hy
  change C / weight h (min i (env y).val) * weight h (env y).val ≤ C * weight h U / weight h i
  rcases le_total i (env y).val with h'|h'
  · rw [min_eq_left h',div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (weight_mono hh hu)
      (by linarith)) (hw _).le
  rw [min_eq_right h',div_mul_cancel₀ _ (hw _).ne',le_div_iff₀ (hw _)]
  exact mul_le_mul_of_nonneg_left (weight_mono hh hi) (by linarith)

end PathHost
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

theorem cost_factor {w u C B L : ℝ} (hw : 0 < w) (a k : ℕ) :
    ((1/2:ℝ)^k * w^(a+2)*B) * (2*((C*u/w)^2 / L)) =
      ((1/2:ℝ)^k * 2 * (C*u)^2 / L) * B * w^a := by
  rw [pow_add,div_pow]
  field_simp

variable {H : Type} [DecidableEq H] [Fintype H] [AddCommGroup H] {m : ℕ} [NeZero m]

omit [Fintype H] [AddCommGroup H] in
theorem marked_zero (env : H → Fin m) (f : Event H → (H → Fin m) → ℝ) (e : Event H)
    (i : ℕ) (hi : (env e.1).val ≤ i) : batch (markedValue env f e i) e.2.toList env = 0 := by
  have he : markedValue env f e i = fun _ => 0 := by
    funext r
    simp [markedValue,not_lt.mpr hi]
  rw [he,batch_const]

namespace PathHost
variable {s : Finset H} {d E D C : ℝ} (B : PathHost s m d E D C)

def shell (C h : ℝ) (k : ℕ) (T : Finset H) (env : H → Fin m) :=
  ((1/2:ℝ)^k * 2 * (C*weight h (topRank T env))^2 / ∏ y ∈ T, weight h (env y).val)

include B in
theorem kernel_row {T P : Finset H} (hs : SafeRows s T) (ht : T ⊆ ordinarySet s) (hn : T.card ≤ 2)
    (env : H → Fin m) (a k : ℕ) (e : Event H) (he : e ∈ rows s T P) :
    (∑ i ∈ range m, batch (markedValue env (leafBound d m a k) e i) e.2.toList env *
      (2*∏ y ∈ T, idealMessage m s P y (clampRank env i y))) ≤
      shell C (d/m) k T env * perEvent d m e * (∑ i ∈ range (topRank T env), weight (d/m) i^a) := by
  let U := topRank T env
  have hU : U < m := (Finset.sup_lt_iff (show ⊥ < m from NeZero.pos _)).mpr (fun _ _ => Fin.isLt _)
  have hd := B.positive
  have hh : 0 ≤ d /m := by positivity
  have hm := (tree_valid (m := m) s _ (ideal_rows s)).bounds
  obtain ⟨hx,hc⟩ := row_ideal hs e he
  have hp := (ideal_member s _ hc).2.2.1
  have hu : (env e.1).val ≤ U := le_sup (f := fun y => (env y).val) hx
  rw [← sum_subset (range_mono hU.le),mul_sum]
  · apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    apply le_trans _ (cost_factor (w := weight (d/m) i) (C := C)
      (u := weight (d/m) U) (B := perEvent d m e)
      (L := ∏ y ∈ T, weight (d/m) (env y).val) (weight_pos hh i) a k).le
    apply mul_le_mul (event_batch hd a k e hp env i (h.trans hU))
    · exact mul_le_mul_of_nonneg_left (B.targets ht hn P env i h.le) (by norm_num)
    · exact mul_nonneg (by norm_num) (prod_nonneg (fun _ _ => (hm _ _ _).1))
    · have := perEvent_nonneg hd m e
      have := weight_pos hh i
      positivity
  intro i _ hi
  rw [marked_zero env _ e i (hu.trans (not_lt.mp (mt mem_range.mpr hi))),zero_mul]

include B in
theorem kernel_bound {T P : Finset H} (hs : SafeRows s T) (ht : T ⊆ ordinarySet s) (hn : T.card ≤ 2)
    (env : H → Fin m) (a k : ℕ) :
    raceKernel s T P env (idealMessage m s) (leafBound d m a k) ≤
      shell C (d/m) k T env * (2*(E+D*beta d m)/m) *
        (∑ i ∈ range (topRank T env), weight (d/m) i^a) := by
  have hd := B.positive
  have hh : 0 ≤ d /m := by positivity
  have hp : 0 ≤ shell C (d/m) k T env := div_nonneg (by positivity)
    (prod_nonneg (fun _ _ => (weight_pos hh _).le))
  have hf : ∀ e ∈ rows s T P, ∀ r, 0 ≤ leafBound d m a k e r := fun _ _ _ =>
    mul_nonneg (by positivity) (potential_pos hh _ _ _).le
  have hg : ∀ e ∈ rows s T P, ∀ u, 1/2 ≤ Response.SumFree.gate (idealMessage m s) u e :=
    fun e he => B.gate _ _ (row_ideal hs e he).2
  refine (raceKernel_drop s T P env _ _ (tree_valid s _ (ideal_rows s)) hf hs hg).trans ?_
  refine (sum_le_sum (B.kernel_row hs ht hn env a k)).trans ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (B.row_total hs ht hn) hp)
    (sum_nonneg (fun i _ => pow_nonneg (weight_pos hh i).le _))

end PathHost
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

theorem scalar_kernel {m a : ℕ} [NeZero m] {d E D C L : ℝ} (hd : 0 < d) (hl : 0 < L)
    (h : 8*C^2*(E+D*beta d m) ≤ ((a:ℝ)+1)*d) (k i : ℕ) :
    ((1/2:ℝ)^k*2*(C*weight (d/m) i)^2/L) * (2*(E+D*beta d m)/m) *
        (∑ j ∈ range i, weight (d/m) j ^ a) ≤
      (1/2:ℝ)^(k+1) * (weight (d/m) i ^ (a+3) / L) := by
  let w := weight (d/m) i
  let c := (1/2:ℝ)^(k+1)*w^2/L
  let S := ∑ j ∈ range i, weight (d/m) j ^ a
  have hh : 0 ≤ d/m := by positivity
  have hs : 0 ≤ S := sum_nonneg (fun _ _ => pow_nonneg (weight_pos hh _).le _)
  have hc : 0 ≤ c := by unfold c;positivity
  have h1 : (8*C^2*(E+D*beta d m)/m) * S ≤ w^(a+1) := by
    have he := div_le_div_of_nonneg_right h (by positivity : 0 ≤ (m:ℝ))
    rw [mul_div_assoc ((a:ℝ)+1)] at he
    exact (mul_le_mul_of_nonneg_right he hs).trans
      ((weight_power hh i a).trans (sub_le_self _ (by norm_num)))
  calc
    _ = c * ((8*C^2*(E+D*beta d m)/m)*S) := by
      unfold c w S
      rw [pow_succ (1/2:ℝ)]
      ring
    _ ≤ c * w^(a+1) := mul_le_mul_of_nonneg_left h1 hc
    _ = _ := by
      unfold c w
      ring

variable {H : Type} [DecidableEq H] [Fintype H] [AddCommGroup H] {m : ℕ} [NeZero m]
namespace PathHost
variable {s : Finset H} {d E D C : ℝ} (B : PathHost s m d E D C)

include B in
theorem depth_induction {a : ℕ} (h : 8*C^2*(E+D*beta d m) ≤ ((a:ℝ)+1)*d)
    (k : ℕ) (T P : Finset H) (env : H → Fin m)
    (ht : T ⊆ available s) (hn : T.card ≤ 2) (hr : Ready T P env) :
    (ReadBill.tests s k T P env).depth ≤ (1/2:ℝ)^k * potential (d/m) a T env := by
  have hd := B.positive
  have hh : 0 ≤ d/m := by positivity
  induction k generalizing T P env with
  | zero => simpa [ReadBill.tests,ReadBill.stop] using potential_unit hh a T env hn
  | succ k ih =>
    by_cases hs : safeMask s T P = true
    · have hm := hs
      simp only [safeMask,decide_eq_true_eq] at hm
      have ha := hm.1
      have ht' : T ⊆ ordinarySet s := by
        classical
        intro y hy
        obtain ⟨hc,_⟩ := ha y hy
        exact mem_filter.mpr ⟨ht hy,hc.1,hc.2.1⟩
      have hg : ∀ e ∈ rows s T P, ∀ r, 0 ≤ leafBound d m a k e r := fun _ _ _ =>
        mul_nonneg (by positivity) (potential_pos hh _ _ _).le
      have hl : ∀ e ∈ rows s T P, ∀ t u, (∀ y ∈ e.2, t y = u y) →
          leafBound d m a k e t = leafBound d m a k e u :=
        fun e _ t u he => congrArg (fun b => (1/2:ℝ)^k*b) (potential_local _ _ e.2 t u he)
      refine (ReadBill.depth_step s T P env k _ hg hl hr hs ?_).trans ?_
      · intro e he r her
        obtain ⟨_,_,_,hsub,hcard⟩ := ideal_member s _ (row_ideal ha _ he).2
        have hav : e.2 ⊆ available s := by
          classical
          exact fun _ hy => (mem_filter.mp (hsub hy)).1
        exact ih e.2 (insert e.1 e.2) r hav (by omega)
          (.inr fun y hy => ⟨e.1,mem_insert_self _ _,her y hy⟩)
      exact (B.kernel_bound ha ht' hn env a k).trans
        (scalar_kernel hd (prod_pos (fun y _ => weight_pos hh _)) h k _)
    rw [ReadBill.tests]
    split
    · contradiction
    exact mul_nonneg (by positivity) (potential_pos hh _ _ _).le

include B in
theorem depth_root {a : ℕ} (h : 8*C^2*(E+D*beta d m) ≤ ((a:ℝ)+1)*d)
    (k : ℕ) (x : H) (hx : x ∈ available s) :
    (ReadBill.root m k s x).depth ≤ (1/2:ℝ)^k * (1+d)^(a+2) := by
  have hd := B.positive
  have hh : 0 ≤ d/m := by positivity
  have hw : weight (d/m) m = 1+d := by
    unfold weight
    rw [div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne m)]
  have he : ∀ u : Fin m, (ReadBill.tests s k {x} ∅ (fun _ => u)).depth ≤
      (1/2:ℝ)^k * (1+d)^(a+2) := by
    intro u
    refine (B.depth_induction h k {x} ∅ _ (singleton_subset_iff.mpr hx) (by simp)
      (.inl rfl)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [potential,topRank,sup_singleton,prod_singleton]
    rw [pow_succ _ (a+2),mul_div_cancel_right₀ _ (weight_pos hh _).ne']
    exact pow_le_pow_left₀ (weight_pos hh _).le ((weight_mono hh u.isLt.le).trans_eq hw) _
  have hc : 0 < (Fintype.card (Fin m) : ℝ) := by exact_mod_cast Fintype.card_pos
  change (∑ u : Fin m, (ReadBill.tests s k {x} ∅ (fun _ => u)).depth) /
      (Fintype.card (Fin m) : ℝ) ≤ _
  rw [div_le_iff₀ hc,mul_comm _ (Fintype.card (Fin m) : ℝ)]
  simpa using sum_le_sum (s := univ) (fun u _ => he u)

end PathHost
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
variable {H : Type} [DecidableEq H] [Fintype H] [AddCommGroup H] {m : ℕ} [NeZero m]

theorem restricted_depth (m k j : ℕ) (guard : ℕ → Finset H → Prop) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ s, guard j s → ∀ x ∈ available s, (ReadBill.root m k s x).depth ≤ b) :
    readRate m k guard j ReadBill.depth ≤ b := by
  refine le_trans ?_ (run_const b j (∅ : Finset H)).le
  apply restricted_le _ _ _ (fun _ => hb)
  intro s hs
  rw [zero_add] at hs
  unfold badRate
  by_cases he : (available s).card = 0
  · simpa [he] using hb
  have hc : 0 < ((available s).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
  rw [div_le_iff₀ hc,mul_comm]
  simpa using sum_le_sum (s := available s) (fun x hx => h s hs x hx)

theorem bennett_of_collisions
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ)
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in Filter.atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hbad : Filter.Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅)
      Filter.atTop (nhds 0))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      4 ≤ Real.log (1+d k) ∧
      ∃ (ρ Z : ℝ) (B : SpectralHost t (d k) ρ Z),
        d k / M k * Real.exp 2 * 2 ≤ 1 ∧ scalarGrid ρ (d k / M k) (M k) ≤ Z ∧
        (((ordinarySet t).card : ℝ)^B.p⁻¹+1) *
          (B.ε * Real.exp ((3*Real.exp (2+B.radius)*B.κ)*Z)) ≤ 1 ∧
        ∃ a : ℕ, 8*(2*Real.exp (2+B.radius))^2*(B.E+B.D*beta (d k) (M k)) ≤ ((a:ℝ)+1)*d k ∧
          (1/2:ℝ)^(depth k) * (1+d k)^(a+2) ≤ 1/(16*d k))
    (hl : ∀ᶠ k in Filter.atTop,
      let r₀ := readRate (M k) (depth k) (trackingGuard r g k) (cutoff r k)
      r₀ ReadBill.mask ≤ 1/(16*d k) ∧ 0 < d k ∧
        r₀ ReadBill.collision ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_read_counts r p d g depth M hr hsmall hscale hsize hbad ?_ ?_
  · filter_upwards [hc] with k hk
    intro t ht
    obtain ⟨hlegal,hq,hlog,ρ,Z,B,hmesh,hZ,hε,_⟩ := hk t ht
    exact ⟨hlegal,hq,hlog,ρ,Z,B,hmesh,hZ,hε⟩
  filter_upwards [hc,hl,hsize] with k hk hs hm
  have hpos : 0 < Fintype.card (Residues k) := Fintype.card_pos
  have : NeZero (M k) := ⟨by
    intro he
    rw [he,Nat.cast_zero] at hm
    exact (not_lt.mpr hm) (by positivity)⟩
  obtain ⟨hmask,hd,hcol⟩ := hs
  refine ⟨hmask,restricted_depth _ _ _ _ _ (by positivity) ?_,hcol⟩
  intro t ht x hx
  obtain ⟨_,_,_,ρ,Z,B,hmesh,hZ,hε,a,ha,hdepth⟩ := hk t ht
  exact ((B.path_host hmesh hZ hε).depth_root ha (depth k) x hx).trans hdepth

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] [Fintype H] [AddCommGroup H] {m : ℕ} [NeZero m]

def pathWeight (d C : ℝ) (m : ℕ) (e : Event H) := 2*C^2*(m:ℝ)/d*perEvent d m e

omit [DecidableEq H] [Fintype H] [AddCommGroup H] [NeZero m] in
theorem pathWeight_nonneg {d : ℝ} (hd : 0 < d) (C : ℝ) (m : ℕ) (e : Event H) :
    0 ≤ pathWeight d C m e := mul_nonneg (by positivity) (perEvent_nonneg hd m e)

omit [DecidableEq H] [Fintype H] [AddCommGroup H] in
theorem pathWeight_eq {d : ℝ} (C : ℝ) (e : Event H) :
    pathWeight d C m e = 2*C^2 * e.2.card/d * beta d m^(e.2.card-1) := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  unfold pathWeight perEvent
  field_simp

namespace PathHost
variable {s : Finset H} {d E D C : ℝ} (B : PathHost s m d E D C)

include B in
theorem kernel_cost {T P : Finset H} (hs : SafeRows s T) (ht : T ⊆ ordinarySet s) (hn : T.card ≤ 2)
    (env : H → Fin m) (f : Event H → ℝ) (hf : ∀ e ∈ rows s T P, 0 ≤ f e) :
    raceKernel s T P env (idealMessage m s) (fun e r => f e*leafBound d m 0 0 e r) ≤
      potential (d/m) 0 T env * (∑ e ∈ rows s T P, pathWeight d C m e * f e) := by
  have hd := B.positive
  have hh : 0 ≤ d /m := by positivity
  have hg : ∀ e ∈ rows s T P, ∀ u, 1/2 ≤ Response.SumFree.gate (idealMessage m s) u e :=
    fun e he => B.gate _ _ (row_ideal hs e he).2
  have hu : ∀ e ∈ rows s T P, ∀ r, 0 ≤ f e * leafBound d m 0 0 e r :=
    fun e he _ => mul_nonneg (hf _ he) (mul_nonneg (by positivity) (potential_pos hh _ _ _).le)
  refine (raceKernel_drop s T P env _ _ (tree_valid s _ (ideal_rows s)) hu hs hg).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  have ha : ∀ i, batch (markedValue env (fun a r => f a*leafBound d m 0 0 a r) e i)
      e.2.toList env = f e * batch (markedValue env (leafBound d m 0 0) e i) e.2.toList env := by
    intro i
    rw [← batch_scale]
    apply batch_congr
    intro r _
    simp [markedValue,mul_ite]
  simp only [ha,mul_assoc,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (B.kernel_row hs ht hn env 0 0 e he) (hf e he)).trans ?_
  let w := weight (d/m) (topRank T env)
  let Z := ∏ y ∈ T, weight (d/m) (env y).val
  have hz : 0 < Z := prod_pos (fun _ _ => weight_pos hh _)
  have hw : 0 < w := weight_pos hh _
  have hi : (topRank T env:ℝ) ≤ (m:ℝ)/d * w := by
    have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
    unfold w weight
    field_simp
    linarith
  simp only [pow_zero,sum_const,nsmul_eq_mul,card_range,mul_one]
  have hpos : 0 ≤ shell C (d/m) 0 T env * perEvent d m e :=
    mul_nonneg (div_nonneg (by positivity) hz.le) (perEvent_nonneg hd _ _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hpos) (hf _ he)).trans_eq ?_
  unfold shell potential pathWeight
  simp only [pow_zero]
  ring

include B in
theorem weighted_cascade {T P : Finset H} (ht : T ⊆ available s) (hn : T.card ≤ 2)
    (env : H → Fin m) (h : Ready T P env) (hs : safeMask s T P = true)
    (g : Event H → (H → Fin m) → ℝ) (f : Event H → ℝ) (hf : ∀ e ∈ rows s T P, 0 ≤ f e)
    (hc : ∀ e ∈ rows s T P, ∀ r, (∀ y ∈ e.2, r y < r e.1) →
      g e r ≤ potential (d/m) 0 e.2 r * f e) :
    batch (fun r => cascade (childMass (idealMessage m s) r) (fun e => g e r) (agenda s r T))
        (slots s T P) env ≤
      potential (d/m) 0 T env * (∑ e ∈ rows s T P, pathWeight d C m e * f e) := by
  classical
  simp only [safeMask,decide_eq_true_eq] at hs
  obtain ⟨ha,hd,hf'⟩ := hs
  have ht' : T ⊆ ordinarySet s := by
    intro y hy
    obtain ⟨hy',_⟩ := ha y hy
    exact mem_filter.mpr ⟨ht hy,hy'.1,hy'.2.1⟩
  have hM := tree_valid (m := m) s _ (ideal_rows s)
  have hh : 0 ≤ d/m := div_nonneg B.positive.le (by positivity)
  have hu : ∀ e ∈ rows s T P, ∀ r, 0 ≤ f e * leafBound d m 0 0 e r :=
    fun e he _ => mul_nonneg (hf _ he) (mul_nonneg (by positivity) (potential_pos hh _ _ _).le)
  refine le_trans ?_ (B.kernel_cost ha ht' hn env f hf)
  refine le_trans ?_ (batch_cascade s T P env _ _ hM hu ?_ h hd hf')
  · apply batch_mono
    intro r hr
    apply cascade_mono
    · intro e _
      exact (unit_product e.2 _ (fun _ _ => hM.bounds _ _ _)).2
    intro e he
    have hr₁ : ∀ y ∈ T, r y = env y := fun y hy => hr y fun h => (hf' y h).1 hy
    have hr₂ : ∀ y ∈ P, r y = env y := fun y hy => hr y fun h => (hf' y h).2 hy
    have hready : Ready T P r := by
      rcases h with he|he
      · exact .inl he
      right
      intro x hx
      obtain ⟨y,hy,hl⟩ := he _ hx
      exact ⟨y,hy,by rwa [hr₁ _ hx,hr₂ _ hy]⟩
    rw [← List.mem_toFinset,active_rows s T P r hready] at he
    simpa [leafBound,mul_comm] using hc e (mem_filter.mp he).1 r (mem_filter.mp he).2
  intro e _ r u he
  simp only [leafBound,potential_local _ _ _ r u he]

end PathHost
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] {m : ℕ} [NeZero m]

def request (target : Option H) (bill : ReadBill H) : ℝ :=
  match target with
  | none => bill.mask
  | some x => bill.visits x

def immediate (t : Option H) (xs : List H) : ℝ :=
  match t with
  | none => 0
  | some x => xs.count x

def blockedRequest (t : Option H) : ℝ :=
  match t with
  | none => 1
  | some _ => 0

omit [NeZero m] in
theorem immediate_nonneg (t : Option H) (xs : List H) : 0 ≤ immediate t xs := by
  cases t <;> simp [immediate]

theorem load_visits (x : H) (b : (H → Fin m) → ReadBill H) (xs : List H) (env : H → Fin m) :
    (ReadBill.loadBill b xs env).visits x = immediate (some x) xs +
      batch (fun r => (b r).visits x) xs env := by
  induction xs generalizing env with
  | nil => simp [immediate,ReadBill.loadBill,batch]
  | cons y ys ih =>
    have hc : (Fintype.card (Fin m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [ReadBill.loadBill,ReadBill.record,ReadBill.average,ih,sum_add_distrib,sum_const,card_univ,
      nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hc,batch]
    by_cases h : y = x
    · simp [h,immediate,add_left_comm,add_assoc]
    simp [h,immediate]

variable [Fintype H] [AddCommGroup H]

def pathSum (s : Finset H) (d C : ℝ) (m : ℕ) (t : Option H) :
    ℕ → Finset H → Finset H → ℝ
  | 0, _, _ => 0
  | k+1, T, P => if safeMask s T P then
      immediate t (slots s T P) + ∑ e ∈ rows s T P,
        pathWeight d C m e * pathSum s d C m t k e.2 (insert e.1 e.2)
    else blockedRequest t

omit [NeZero m] in
theorem pathSum_nonneg (s : Finset H) {d : ℝ} (hd : 0 < d) (C : ℝ) (m : ℕ) (t : Option H)
    (k : ℕ) (T P : Finset H) : 0 ≤ pathSum s d C m t k T P := by
  induction k generalizing T P with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pathSum]
    split
    · exact add_nonneg (immediate_nonneg _ _) (sum_nonneg (fun e _ =>
        mul_nonneg (pathWeight_nonneg hd _ _ _) (ih _ _)))
    cases t <;> norm_num [blockedRequest]

theorem tested_request (s : Finset H) (t : Option H) (k : ℕ) (T P : Finset H)
    (env : H → Fin m) (hs : safeMask s T P = true) :
    request t (ReadBill.tests s (k+1) T P env) = immediate t (slots s T P) +
      batch (fun r => cascade (childMass (idealMessage m s) r)
        (fun e => request t (ReadBill.tests s k e.2 (insert e.1 e.2) r)) (agenda s r T))
        (slots s T P) env := by
  rw [ReadBill.tests]
  split
  case isFalse => contradiction
  cases t with
  | none => simp [request,immediate,ReadBill.load_mask,ReadBill.agenda_mask]
  | some x => simp only [request,load_visits,ReadBill.agenda_visits]

namespace PathHost
variable {s : Finset H} {d E D C : ℝ} (B : PathHost s m d E D C)

include B in
theorem request_bound (t : Option H) (k : ℕ) (T P : Finset H) (env : H → Fin m)
    (ht : T ⊆ available s) (hn : T.card ≤ 2) (hr : Ready T P env) :
    request t (ReadBill.tests s k T P env) ≤ potential (d/m) 0 T env * pathSum s d C m t k T P := by
  have hh : 0 ≤ d/m := div_nonneg B.positive.le (by positivity)
  induction k generalizing T P env with
  | zero => cases t <;> simp [ReadBill.tests,request,ReadBill.stop,pathSum]
  | succ k ih =>
    have hp := potential_unit hh 0 T env hn
    by_cases hs : safeMask s T P = true
    · rw [tested_request s t k T P env hs,pathSum]
      split
      case isFalse => contradiction
      rw [mul_add]
      apply add_le_add (le_mul_of_one_le_left (immediate_nonneg _ _) hp)
      refine B.weighted_cascade ht hn env hr hs _ _ (fun e _ => pathSum_nonneg _ B.positive _ _ _ _ _ _) ?_
      intro e he r h
      have hm := hs
      simp only [safeMask,decide_eq_true_eq] at hm
      obtain ⟨_,_,_,hsub,hcard⟩ := ideal_member s _ (row_ideal hm.1 _ he).2
      have hav : e.2 ⊆ available s := by
        classical
        exact fun _ hy => (mem_filter.mp (hsub hy)).1
      exact ih e.2 (insert e.1 e.2) r hav (by omega)
        (.inr fun y hy => ⟨e.1,mem_insert_self _ _,h y hy⟩)
    cases t <;> simp [request,ReadBill.tests,pathSum,ReadBill.stop,hs,blockedRequest,hp]

end PathHost
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] [Fintype H]

def forkTerm (S : Finset (Event H)) (F : Event H → H → ℝ) (e : Event H) :=
  ∑ y, F e y*(∑ a ∈ S.erase e, F a y)

theorem fork_nonneg (S : Finset (Event H)) (F : Event H → H → ℝ)
    (hf : ∀ e y, 0 ≤ F e y) (e : Event H) : 0 ≤ forkTerm S F e :=
  sum_nonneg (fun y _ => mul_nonneg (hf e y) (sum_nonneg (fun a _ => hf a y)))

theorem agenda_visit_sum (b : Event H → ReadBill H) (q : Event H → ℝ) (es : List (Event H))
    (F : Event H → H → ℝ) (hn : es.Nodup)
    (hq : ∀ e ∈ es, 0 ≤ q e ∧ q e ≤ 1)
    (hb : ∀ e ∈ es, ∀ y, 0 ≤ (b e).visits y ∧ (b e).visits y ≤ F e y) (y : H) :
    0 ≤ (ReadBill.agendaBill b q es).visits y ∧
      (ReadBill.agendaBill b q es).visits y ≤ ∑ e ∈ es.toFinset, F e y := by
  induction es with
  | nil => simp [ReadBill.agendaBill,ReadBill.stop]
  | cons e es ih =>
    obtain ⟨he,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨h₁,h₂⟩ := ih hn (fun a ha => hq a (by simp [ha])) (fun a ha => hb a (by simp [ha]))
    obtain ⟨ha,hc⟩ := hq e (by simp)
    obtain ⟨hd,hf⟩ := hb e (by simp) y
    rw [List.toFinset_cons,sum_insert (by simpa using he)]
    simp only [ReadBill.agendaBill,ReadBill.sequence]
    exact ⟨add_nonneg hd (mul_nonneg (sub_nonneg.mpr hc) h₁),add_le_add hf
      ((mul_le_of_le_one_left h₁ (sub_le_self _ ha)).trans h₂)⟩

theorem agenda_collision (S : Finset (Event H)) (b : Event H → ReadBill H)
    (q : Event H → ℝ) (es : List (Event H)) (F : Event H → H → ℝ)
    (hn : es.Nodup) (hs : es.toFinset ⊆ S)
    (hq : ∀ e ∈ es, 0 ≤ q e ∧ q e ≤ 1) (hf : ∀ e y, 0 ≤ F e y)
    (hb : ∀ e ∈ es, ∀ y, 0 ≤ (b e).visits y ∧ (b e).visits y ≤ F e y) :
    (ReadBill.agendaBill b q es).collision ≤ cascade q (fun e => (b e).collision) es +
      ∑ e ∈ S, forkTerm S F e := by
  refine le_trans ?_ (add_le_add_right (sum_le_sum_of_subset_of_nonneg hs
    (fun e _ _ => fork_nonneg S F hf e)) _)
  induction es with
  | nil => simp [ReadBill.agendaBill,ReadBill.stop,cascade]
  | cons e es ih =>
    obtain ⟨he,hn⟩ := List.nodup_cons.mp hn
    have hs' : es.toFinset ⊆ S := fun _ ha =>
      hs (List.mem_toFinset.mpr (List.mem_cons_of_mem e (List.mem_toFinset.mp ha)))
    have hq' : ∀ a ∈ es, 0 ≤ q a ∧ q a ≤ 1 := fun a ha => hq a (by simp [ha])
    have hb' : ∀ a ∈ es, ∀ y, 0 ≤ (b a).visits y ∧ (b a).visits y ≤ F a y :=
      fun a ha => hb a (by simp [ha])
    have ih' := ih hn hs' hq' hb'
    obtain ⟨ha,hc⟩ := hq e (by simp)
    have hcross : ∑ y, (b e).visits y * (ReadBill.agendaBill b q es).visits y ≤
        forkTerm S F e := by
      apply sum_le_sum
      intro y _
      obtain ⟨hp,hu⟩ := agenda_visit_sum b q es F hn hq' hb' y
      have hsub : es.toFinset ⊆ S.erase e := fun a h => mem_erase.mpr
        ⟨fun eq => he (eq ▸ List.mem_toFinset.mp h),hs' h⟩
      exact mul_le_mul (hb _ (by simp) y).2
        (hu.trans (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hf a y))) hp (hf e y)
    have hnn : 0 ≤ ∑ a ∈ es.toFinset, forkTerm S F a := sum_nonneg (fun _ _ => fork_nonneg _ _ hf _)
    rw [List.toFinset_cons,sum_insert (by simpa using he),cascade]
    simp only [ReadBill.agendaBill,ReadBill.sequence]
    nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hc),mul_nonneg ha hnn]

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] [Fintype H] {m : ℕ} [NeZero m]

omit [Fintype H] in
theorem batch_add_const (F : (H → Fin m) → ℝ) (c : ℝ) (xs : List H) (env : H → Fin m) :
    batch (fun r => F r + c) xs env = batch F xs env + c := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih =>
    have hc : (Fintype.card (Fin m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [batch,ih,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hc]

omit [Fintype H] in
theorem load_collision (b : (H → Fin m) → ReadBill H) (xs : List H) (env : H → Fin m)
    (F : H → ℝ) (hn : xs.Nodup)
    (hb : ∀ r, (∀ y ∉ xs, r y = env y) → ∀ y, (b r).visits y ≤ F y) :
    (ReadBill.loadBill b xs env).collision ≤
      batch (fun r => (b r).collision) xs env + ∑ y ∈ xs.toFinset, F y := by
  induction xs generalizing env with
  | nil => simp [ReadBill.loadBill,batch]
  | cons x xs ih =>
    obtain ⟨he,hn⟩ := List.nodup_cons.mp hn
    have hc : (Fintype.card (Fin m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hh : ∀ v r, (∀ y ∉ xs, r y = Function.update env x v y) → ∀ y, (b r).visits y ≤ F y := by
      intro v r hr
      apply hb r
      intro y hy
      simp only [List.mem_cons,not_or] at hy
      rw [hr y hy.2,Function.update_of_ne hy.1]
    have hv : ∀ v, (ReadBill.loadBill b xs (Function.update env x v)).visits x ≤ F x := by
      intro v
      rw [load_visits]
      have hz : immediate (some x) xs = 0 := by simp [immediate,List.count_eq_zero_of_not_mem he]
      rw [hz,zero_add,← batch_const (F x) xs (Function.update env x v)]
      exact batch_mono _ _ _ _ (fun r hr => hh v r hr x)
    simp only [ReadBill.loadBill,ReadBill.record,ReadBill.average,List.toFinset_cons]
    rw [← add_div,← sum_add_distrib,sum_insert (by simpa using he)]
    refine (div_le_div_of_nonneg_right (sum_le_sum (fun v _ =>
      add_le_add (ih (Function.update env x v) hn (hh v)) (hv v))) (by positivity :
        0 ≤ (Fintype.card (Fin m) : ℝ))).trans_eq ?_
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hc,batch]
    ring

variable [AddCommGroup H]

def expansion (s : Finset H) (m k : ℕ) (T : Finset H) (r : H → Fin m) :=
  ReadBill.agendaBill (fun e => ReadBill.tests s k e.2 (insert e.1 e.2) r)
    (childMass (idealMessage m s) r) (agenda s r T)

def arm (s : Finset H) (d C : ℝ) (m k : ℕ) (e : Event H) (y : H) :=
  (1+d)^3 * pathSum s d C m (some y) k e.2 (insert e.1 e.2)

def junction (s : Finset H) (d C : ℝ) (m k : ℕ) (T P : Finset H) :=
  let S := rows s T P
  let F := arm s d C m k
  (∑ e ∈ S, forkTerm S F e) + ∑ y ∈ (slots s T P).toFinset, ∑ e ∈ S, F e y

def pairSum (s : Finset H) (d C : ℝ) (m : ℕ) :
    ℕ → Finset H → Finset H → ℝ
  | 0, _, _ => 0
  | k+1, T, P => if safeMask s T P then
      junction s d C m k T P + ∑ e ∈ rows s T P,
        pathWeight d C m e * pairSum s d C m k e.2 (insert e.1 e.2)
    else 0

theorem pairSum_nonneg (s : Finset H) {d : ℝ} (hd : 0 < d) (C : ℝ) (m k : ℕ) (T P : Finset H) :
    0 ≤ pairSum s d C m k T P := by
  induction k generalizing T P with
  | zero => exact le_rfl
  | succ k ih =>
    have hf : ∀ e y, 0 ≤ arm s d C m k e y := fun _ _ =>
      mul_nonneg (by positivity) (pathSum_nonneg s hd C _ _ _ _ _)
    rw [pairSum]
    split
    · exact add_nonneg (add_nonneg (sum_nonneg (fun _ _ => fork_nonneg _ _ hf _))
        (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hf _ _))))
        (sum_nonneg (fun _ _ => mul_nonneg (pathWeight_nonneg hd _ _ _) (ih _ _)))
    exact le_rfl

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] [Fintype H] [AddCommGroup H] {m : ℕ} [NeZero m]
variable {s : Finset H} {d E D C : ℝ}

omit [Fintype H] [AddCommGroup H] [DecidableEq H] in
theorem potential_upper (hd : 0 < d) (T : Finset H) (r : H → Fin m) :
    potential (d/m) 0 T r ≤ (1+d)^3 := by
  have hh : 0 ≤ d/m := by positivity
  have ht : topRank T r < m :=
    (Finset.sup_lt_iff (show ⊥ < m from NeZero.pos _)).mpr (fun _ _ => Fin.isLt _)
  have hw : weight (d/m) m = 1+d := by
    unfold weight
    rw [div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne m)]
  have he : 1 ≤ ∏ y ∈ T, weight (d/m) (r y).val :=
    by
      have hl := prod_le_prod₀ (s := T) (f := fun _ => (1:ℝ)) (g := fun y => weight (d/m) (r y).val)
        (fun _ _ => by norm_num) (fun _ _ => le_add_of_nonneg_right (by positivity))
      simpa using hl
  refine (div_le_self (pow_nonneg (weight_pos hh _).le _) he).trans ?_
  exact pow_le_pow_left₀ (weight_pos hh _).le ((weight_mono hh ht.le).trans_eq hw) 3

omit [NeZero m] in
theorem outside_ready {T P : Finset H} (env r : H → Fin m) (h : Ready T P env)
    (hs : safeMask s T P = true) (hr : ∀ y ∉ slots s T P, r y = env y) :
    Ready T P r := by
  simp only [safeMask,decide_eq_true_eq] at hs
  have h₁ : ∀ y ∈ T, r y = env y := fun y hy => hr y fun h => (hs.2.2 y h).1 hy
  have h₂ : ∀ y ∈ P, r y = env y := fun y hy => hr y fun h => (hs.2.2 y h).2 hy
  rcases h with he|he
  · exact .inl he
  right
  intro x hx
  obtain ⟨y,hy,hl⟩ := he _ hx
  exact ⟨y,hy,by rwa [h₁ _ hx,h₂ _ hy]⟩

namespace PathHost
variable (B : PathHost s m d E D C)

include B in
theorem split_cost {T P : Finset H} (r : H → Fin m) (k : ℕ) (hr : Ready T P r)
    (hs : safeMask s T P = true) :
    let F := arm s d C m k
    let S := rows s T P
    (∀ y, (expansion s m k T r).visits y ≤ ∑ e ∈ S, F e y) ∧
    (expansion s m k T r).collision ≤
      cascade (childMass (idealMessage m s) r)
        (fun e => (ReadBill.tests s k e.2 (insert e.1 e.2) r).collision)
        (agenda s r T) + ∑ e ∈ S, forkTerm S F e := by
  classical
  intro F S
  let b := fun e : Event H => ReadBill.tests s k e.2 (insert e.1 e.2) r
  let q := childMass (idealMessage m s) r
  let es := agenda s r T
  have hn := agenda_nodup s T r
  have hs' : es.toFinset ⊆ S := by
    unfold es S
    rw [active_rows s T P r hr]
    exact filter_subset _ _
  have hq : ∀ e ∈ es, 0 ≤ q e ∧ q e ≤ 1 := fun e _ =>
    unit_product e.2 _ (fun _ _ => (tree_valid (m := m) s _ (ideal_rows s)).bounds _ _ _)
  have hf : ∀ e y, 0 ≤ F e y := fun _ _ =>
    mul_nonneg (pow_nonneg (by linarith [B.positive]) 3)
      (pathSum_nonneg s B.positive C _ _ _ _ _)
  have hb : ∀ e ∈ es, ∀ y, 0 ≤ (b e).visits y ∧ (b e).visits y ≤ F e y := by
    intro e he y
    have hact := ((mem_agenda s r T e).mp he).2
    have he' := hs' (List.mem_toFinset.mpr he)
    simp only [safeMask,decide_eq_true_eq] at hs
    obtain ⟨_,_,_,hsub,hcard⟩ := ideal_member s _ (row_ideal hs.1 _ he').2
    have ha : e.2 ⊆ available s := fun _ hy => (mem_filter.mp (hsub hy)).1
    have hu := B.request_bound (some y) k e.2 (insert e.1 e.2) r ha (by omega)
      (.inr fun z hz => ⟨e.1,mem_insert_self _ _,hact z hz⟩)
    exact ⟨(ClockRead.visits_nonneg _ y).trans ((ReadBill.tests_covers s _ _ r k).visit y),
      hu.trans (mul_le_mul_of_nonneg_right (potential_upper B.positive e.2 r)
        (pathSum_nonneg s B.positive _ _ _ _ _ _))⟩
  refine ⟨?_,agenda_collision S b q es F hn hs' hq hf hb⟩
  intro y
  exact (agenda_visit_sum b q es F hn hq hb y).2.trans
    (sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => hf _ _))

include B in
theorem collision_bound (k : ℕ) (T P : Finset H) (env : H → Fin m)
    (ht : T ⊆ available s) (hn : T.card ≤ 2) (hr : Ready T P env) :
    (ReadBill.tests s k T P env).collision ≤ potential (d/m) 0 T env * pairSum s d C m k T P := by
  have hh : 0 ≤ d/m := div_nonneg B.positive.le (by positivity)
  induction k generalizing T P env with
  | zero => simp [ReadBill.tests,ReadBill.stop,pairSum]
  | succ k ih =>
    rw [ReadBill.tests,pairSum]
    split
    case isFalse => simp [ReadBill.stop]
    rename_i hs
    let F := arm s d C m k
    let S := rows s T P
    let X := slots s T P
    have hm := hs
    simp only [safeMask,decide_eq_true_eq] at hm
    have hload := load_collision (expansion s m k T) X env
      (fun y => ∑ e ∈ S, F e y) hm.2.1
      (fun r h => (B.split_cost r k (outside_ready env r hr hs h) hs).1)
    refine hload.trans ?_
    have hj : ∀ r, (∀ y ∉ X, r y = env y) → (expansion s m k T r).collision ≤
        cascade (childMass (idealMessage m s) r)
          (fun e => (ReadBill.tests s k e.2 (insert e.1 e.2) r).collision) (agenda s r T)
          + ∑ e ∈ S, forkTerm S F e :=
      fun r h => (B.split_cost r k (outside_ready env r hr hs h) hs).2
    refine (add_le_add_left (batch_mono _ _ _ _ hj) _).trans ?_
    rw [batch_add_const,mul_add]
    have hf : ∀ e y, 0 ≤ F e y := fun _ _ =>
      mul_nonneg (pow_nonneg (by linarith [B.positive]) 3)
        (pathSum_nonneg s B.positive C _ _ _ _ _)
    have hp : 0 ≤ junction s d C m k T P := add_nonneg
      (sum_nonneg (fun _ _ => fork_nonneg S F hf _))
      (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hf _ _)))
    rw [add_assoc,add_comm]
    apply add_le_add (le_mul_of_one_le_left hp (potential_unit hh 0 T env hn))
    refine B.weighted_cascade ht hn env hr hs
      (fun e r => (ReadBill.tests s k e.2 (insert e.1 e.2) r).collision) _
      (fun e _ => pairSum_nonneg _ B.positive _ _ _ _ _) ?_
    intro e he r h
    obtain ⟨_,_,_,hsub,hcard⟩ := ideal_member s _ (row_ideal hm.1 _ he).2
    have hav : e.2 ⊆ available s := by
      classical
      exact fun _ hy => (mem_filter.mp (hsub hy)).1
    exact ih e.2 (insert e.1 e.2) r hav (by omega)
      (.inr fun y hy => ⟨e.1,mem_insert_self _ _,h y hy⟩)

end PathHost
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] [Fintype H] [AddCommGroup H] {m : ℕ} [NeZero m]

def graphCharge (d C : ℝ) (m k : ℕ) (s : Finset H) (x : H) :=
  (1+d)^3*(pathSum s d C m none k {x} ∅ +
    pairSum s d C m k {x} ∅ + pathSum s d C m (some x) k {x} ∅)

omit [DecidableEq H] [Fintype H] [AddCommGroup H] in
theorem uniform_bound (f : Fin m → ℝ) (z : ℝ) (h : ∀ u, f u ≤ z) :
    (∑ u, f u)/(Fintype.card (Fin m) : ℝ) ≤ z := by
  have hc : 0 < (Fintype.card (Fin m) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc,mul_comm _ (Fintype.card (Fin m) : ℝ)]
  simpa using sum_le_sum (s := univ) (fun u _ => h u)

theorem PathHost.graph_charge {s : Finset H} {d E D C : ℝ} (B : PathHost s m d E D C)
    (k : ℕ) (x : H) (hx : x ∈ available s) :
    (ReadBill.root m k s x).mask ≤ graphCharge d C m k s x ∧
      (ReadBill.root m k s x).collision ≤ graphCharge d C m k s x := by
  let r := fun u : Fin m => ReadBill.tests s k {x} ∅ (fun _ => u)
  have hs : ({x} : Finset H) ⊆ available s := singleton_subset_iff.mpr hx
  have ht : ∀ t : Option H, (∑ u, request t (r u)) / (Fintype.card (Fin m) : ℝ) ≤
      (1+d)^3 * pathSum s d C m t k {x} ∅ := by
    intro t
    apply uniform_bound
    intro u
    exact (B.request_bound t k {x} ∅ (fun _ => u) hs (by simp) (.inl rfl)).trans
      (mul_le_mul_of_nonneg_right (potential_upper B.positive _ _)
        (pathSum_nonneg s B.positive _ _ _ _ _ _))
  have hc : (∑ u, (r u).collision) / (Fintype.card (Fin m) : ℝ) ≤
      (1+d)^3 * pairSum s d C m k {x} ∅ := by
    apply uniform_bound
    intro u
    exact (B.collision_bound k {x} ∅ (fun _ => u) hs (by simp) (.inl rfl)).trans
      (mul_le_mul_of_nonneg_right (potential_upper B.positive _ _)
        (pairSum_nonneg s B.positive _ _ _ _ _))
  have hn : 0 ≤ (1+d)^3 := pow_nonneg (by linarith [B.positive]) _
  have h₁ := mul_nonneg hn (pathSum_nonneg s B.positive C m none k {x} ∅)
  have h₂ := mul_nonneg hn (pairSum_nonneg s B.positive C m k {x} ∅)
  have h₃ := mul_nonneg hn (pathSum_nonneg s B.positive C m (some x) k {x} ∅)
  unfold graphCharge
  constructor
  · exact (ht none).trans (by linarith)
  · exact (add_le_add hc (ht (some x))).trans (by linarith)

theorem static_readRate (m k j : ℕ) (guard : ℕ → Finset H → Prop)
    (d : ℝ) (C : Finset H → ℝ) (f : ReadBill H → ℝ)
    (h : ∀ s, guard j s → ∀ x ∈ available s, f (ReadBill.root m k s x) ≤ graphCharge d (C s) m k s x) :
    readRate m k guard j f ≤
      restricted guard (badRate (fun s => graphCharge d (C s) m k s)) j 0 ∅ := by
  apply restricted_last
  intro s hs
  rw [zero_add] at hs
  exact div_le_div_of_nonneg_right (sum_le_sum (h s hs)) (by positivity)

end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section

theorem bennett_of_weighted_patterns
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ) (C : ∀ k, Finset (Residues k) → ℝ)
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in Filter.atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hbad : Filter.Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅)
      Filter.atTop (nhds 0))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      4 ≤ Real.log (1+d k) ∧
      ∃ (ρ Z : ℝ) (B : SpectralHost t (d k) ρ Z),
        d k / M k * Real.exp 2 * 2 ≤ 1 ∧ scalarGrid ρ (d k / M k) (M k) ≤ Z ∧
        (((ordinarySet t).card : ℝ)^B.p⁻¹+1) *
          (B.ε * Real.exp ((3*Real.exp (2+B.radius)*B.κ)*Z)) ≤ 1 ∧
        C k t = 2*Real.exp (2+B.radius) ∧
        ∃ a : ℕ, 8*(2*Real.exp (2+B.radius))^2*(B.E+B.D*beta (d k) (M k)) ≤ ((a:ℝ)+1)*d k ∧
          (1/2:ℝ)^(depth k) * (1+d k)^(a+2) ≤ 1/(16*d k))
    (hl : ∀ᶠ k in Filter.atTop, 0 < d k ∧
      restricted (trackingGuard r g k)
        (badRate (fun s => graphCharge (d k) (C k s) (M k) (depth k) s))
        (cutoff r k) 0 ∅ ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_collisions r p d g depth M hr hsmall hscale hsize hbad ?_ ?_
  · filter_upwards [hc] with k hk
    intro t ht
    obtain ⟨hlegal,hq,hlog,ρ,Z,B,hmesh,hZ,hε,_,hdepth⟩ := hk t ht
    exact ⟨hlegal,hq,hlog,ρ,Z,B,hmesh,hZ,hε,hdepth⟩
  filter_upwards [hc,hl,hsize] with k hk hs hm
  have hpos : 0 < Fintype.card (Residues k) := Fintype.card_pos
  have : NeZero (M k) := ⟨by
    intro he
    rw [he,Nat.cast_zero] at hm
    exact (not_lt.mpr hm) (by positivity)⟩
  have h : ∀ t, trackingGuard r g k (cutoff r k) t → ∀ x ∈ available t,
      (ReadBill.root (M k) (depth k) t x).mask ≤ graphCharge (d k) (C k t) (M k) (depth k) t x ∧
      (ReadBill.root (M k) (depth k) t x).collision ≤ graphCharge (d k) (C k t) (M k) (depth k) t x := by
    intro t ht x hx
    obtain ⟨_,_,_,ρ,Z,B,hmesh,hZ,hε,hC,_⟩ := hk t ht
    rw [hC]
    exact (B.path_host hmesh hZ hε).graph_charge (depth k) x hx
  exact ⟨(static_readRate _ _ _ _ _ _ _ (fun s ht x hx => (h s ht x hx).1)).trans hs.2,hs.1,
    (static_readRate _ _ _ _ _ _ _ (fun s ht x hx => (h s ht x hx).2)).trans hs.2⟩

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected

def exponent (r : ℕ) (b τ τend ν : ℝ) : ℝ := r*ν + b*τ + (3*(r:ℝ)-b)*τend

def value (n r : ℕ) (b τ τend ν : ℝ) := (n:ℝ)^r * exp (exponent r b τ τend ν)

def bonus (n r : ℕ) (b τ τend ν : ℝ) :=
  (n:ℝ)^(r-1) * exp (exponent r b τ τend ν - 3*τ - ν)

theorem bonus_bound {r n : ℕ} {b b' τ τend ν : ℝ} (hr : 0 < r)
    (ht : τ ≤ τend) (hb : b ≤ b' + 3) :
    value n (r-1) b' τ τend ν ≤ bonus n r b τ τend ν := by
  unfold value bonus
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  unfold exponent
  rw [Nat.cast_sub hr,Nat.cast_one]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ht)]

theorem schedule_power (n r : ℕ) :
    (n:ℝ)^r + r * (n:ℝ)^(r-1) ≤ ((n:ℝ)+1)^r := by
  by_cases hn : n = 0
  · subst n
    match r with
    | 0 => norm_num
    | 1 => norm_num
    | r+2 => simp
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h := mul_le_mul_of_nonneg_right
    (one_add_mul_le_pow (show -2 ≤ 1/(n:ℝ) by linarith [one_div_pos.mpr hp]) r)
    (pow_nonneg hp.le r)
  rw [← mul_pow,add_mul _ _ (n:ℝ),one_mul,div_mul_cancel₀ _ hp.ne'] at h
  cases r with
  | zero => simp
  | succ r =>
    rw [add_mul,one_mul,pow_succ (n:ℝ)] at h
    have he : ((r+1:ℕ):ℝ)*(1/(n:ℝ))*((n:ℝ)^r*n) = ((r+1:ℕ):ℝ)*(n:ℝ)^r := by field_simp
    rw [he] at h
    simpa [pow_succ] using h

theorem scalar_step {n r : ℕ} {b τ τ' τend ν u v ε : ℝ}
    (hs : u ≤ exp (ε-b*(τ'-τ)))
    (hp : v * exp (b*(τ'-τ)-3*τ'-ν) ≤ exp ε) :
    u * value n r b τ' τend ν + r * v * bonus n r b τ' τend ν ≤
      exp ε * value (n+1) r b τ τend ν := by
  have h₁ : u * value n r b τ' τend ν ≤
      (n:ℝ)^r * (exp ε * exp (exponent r b τ τend ν)) := by
    unfold value
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans_eq ?_
    rw [← exp_add,← exp_add]
    unfold exponent
    congr 1
    ring
  have h₂ : r * v * bonus n r b τ' τend ν ≤
      (r:ℝ)*(n:ℝ)^(r-1) * (exp ε * exp (exponent r b τ τend ν)) := by
    have he : exponent r b τ' τend ν - 3*τ' - ν =
        (b*(τ'-τ)-3*τ'-ν) + exponent r b τ τend ν := by unfold exponent;ring
    rw [bonus,he,exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hp (exp_pos _).le) (by positivity))
    exact (by ring : _ = _).le
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_mul,value,Nat.cast_succ,mul_left_comm (exp ε)]
  exact mul_le_mul_of_nonneg_right (schedule_power n r) (by positivity)

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def pending (X Y s : Finset G) := X \ s ∪ Y

def viable (X Y Z s : Finset G) := pending X Y s ⊆ available s ∧ Disjoint s Z

def meets (X Y Z s : Finset G) := X ⊆ s ∧ Y ⊆ available s ∧ Disjoint s Z

open scoped Classical in
def pay (X Y Z : Finset G) (b : Finset G → ℝ) (n : ℕ) (τ τend ν : ℝ) (s : Finset G) :=
  if viable X Y Z s then value n (X \ s).card (b s) τ τend ν else 0

theorem pay_nonneg (X Y Z : Finset G) (b : Finset G → ℝ) (n : ℕ) (τ τend ν : ℝ) (s : Finset G) :
    0 ≤ pay X Y Z b n τ τend ν s := by
  unfold pay value
  split <;> positivity

theorem pay_end (X Y Z : Finset G) (b : Finset G → ℝ) (τend ν : ℝ) (s : Finset G) :
    indicator (meets X Y Z) s ≤ pay X Y Z b 0 τend τend ν s := by
  classical
  unfold indicator
  split
  next h =>
    have he : X \ s = ∅ := sdiff_eq_empty_iff_subset.mpr h.1
    have hv : viable X Y Z s := ⟨by simpa [pending,he] using h.2.1,h.2.2⟩
    simp [pay,hv,he,value,exponent]
  exact pay_nonneg _ _ _ _ _ _ _ _ _

theorem viable_pred {X Y Z s : Finset G} {x : G} (hx : x ∈ available s)
    (h : viable X Y Z (insert x s)) : viable X Y Z s := by
  refine ⟨?_,Disjoint.mono_left (subset_insert x s) h.2⟩
  intro y hy
  by_cases he : y = x
  · exact he.symm ▸ hx
  apply available_anti (subset_insert x s)
  apply h.1
  simpa [pending,he] using hy

theorem choice_sum (X s : Finset G) (F : Finset G) (u v : ℝ) (g : Finset G → ℝ)
    (hq : available s ≠ ∅) (hp : F ⊆ available s) (ha : X \ s ⊆ available s)
    (h : ∀ x ∈ available s, g (insert x s) ≤
      u * indicator (fun t => F ⊆ available t) (insert x s) + if x ∈ X \ s then v else 0) :
    step s g ≤ (1 - (danger s F).card / ((available s).card : ℝ))*u +
      ((X \ s).card : ℝ) * (1 / ((available s).card : ℝ)) * v := by
  have he : (available s).filter (fun x => x ∈ X \ s) = X \ s := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun h => ha h))
  rw [← one_step_survival hq hp]
  simp only [step,hq,↓reduceIte]
  refine (div_le_div_of_nonneg_right (sum_le_sum h) (by positivity :
    0 ≤ ((available s).card : ℝ))).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,← sum_filter,he,sum_const,nsmul_eq_mul]
  ring

theorem pay_step (X Y Z : Finset G) (b : Finset G → ℝ) (s : Finset G)
    (n : ℕ) (τ τ' τend ν ε : ℝ) (ht : τ' ≤ τend)
    (hq : available s ≠ ∅)
    (hc : viable X Y Z s →
      (1 - (danger s (pending X Y s)).card / ((available s).card : ℝ)
          ≤ exp (ε-b s*(τ'-τ))) ∧
      ((1 / ((available s).card : ℝ))*exp (b s*(τ'-τ)-3*τ'-ν) ≤ exp ε) ∧
      ∀ x ∈ available s, viable X Y Z (insert x s) →
        (x ∈ X \ s → b s ≤ b (insert x s)+3) ∧ (x ∉ X \ s → b (insert x s) = b s)) :
    step s (pay X Y Z b n τ' τend ν) ≤ exp ε * pay X Y Z b (n+1) τ τend ν s := by
  classical
  by_cases hv : viable X Y Z s
  case neg =>
    have he : step s (pay X Y Z b n τ' τend ν) = step s (fun _ => 0) := by
      apply average_congr hq
      intro x hx
      simp [pay,show ¬ viable X Y Z (insert x s) from fun h => hv (viable_pred hx h)]
    rw [he,step_const]
    exact mul_nonneg (exp_pos _).le (pay_nonneg _ _ _ _ _ _ _ _ _)
  obtain ⟨hs,hp,hb⟩ := hc hv
  have ha : X \ s ⊆ available s := fun _ h => hv.1 (mem_union_left _ h)
  have he : pay X Y Z b (n+1) τ τend ν s = value (n+1) (X \ s).card (b s) τ τend ν := by
    simp [pay,hv]
  rw [he]
  refine le_trans ?_ (scalar_step hs hp)
  apply choice_sum X s (pending X Y s) _ _ _ hq hv.1 ha
  intro x hx
  by_cases h : viable X Y Z (insert x s)
  case neg =>
    simp only [pay,h,ite_false]
    apply add_nonneg
    · apply mul_nonneg
      · unfold value; positivity
      · unfold indicator;split <;> norm_num
    split
    · unfold bonus; positivity
    exact le_rfl
  obtain ⟨h1,h2⟩ := hb x hx h
  by_cases hx' : x ∈ X \ s
  · have hX : X \ insert x s = (X \ s).erase x := by
      ext y; simp;tauto
    have hcard := card_pos.mpr (show (X \ s).Nonempty from ⟨x,hx'⟩)
    simp only [pay,h,ite_true,hX,card_erase_of_mem hx',hx']
    exact (bonus_bound hcard ht (h1 hx')).trans (le_add_of_nonneg_left
      (mul_nonneg (by unfold value;positivity) (by unfold indicator;split <;> norm_num)))
  · have hX : X \ insert x s = X \ s := by
      ext y
      by_cases he : y = x
      · subst y; simp [hx']
      simp [he]
    have hv' : pending X Y s ⊆ available (insert x s) := by simpa [pending,hX] using h.1
    simp [pay,h,h2 hx',hx',hX,indicator,hv']

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

structure Control (X Y Z : Finset G) (b : Finset G → ℝ)
    (guard : ℕ → Finset G → Prop) (τ err : ℕ → ℝ) (ν : ℝ) (j : ℕ) : Prop where
  mono : Monotone τ
  positive : ∀ i < j, ∀ s, guard i s → available s ≠ ∅
  hazard : ∀ i < j, ∀ s, guard i s → viable X Y Z s →
    b s*(τ (i+1)-τ i) - err i ≤ (danger s (pending X Y s)).card / ((available s).card : ℝ)
  price : ∀ i < j, ∀ s, guard i s → viable X Y Z s →
    b s*(τ (i+1)-τ i) - 3*τ (i+1) - ν ≤ log ((available s).card : ℝ) + err i
  drop : ∀ s, viable X Y Z s → ∀ x ∈ available s, viable X Y Z (insert x s) →
    (x ∈ X \ s → b s ≤ b (insert x s)+3) ∧ (x ∉ X \ s → b (insert x s) = b s)

variable {X Y Z : Finset G} {b : Finset G → ℝ}
variable {guard : ℕ → Finset G → Prop} {τ err : ℕ → ℝ} {ν : ℝ} {j : ℕ}

theorem Control.step_bound (c : Control X Y Z b guard τ err ν j)
    {i : ℕ} (hi : i < j) (s : Finset G) (hs : guard i s) (n : ℕ) :
    step s (pay X Y Z b n (τ (i+1)) (τ j) ν) ≤ exp (err i) * pay X Y Z b (n+1) (τ i) (τ j) ν s := by
  have hq := c.positive i hi s hs
  apply pay_step _ _ _ _ _ _ _ _ _ _ _ (c.mono hi) hq
  intro hv
  refine ⟨?_,?_,c.drop s hv⟩
  · linarith [c.hazard i hi s hs hv,add_one_le_exp (err i-b s*(τ (i+1)-τ i))]
  · have hp : 0 < ((available s).card : ℝ) := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hq)
    have he := exp_le_exp.mpr (c.price i hi s hs hv)
    rw [exp_add,exp_log hp] at he
    rw [one_div,inv_mul_le_iff₀ hp]
    exact he

theorem Control.interval (c : Control X Y Z b guard τ err ν j)
    (n i : ℕ) (he : i+n = j) (s : Finset G) :
    restricted guard (indicator (meets X Y Z)) n i s ≤
      exp (∑ t ∈ range n, err (i+t)) * pay X Y Z b n (τ i) (τ j) ν s := by
  induction n generalizing i s with
  | zero =>
    simp only [restricted,range_zero,sum_empty,exp_zero,one_mul]
    split
    · rw [Nat.add_zero] at he
      subst i
      exact pay_end _ _ _ _ _ _ _
    exact pay_nonneg _ _ _ _ _ _ _ _ _
  | succ n ih =>
    rw [restricted]
    split
    case isFalse => exact mul_nonneg (exp_pos _).le (pay_nonneg _ _ _ _ _ _ _ _ _)
    rename_i hs
    have hi : i < j := by omega
    have he' : i+1+n = j := by omega
    let z := exp (∑ t ∈ range n, err (i+1+t))
    have hz : 0 ≤ z := (exp_pos _).le
    refine (step_mono (c.positive _ hi _ hs)
      (g := fun t => z * pay X Y Z b n (τ (i+1)) (τ j) ν t)
      (fun x _ => ih _ he' (insert x s))).trans ?_
    rw [step_scale]
    refine (mul_le_mul_of_nonneg_left (c.step_bound hi s hs n) hz).trans_eq ?_
    rw [← mul_assoc]
    congr 1
    unfold z
    rw [← exp_add,sum_range_succ']
    simp [Nat.add_right_comm i 1,Nat.add_assoc,add_comm]

theorem Control.bound (c : Control X Y Z b guard τ err ν j) (h0 : τ 0 = 0) :
    restricted guard (indicator (meets X Y Z)) j 0 ∅ ≤
      (j:ℝ)^X.card * exp ((∑ i ∈ range j, err i) +
        X.card*ν + (3*(X.card:ℝ)-b ∅)*τ j) := by
  have h := c.interval j 0 (by simp) ∅
  apply h.trans
  unfold pay
  split
  · simp only [value,exponent,sdiff_empty,h0,mul_zero,add_zero,Nat.zero_add]
    rw [add_assoc (∑ i ∈ range j, err i),exp_add (∑ i ∈ range j, err i)]
    exact (by ring : _ = _).le
  rw [mul_zero]
  positivity

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def orbitWeight (L s : Finset G) (y : G) : ℝ :=
  if -y ∈ L then 2 else if -y ∈ s then 1 else 3

def orbitCoeff (X Y s : Finset G) :=
  ∑ y ∈ pending X Y s, orbitWeight (pending X Y s) s y

def covered (X Y Z : Finset G) : Prop := ∀ y ∈ X ∪ Y, -y ∈ X ∪ Y ∪ Z

omit [Fintype G] in
theorem weight_change (L s : Finset G) (x y : G) (hx : x ∈ L) :
    orbitWeight L s y ≤ orbitWeight (L.erase x) (insert x s) y + if y = -x then 1 else 0 := by
  by_cases hy : y = -x
  · subst y
    by_cases hs : x ∈ s <;> norm_num [orbitWeight,hx,hs]
  have hn : -y ≠ x := fun h => hy (by rw [← h,neg_neg])
  simp [orbitWeight,hn,hy]

omit [Fintype G] in
theorem weight_sum_drop (L s : Finset G) (x : G) (hx : x ∈ L) :
    (∑ y ∈ L, orbitWeight L s y) ≤
      (∑ y ∈ L.erase x, orbitWeight (L.erase x) (insert x s) y) + 3 := by
  rw [← add_sum_erase _ _ hx]
  have h := sum_le_sum (s := L.erase x) (fun y _ => weight_change L s x y hx)
  rw [sum_add_distrib,sum_ite_eq'] at h
  by_cases he : -x ∈ L
  · have hh : orbitWeight L s x = 2 := by simp [orbitWeight,he]
    split at h <;> linarith
  have hn : -x ∉ L.erase x := fun hm => he (mem_erase.mp hm).2
  simp only [hn,ite_false,add_zero] at h
  have hh : orbitWeight L s x ≤ 3 := by unfold orbitWeight;split_ifs <;> norm_num
  linarith

theorem orbit_drop {X Y Z s : Finset G} (hc : covered X Y Z) (x : G) (hx : x ∈ available s)
    (hv : viable X Y Z (insert x s)) :
    (x ∈ X \ s → orbitCoeff X Y s ≤ orbitCoeff X Y (insert x s) + 3) ∧
    (x ∉ X \ s → orbitCoeff X Y (insert x s) = orbitCoeff X Y s) := by
  have hx' := (mem_available.mp hx).1
  have hy : x ∉ Y := fun h => (mem_available.mp (hv.1 (mem_union_right _ h))).1 (mem_insert_self _ _)
  have hz : x ∉ Z := fun h => disjoint_left.mp hv.2 (mem_insert_self _ _) h
  constructor
  · intro ha
    have he : pending X Y (insert x s) = (pending X Y s).erase x := by
      ext y
      by_cases he : y = x
      · subst y; simp [pending,hy]
      simp [pending,he]
    unfold orbitCoeff
    rw [he]
    exact weight_sum_drop _ _ _ (mem_union_left _ ha)
  intro ha
  have hn : x ∉ X := fun h => ha (mem_sdiff.mpr ⟨h,hx'⟩)
  have he : pending X Y (insert x s) = pending X Y s := by
    ext y
    by_cases he : y = x
    · subst y; simp [pending,hn]
    simp [pending,he]
  unfold orbitCoeff
  rw [he]
  apply sum_congr rfl
  intro y hy'
  have hm : y ∈ X ∪ Y := by
    rcases mem_union.mp hy' with h | h
    · exact mem_union_left _ (mem_sdiff.mp h).1
    exact mem_union_right _ h
  have hne : -y ≠ x := by
    intro h
    have h' := hc y hm
    rw [h] at h'
    simp [hn,hy,hz] at h'
  simp [orbitWeight,hne]

omit [Fintype G] in
theorem initial_coeff (X Y : Finset G) :
    orbitCoeff X Y ∅ =
      3*((X ∪ Y).card:ℝ) - (((X ∪ Y).filter (fun x => -x ∈ X ∪ Y)).card:ℝ) := by
  let L := X ∪ Y
  have h : pending X Y ∅ = L := by simp [pending,L]
  rw [orbitCoeff,h]
  have he : ∀ x, orbitWeight L ∅ x = 3 - (if -x ∈ L then 1 else 0) := by
    intro x
    by_cases hx : -x ∈ L <;> norm_num [orbitWeight,hx]
  simp only [he,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  unfold L
  ring

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def missing (L : Finset G) := L.image Neg.neg \ L

omit [Fintype G] in
theorem mem_missing {L : Finset G} {x : G} : x ∈ missing L ↔ -x ∈ L ∧ x ∉ L := by
  rw [missing,mem_sdiff,mem_image]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hn⟩
    exact ⟨by simpa using hy,hn⟩
  rintro ⟨hy,hn⟩
  exact ⟨⟨-x,hy,neg_neg _⟩,hn⟩

omit [Fintype G] in
theorem complete {X Y R : Finset G} (hr : R ⊆ missing (X ∪ Y)) :
    covered (X ∪ R) Y (missing (X ∪ Y) \ R) := by
  intro y hy
  rw [union_right_comm] at hy
  rw [union_right_comm X R Y]
  rcases mem_union.mp hy with h | h
  · by_cases hn : -y ∈ X ∪ Y
    · exact mem_union_left _ (mem_union_left _ hn)
    have hm : -y ∈ missing (X ∪ Y) := mem_missing.mpr ⟨by simpa using h,hn⟩
    by_cases ha : -y ∈ R
    · exact mem_union_left _ (mem_union_right _ ha)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hm,ha⟩)
  exact mem_union_left _ (mem_union_left _ (mem_missing.mp (hr h)).1)

omit [Fintype G] in
theorem missing_disjoint {L R : Finset G} (hr : R ⊆ missing L) : Disjoint L R :=
  disjoint_left.mpr (fun _ h h' => (mem_missing.mp (hr h')).2 h)

omit [Fintype G] in
theorem matched_card {L R : Finset G} (hr : R ⊆ missing L) :
    ((L ∪ R).filter (fun x => -x ∈ L ∪ R)).card =
      (L.filter (fun x => -x ∈ L)).card + R.card + R.card := by
  have hd := missing_disjoint hr
  have hf : R.filter (fun x => -x ∈ L ∪ R) = R := filter_eq_self.mpr
    (fun _ h => mem_union_left _ (mem_missing.mp (hr h)).1)
  have he : L.filter (fun x => -x ∈ L ∪ R) =
      L.filter (fun x => -x ∈ L) ∪ R.image Neg.neg := by
    ext x
    simp only [mem_filter,mem_union,mem_image]
    constructor
    · rintro ⟨hx,h|h⟩
      · exact Or.inl ⟨hx,h⟩
      exact Or.inr ⟨_,h,neg_neg _⟩
    rintro (⟨hx,hy⟩ | ⟨y,hy,rfl⟩)
    · exact ⟨hx,.inl hy⟩
    exact ⟨(mem_missing.mp (hr hy)).1,.inr (by simpa using hy)⟩
  have hd' : Disjoint (L.filter (fun x => -x ∈ L)) (R.image Neg.neg) := by
    apply disjoint_left.mpr
    intro x hx hm
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    exact (mem_missing.mp (hr hy)).2 (by simpa using (mem_filter.mp hx).2)
  rw [filter_union,hf,card_union_of_disjoint (Disjoint.mono_left (filter_subset _ _) hd),
    he,card_union_of_disjoint hd',card_image_of_injective _ neg_injective]

omit [Fintype G] in
theorem extended_coeff {X Y R : Finset G} (hr : R ⊆ missing (X ∪ Y)) :
    orbitCoeff (X ∪ R) Y ∅ = orbitCoeff X Y ∅ + R.card := by
  rw [initial_coeff,initial_coeff,union_right_comm X R Y,matched_card hr,
    card_union_of_disjoint (missing_disjoint hr)]
  push_cast
  ring

theorem branch_union (X Y : Finset G) (s : Finset G) :
    indicator (fun t => X ⊆ t ∧ Y ⊆ available t) s ≤
      ∑ R ∈ (missing (X ∪ Y)).powerset,
        indicator (meets (X ∪ R) Y (missing (X ∪ Y) \ R)) s := by
  classical
  let U := missing (X ∪ Y)
  let R := U ∩ s
  have hR : R ∈ U.powerset := mem_powerset.mpr inter_subset_left
  refine le_trans ?_ (single_le_sum
    (f := fun W => indicator (meets (X ∪ W) Y (U \ W)) s)
      (fun W _ => by unfold indicator;split <;> norm_num) hR)
  unfold indicator
  split
  next h =>
    have hr : meets (X ∪ R) Y (U \ R) s := by
      refine ⟨union_subset h.1 inter_subset_right,h.2,disjoint_left.mpr ?_⟩
      intro x hx hy
      exact (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨(mem_sdiff.mp hy).1,hx⟩)
    simp [hr]
  split <;> norm_num

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def table (X Y : Finset G) (j : ℕ) (τ ν ε : ℝ) :=
  (j:ℝ)^X.card * exp (ε + X.card*ν + (3*(X.card:ℝ)-orbitCoeff X Y ∅)*τ)

omit [Fintype G] in
theorem table_branch {X Y R : Finset G} (hr : R ⊆ missing (X ∪ Y))
    (j : ℕ) (τ ν ε : ℝ) :
    table (X ∪ R) Y j τ ν ε =
      table X Y j τ ν ε * ((j:ℝ) * exp (ν+2*τ))^R.card := by
  have hd : Disjoint X R := Disjoint.mono_left subset_union_left (missing_disjoint hr)
  rw [table,table,extended_coeff hr,card_union_of_disjoint hd,pow_add,mul_pow,← exp_nat_mul]
  push_cast
  rw [mul_mul_mul_comm _ _ ((j:ℝ)^R.card),← exp_add]
  congr 2
  ring

omit [Fintype G] in
theorem table_sum (X Y : Finset G) (j : ℕ) (τ ν ε : ℝ) :
    (∑ R ∈ (missing (X ∪ Y)).powerset, table (X ∪ R) Y j τ ν ε) =
      table X Y j τ ν ε * (1+(j:ℝ)*exp (ν+2*τ))^(missing (X ∪ Y)).card := by
  rw [sum_congr rfl (fun R hr => table_branch (mem_powerset.mp hr) j τ ν ε),← mul_sum]
  congr 1
  simpa using (prod_one_add (f := fun _ : G => (j:ℝ)*exp (ν+2*τ)) (missing (X ∪ Y))).symm

structure Conditions (X Y : Finset G) (guard : ℕ → Finset G → Prop)
    (τ err : ℕ → ℝ) (ν : ℝ) (j : ℕ) : Prop where
  initial : τ 0 = 0
  mono : Monotone τ
  positive : ∀ i < j, ∀ s, guard i s → available s ≠ ∅
  localBounds : ∀ R ⊆ missing (X ∪ Y), ∀ i < j, ∀ s, guard i s →
    viable (X ∪ R) Y (missing (X ∪ Y) \ R) s →
    let b := orbitCoeff (X ∪ R) Y s
    b*(τ (i+1)-τ i) - err i ≤ (danger s (pending (X ∪ R) Y s)).card / ((available s).card : ℝ) ∧
    b*(τ (i+1)-τ i) - 3*τ (i+1) - ν ≤ log ((available s).card : ℝ) + err i

theorem orbit_table (X Y : Finset G) (guard : ℕ → Finset G → Prop)
    (τ err : ℕ → ℝ) (ν : ℝ) (j : ℕ) (h : Conditions X Y guard τ err ν j) :
    restricted guard (indicator (fun t => X ⊆ t ∧ Y ⊆ available t)) j 0 ∅ ≤
      table X Y j (τ j) ν (∑ i ∈ range j, err i) *
        (1+(j:ℝ)*exp (ν+2*τ j))^(missing (X ∪ Y)).card := by
  let U := missing (X ∪ Y)
  let F := fun R => indicator (meets (X ∪ R) Y (U \ R))
  apply (restricted_mono guard (branch_union X Y) j 0 ∅).trans
  rw [restricted_sum guard U.powerset F,← table_sum]
  apply sum_le_sum
  intro R hr
  have hR := mem_powerset.mp hr
  have hC : Control (X ∪ R) Y (U \ R) (orbitCoeff (X ∪ R) Y) guard τ err ν j :=
    ⟨h.mono,h.positive,fun i hi s hs hv => (h.localBounds _ hR i hi s hs hv).1,
      fun i hi s hs hv => (h.localBounds _ hR i hi s hs hv).2,
      fun _ _ x hx hv => orbit_drop (complete hR) x hx hv⟩
  exact hC.bound h.initial

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def coeff (L s : Finset G) := ∑ y ∈ L, orbitWeight L s y

omit [Fintype G] in
theorem coeff_le (L s : Finset G) : coeff L s ≤ 3*(L.card:ℝ) := by
  have he : ∀ y ∈ L, orbitWeight L s y ≤ 3 := by
    intro y _
    unfold orbitWeight
    split_ifs <;> norm_num
  simpa [coeff,mul_comm] using sum_le_sum he

structure OrbitGuard (guard : ℕ → Finset G → Prop)
    (τ err : ℕ → ℝ) (Nlog δ jump : ℝ) (h j : ℕ) : Prop where
  initial : τ 0 = 0
  mono : Monotone τ
  positive : ∀ i < j, ∀ s, guard i s → available s ≠ ∅
  increments : ∀ i < j, τ (i+1)-τ i ≤ jump
  error : ∀ i < j, 0 ≤ err i
  size : ∀ i < j, ∀ s, guard i s → Nlog-3*τ i-δ ≤ log ((available s).card : ℝ)
  danger : ∀ i < j, ∀ s, guard i s → ∀ L ⊆ available s, L.card ≤ h →
    coeff L s*(τ (i+1)-τ i)-err i ≤
      (Response.SumFree.danger s L).card / ((available s).card : ℝ)

omit [Fintype G] in
theorem pending_card {X Y R : Finset G} (hr : R ⊆ missing (X ∪ Y)) (s : Finset G) :
    (pending (X ∪ R) Y s).card ≤ 2*(X ∪ Y).card := by
  have hs : pending (X ∪ R) Y s ⊆ (X ∪ Y) ∪ R := by
    rw [union_right_comm X Y R]
    exact union_subset_union (sdiff_subset) (by rfl)
  have hm : R.card ≤ (X ∪ Y).card :=
    (card_le_card (hr.trans sdiff_subset)).trans card_image_le
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by omega))

theorem OrbitGuard.probability {guard : ℕ → Finset G → Prop}
    {τ err : ℕ → ℝ} {Nlog δ jump : ℝ} {h j : ℕ}
    (hG : OrbitGuard guard τ err Nlog δ jump h j) (X Y : Finset G)
    (hxy : 2*(X ∪ Y).card ≤ h) :
    let ν := -Nlog + δ + 3*h*jump
    restricted guard (indicator (fun t => X ⊆ t ∧ Y ⊆ available t)) j 0 ∅ ≤
      table X Y j (τ j) ν (∑ i ∈ range j, err i) *
        (1+(j:ℝ)*exp (ν+2*τ j))^(missing (X ∪ Y)).card := by
  intro ν
  apply orbit_table
  refine ⟨hG.initial,hG.mono,hG.positive,?_⟩
  intro R hr i hi s hs hv b
  have hc := (pending_card hr s).trans hxy
  refine ⟨hG.danger i hi s hs _ hv.1 hc,?_⟩
  have hb : b ≤ 3*(h:ℝ) := (coeff_le _ _).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num))
  have hm := hG.mono (Nat.le_succ i)
  have ha := mul_le_mul hb (hG.increments i hi) (sub_nonneg.mpr hm) (by positivity)
  unfold ν
  linarith [hG.error i hi,hG.size i hi s hs]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem danger_union (s A B : Finset G) :
    danger s (A ∪ B) = danger s A ∪ danger s B := by
  classical
  ext x
  simp only [danger,mem_filter,mem_union]
  grind

open scoped Classical in
theorem danger_biUnion (s A : Finset G) :
    danger s A = A.biUnion (fun x => danger s {x}) := by
  ext x
  simp [danger]
  grind

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
theorem union_bound {α : Type} [DecidableEq α] (S : Finset G) (T : G → Finset α)
    (b : ℝ) (ht : ∀ x ∈ S, ((T x).card:ℝ) ≤ b) :
    ((S.biUnion T).card:ℝ) ≤ S.card*b := by
  have h := card_biUnion_le (s := S) (t := T)
  have hh : ((S.biUnion T).card:ℝ) ≤ ∑ x ∈ S, ((T x).card:ℝ) := by exact_mod_cast h
  exact hh.trans (by simpa using sum_le_sum ht)

theorem influence_overlap (s A B : Finset G) (b : ℝ)
    (h : ∀ x ∈ A, ∀ y ∈ B, ((danger s {x} ∩ danger s {y}).card:ℝ) ≤ b) :
    ((danger s A ∩ danger s B).card:ℝ) ≤ A.card*(B.card*b) := by
  rw [danger_biUnion s A,danger_biUnion s B]
  have he : ((A.biUnion fun x => danger s {x}) ∩ (B.biUnion fun y => danger s {y})) =
      A.biUnion (fun x => B.biUnion (fun y => danger s {x} ∩ danger s {y})) := by
    ext z
    simp only [mem_inter,mem_biUnion]
    grind
  rw [he]
  exact union_bound A _ _ (fun x hx => union_bound B _ _ (h x hx))

omit [Fintype G] in
theorem coeff_union (s A B : Finset G)
    (h : ∀ x ∈ A, ∀ y ∈ B, x ≠ y ∧ -x ≠ y) :
    coeff (A ∪ B) s = coeff A s + coeff B s := by
  have hd : Disjoint A B := disjoint_left.mpr (fun x hx hy => (h x hx x hy).1 rfl)
  unfold coeff
  rw [sum_union hd]
  congr 1
  · apply sum_congr rfl
    intro x hx
    have hn : -x ∉ B := fun hb => (h x hx _ hb).2 rfl
    simp [orbitWeight,hn]
  apply sum_congr rfl
  intro y hy
  have hn : -y ∉ A := fun ha => (h _ ha y hy).2 (neg_neg y)
  simp [orbitWeight,hn]

structure LocalRows (s : Finset G) (t a b : ℝ) : Prop where
  overlap_nonneg : 0 ≤ b
  singleton : ∀ x ∈ available s, coeff {x} s * t - a ≤ (danger s {x}).card
  opposite : ∀ x ∈ available s, -x ∈ available s → x ≠ -x →
    coeff {x,-x} s * t - 2*a ≤ (danger s {x,-x}).card
  overlap : ∀ x ∈ available s, ∀ y ∈ available s, x ≠ y → -x ≠ y →
    ((danger s {x} ∩ danger s {y}).card:ℝ) ≤ b

theorem LocalRows.aggregate {s : Finset G} {t a b : ℝ} (H : LocalRows s t a b)
    (L : Finset G) (hl : L ⊆ available s) :
    coeff L s * t - L.card*a - (L.card:ℝ)^2*b/2 ≤ (danger s L).card := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · subst L
      simp [coeff]
    let A := if -x ∈ L then ({x,-x} : Finset G) else {x}
    let B := L \ A
    have ha : A ⊆ L := by
      unfold A
      split
      next h => exact insert_subset hx (singleton_subset_iff.mpr h)
      exact singleton_subset_iff.mpr hx
    have hxA : x ∈ A := by unfold A;split <;> simp
    have hb : B ⊆ L := sdiff_subset
    have hne : B ⊂ L := ⟨hb,fun h => (mem_sdiff.mp (h hx)).2 hxA⟩
    have hu : A ∪ B = L := union_sdiff_of_subset ha
    have hc : ∀ u ∈ A, ∀ v ∈ B, u ≠ v ∧ -u ≠ v := by
      intro u hu v hv
      obtain ⟨hv',hvA⟩ := mem_sdiff.mp hv
      refine ⟨fun he => hvA (he ▸ hu),?_⟩
      intro he
      subst v
      unfold A at hu hvA
      by_cases h : -x ∈ L <;> simp [h] at hu hvA <;> grind
    have hA : coeff A s * t - A.card*a ≤ (danger s A).card := by
      unfold A
      split
      next hn =>
        by_cases h : x = -x
        · simpa [h.symm] using H.singleton x (hl hx)
        simpa [h] using H.opposite x (hl hx) (hl hn) h
      simpa using H.singleton x (hl hx)
    have hB := ih B hne (hb.trans hl)
    have hI := influence_overlap s A B b (fun u hu v hv =>
      H.overlap u (hl (ha hu)) v (hl (hb hv)) (hc u hu v hv).1 (hc u hu v hv).2)
    have hcard : (L.card:ℝ) = A.card + (B.card:ℝ) := by
      have he : Disjoint A B := disjoint_left.mpr (fun y hy h => (mem_sdiff.mp h).2 hy)
      exact_mod_cast hu.symm ▸ card_union_of_disjoint he
    have hd : ((danger s L).card:ℝ) + ((danger s A ∩ danger s B).card:ℝ) =
        (danger s A).card + ((danger s B).card:ℝ) := by
      rw [← hu,danger_union]
      exact_mod_cast card_union_add_card_inter (danger s A) (danger s B)
    rw [hcard,← hu,coeff_union s A B hc,hu]
    nlinarith [mul_nonneg (sq_nonneg (A.card:ℝ)) H.overlap_nonneg]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {B : ℕ}

structure RepCap (s : Finset (ZMod N)) (B : ℕ) : Prop where
  plus : ∀ w : ZMod N, w ≠ 0 → representations (fun x => w-x) s ≤ B
  shift : ∀ w : ZMod N, w ≠ 0 → representations (fun x => x+w) s ≤ B

theorem RepCap.count {W : Finset (ZMod N)} (h : RepCap s B) (f : ZMod N → ZMod N)
    (hf : Function.Injective f) (h₁ : ∀ x ∈ W, f x ∈ s) (w : ZMod N) (hw : w ≠ 0)
    (h₂ : (∀ x ∈ W, f x+w ∈ s) ∨ (∀ x ∈ W, w-f x ∈ s)) : W.card ≤ B+2 := by
  have hc : W.card = (W.image f).card := (card_image_of_injective W hf).symm
  rw [hc]
  rcases h₂ with ht|ht
  · refine (card_le_card (t := s.filter (fun y => y ≠ y+w ∧ y+w ∈ s)) ?_).trans
      ((h.shift w hw).trans (by omega))
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨h₁ x hx,fun e => hw (by simpa using e.symm),ht x hx⟩
  let T := s.filter (fun y => y ≠ w-y ∧ w-y ∈ s)
  let D := univ.filter (fun y : ZMod N => 2*y = w)
  have hd : D.card ≤ 2 := by simpa [D] using congruence_count 2 (by decide) w
  have he : W.image f ⊆ T ∪ D := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases hh : f x = w-f x
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by rw [two_mul];exact (eq_sub_iff_add_eq.mp hh)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨h₁ _ hx,hh,ht _ hx⟩)
  exact (card_le_card he).trans ((card_union_le T D).trans (Nat.add_le_add (h.plus w hw) hd))

def plusRow (s : Finset (ZMod N)) (x : ZMod N) :=
  (available s).filter fun y => y-x ∈ s

def minusRow (s : Finset (ZMod N)) (x : ZMod N) :=
  (available s).filter fun y => x-y ∈ s

def band (s : Finset (ZMod N)) (x : ZMod N) := plusRow s x ∪ minusRow s x

theorem RepCap.pp (h : RepCap s B) {x y : ZMod N} (hne : x ≠ y) :
    (plusRow s x ∩ plusRow s y).card ≤ B+2 := by
  apply h.count (fun z => z-x) (fun _ _ hh => sub_left_inj.mp hh)
    (fun _ hz => (mem_filter.mp (mem_inter.mp hz).1).2) (x-y) (sub_ne_zero.mpr hne)
  left
  intro z hz
  rw [show z-x+(x-y) = z-y by ring]
  exact (mem_filter.mp (mem_inter.mp hz).2).2

theorem RepCap.mm (h : RepCap s B) {x y : ZMod N} (hne : x ≠ y) :
    (minusRow s x ∩ minusRow s y).card ≤ B+2 := by
  apply h.count (fun z => x-z) (fun _ _ hh => sub_right_inj.mp hh)
    (fun _ hz => (mem_filter.mp (mem_inter.mp hz).1).2) (y-x) (sub_ne_zero.mpr hne.symm)
  left
  intro z hz
  rw [show x-z+(y-x) = y-z by ring]
  exact (mem_filter.mp (mem_inter.mp hz).2).2

theorem RepCap.pm (h : RepCap s B) {x y : ZMod N} (hne : x ≠ y) :
    (plusRow s x ∩ minusRow s y).card ≤ B+2 := by
  apply h.count (fun z => z-x) (fun _ _ hh => sub_left_inj.mp hh)
    (fun _ hz => (mem_filter.mp (mem_inter.mp hz).1).2) (y-x) (sub_ne_zero.mpr hne.symm)
  right
  intro z hz
  rw [show y-x-(z-x) = y-z by ring]
  exact (mem_filter.mp (mem_inter.mp hz).2).2

theorem four_rows {α : Type} [DecidableEq α] (A B C D : Finset α) :
    ((A ∪ B) ∩ (C ∪ D)).card ≤
      (A ∩ C).card + (A ∩ D).card + ((B ∩ C).card + (B ∩ D).card) := by
  have he : ((A ∪ B) ∩ (C ∪ D)) = (A ∩ C ∪ A ∩ D) ∪ (B ∩ C ∪ B ∩ D) := by
    ext x
    simp only [mem_inter,mem_union]
    tauto
  rw [he]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))

theorem RepCap.bands (h : RepCap s B) {x y : ZMod N} (hne : x ≠ y) :
    (band s x ∩ band s y).card ≤ 4*(B+2) := by
  apply (four_rows _ _ _ _).trans
  rw [inter_comm (minusRow s x) (plusRow s y)]
  have := h.pp hne
  have := h.pm hne
  have := h.pm hne.symm
  have := h.mm hne
  omega

def translations (s : Finset (ZMod N)) (x : ZMod N) := band s x ∪ band s (-x)

theorem RepCap.translations_inter (h : RepCap s B) {x y : ZMod N} (hne : x ≠ y) (hn : -x ≠ y) :
    (translations s x ∩ translations s y).card ≤ 16*(B+2) := by
  apply (four_rows _ _ _ _).trans
  have := h.bands hne
  have := h.bands hn
  have := h.bands (show x ≠ -y from fun e => hn (by rw [e,neg_neg]))
  have := h.bands (show -x ≠ -y from fun e => hne (neg_inj.mp e))
  omega

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {B : ℕ}

def extras (s : Finset (ZMod N)) (x : ZMod N) :=
  insert x ((available s).filter (fun y => x+x=y ∨ y+y=x))

theorem extras_card (s : Finset (ZMod N)) (x : ZMod N) : (extras s x).card ≤ 4 := by
  apply (card_insert_le _ _).trans
  have := doubling_degree s x
  omega

theorem danger_subset (s : Finset (ZMod N)) (x : ZMod N) :
    danger s {x} ⊆ translations s x ∪ extras s x := by
  classical
  intro y hy
  obtain ⟨ha,u,hu,h⟩ := mem_filter.mp hy
  obtain rfl := mem_singleton.mp hu
  rcases h with h|h
  · exact mem_union_right _ (mem_insert.mpr (.inl h.symm))
  rcases h with h|h|h|h|h
  · exact mem_union_left _ (mem_union_right _
      (mem_union_left _ (mem_filter.mpr ⟨ha,by simpa using h⟩)))
  · exact mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)))
  · exact mem_union_left _ (mem_union_left _
      (mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)))
  · exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨ha,.inr h⟩))
  exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨ha,.inl h⟩))

theorem RepCap.danger_inter (h : RepCap s B) {x y : ZMod N} (hne : x ≠ y) (hn : -x ≠ y) :
    (danger s {x} ∩ danger s {y}).card ≤ 16*(B+2)+8 := by
  have he : danger s {x} ∩ danger s {y} ⊆
      (translations s x ∩ translations s y) ∪ (extras s x ∪ extras s y) := by
    intro z hz
    have hu := danger_subset s x (mem_inter.mp hz).1
    have hv := danger_subset s y (mem_inter.mp hz).2
    simp only [mem_union,mem_inter] at *
    tauto
  exact (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add (h.translations_inter hne hn)
      ((card_union_le _ _).trans (Nat.add_le_add (extras_card s x) (extras_card s y)))))

theorem band_lower (s : Finset (ZMod N)) (x : ZMod N) :
    band s x ∪ plusRow s (-x) ⊆ danger s {x} := by
  classical
  intro y hy
  simp only [band,plusRow,minusRow,mem_union,mem_filter,sub_neg_eq_add] at hy
  rcases hy with (⟨ha,h⟩|⟨ha,h⟩)|⟨ha,h⟩
  · exact mem_filter.mpr ⟨ha,x,mem_singleton_self _,.inr (.inr (.inl h))⟩
  · exact mem_filter.mpr ⟨ha,x,mem_singleton_self _,.inr (.inr (.inr (.inl h)))⟩
  exact mem_filter.mpr ⟨ha,x,mem_singleton_self _,.inr (.inl h)⟩

theorem pair_lower (s : Finset (ZMod N)) (x : ZMod N) :
    translations s x ⊆ danger s {x,-x} := by
  rw [show ({x,-x} : Finset (ZMod N)) = {x} ∪ {-x} by simp,danger_union]
  exact union_subset_union ((subset_union_left).trans (band_lower s x))
    ((subset_union_left).trans (band_lower s (-x)))

structure ArithmeticRows (s : Finset (ZMod N)) (t δ V : ℝ) : Prop where
  error : 0 ≤ δ
  pairs : 0 ≤ V
  reverse : ∀ x ∈ available s, ((plusRow s x ∩ minusRow s x).card : ℝ) ≤ V
  singleton : ∀ x ∈ available s, x = -x →
    2*t-δ ≤ (plusRow s x).card + ((minusRow s x).card:ℝ)
  reflect : ∀ x ∈ available s, x ≠ -x → t-δ ≤ (minusRow s x).card
  shift : ∀ x ∈ available s, x ≠ -x → -x ∉ s →
    2*t-δ ≤ (plusRow s x).card + ((plusRow s (-x)).card:ℝ)

theorem ArithmeticRows.band_estimate {t δ V : ℝ} (h : ArithmeticRows s t δ V)
    {x : ZMod N} (hx : x ∈ available s) :
    ((plusRow s x).card:ℝ) + (minusRow s x).card - V ≤
      (Protected.band s x).card := by
  have he : ((Protected.band s x).card : ℝ) + (plusRow s x ∩ minusRow s x).card =
      (plusRow s x).card + ((minusRow s x).card:ℝ) := by
    exact_mod_cast card_union_add_card_inter _ _
  linarith [h.reverse _ hx]

theorem ArithmeticRows.local_rows {t δ V : ℝ} (h : ArithmeticRows s t δ V) (hb : RepCap s B) :
    LocalRows s t (2*δ+V+4*((B:ℝ)+2)) (16*((B:ℝ)+2)+8) := by
  have hd := h.error
  have hv := h.pairs
  refine ⟨by positivity,?_,?_,?_⟩
  · intro x hx
    have hl : ((band s x ∪ plusRow s (-x)).card:ℝ) ≤ (danger s {x}).card :=
      by exact_mod_cast card_le_card (band_lower s x)
    have hl' : ((band s x).card:ℝ) ≤ (band s x ∪ plusRow s (-x)).card :=
      by exact_mod_cast card_le_card (subset_union_left : band s x ⊆ band s x ∪ plusRow s (-x))
    have hf := h.band_estimate hx
    by_cases he : x = -x
    · have hc : coeff {x} s = 2 := by simp [coeff,orbitWeight,he.symm]
      rw [hc]
      linarith [h.singleton _ hx he]
    have ht := h.reflect _ hx he
    by_cases hs : -x ∈ s
    · have hc : coeff {x} s = 1 := by simp [coeff,orbitWeight,hs,Ne.symm he]
      have hm : ((minusRow s x).card:ℝ) ≤ (band s x).card :=
        by exact_mod_cast card_le_card (subset_union_right : minusRow s x ⊆ band s x)
      rw [hc]
      linarith
    have hc : coeff {x} s = 3 := by simp [coeff,orbitWeight,hs,Ne.symm he]
    have hi : ((band s x ∩ plusRow s (-x)).card:ℝ) ≤ 4*((B:ℝ)+2) := by
      exact_mod_cast (card_le_card (inter_subset_inter (by rfl) subset_union_left)).trans (hb.bands he)
    have hu : ((band s x ∪ plusRow s (-x)).card:ℝ) + (band s x ∩ plusRow s (-x)).card =
        (band s x).card + ((plusRow s (-x)).card:ℝ) := by exact_mod_cast card_union_add_card_inter _ _
    rw [hc]
    linarith [h.shift x hx he hs]
  · intro x hx hn he
    have hc : coeff {x,-x} s = 4 := by
      simp [coeff,orbitWeight,he]
      norm_num
    have hi : ((band s x ∩ band s (-x)).card:ℝ) ≤ 4*((B:ℝ)+2) := by exact_mod_cast hb.bands he
    have hu : ((translations s x).card:ℝ) + (band s x ∩ band s (-x)).card =
        (band s x).card + ((band s (-x)).card:ℝ) := by exact_mod_cast card_union_add_card_inter _ _
    have hl : ((translations s x).card:ℝ) ≤ (danger s {x,-x}).card :=
      by exact_mod_cast card_le_card (pair_lower s x)
    rw [hc]
    linarith [h.band_estimate hx,h.band_estimate hn,h.reflect x hx he,h.reflect (-x) hn
      (by rw [neg_neg];exact he.symm),h.shift x hx he (mem_available.mp hn).1]
  · intro x _ y _ hx hy
    exact_mod_cast hb.danger_inter hx hy

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N]

theorem orbitGuard_of_rows (guard : ℕ → Finset (ZMod N) → Prop)
    (τ err : ℕ → ℝ) (Nlog δ jump : ℝ) (h j : ℕ)
    (h0 : τ 0 = 0) (hmono : Monotone τ)
    (hjump : ∀ i < j, τ (i+1)-τ i ≤ jump)
    (herr : ∀ i < j, 0 ≤ err i)
    (hG : ∀ i < j, ∀ s, guard i s →
      let q := ((available s).card:ℝ)
      available s ≠ ∅ ∧ Nlog-3*τ i-δ ≤ log q ∧
      ∃ (B : ℕ) (a V : ℝ), RepCap s B ∧
        ArithmeticRows s (q*(τ (i+1)-τ i)) a V ∧
        h*(2*a+V+4*((B:ℝ)+2)) + (h:ℝ)^2*(16*((B:ℝ)+2)+8)/2 ≤ q*err i) :
    OrbitGuard guard τ err Nlog δ jump h j := by
  refine ⟨h0,hmono,fun i hi s hs => (hG i hi s hs).1,hjump,herr,
    fun i hi s hs => (hG i hi s hs).2.1,?_⟩
  intro i hi s hs L hl hc
  obtain ⟨hq,_,B,a,V,hB,ha,hv⟩ := hG i hi s hs
  have hp : 0 < ((available s).card:ℝ) := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hq)
  have hrow := ha.local_rows hB
  have he := hrow.aggregate L hl
  have ht : (L.card:ℝ) ≤ h := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ 2*a+V+4*((B:ℝ)+2) by linarith [ha.error,ha.pairs])
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
    hrow.overlap_nonneg
  rw [le_div_iff₀ hp]
  linarith

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N]

def reflection (v : ZMod N) := (link v).filter (fun p => p.1+p.2=v)
def difference (v : ZMod N) := (link v).filter (fun p => p.1+v=p.2 ∨ p.2+v=p.1)

def crosses (row : Finset (ZMod N × ZMod N)) (s : Finset (ZMod N)) :=
  row.filter (fun p => p.1 ∈ s ∧ p.2 ∈ available s)

theorem d2_count (row : Finset (ZMod N × ZMod N)) (s : Finset (ZMod N)) :
    d2 row s = (crosses row s).card := by
  classical
  unfold d2
  have he : ∀ p : ZMod N × ZMod N, crossing p.1 p.2 s =
      if p.1 ∈ s ∧ p.2 ∈ available s then (1 : ℝ) else 0 := by
    intro p
    by_cases h : p.1 ∈ s ∧ p.2 ∈ available s <;> simp only [crossing,indicator,h,ite_false]
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one,crosses]

theorem reflection_count (v : ZMod N) (s : Finset (ZMod N)) :
    d2 (reflection v) s ≤ (minusRow s v).card := by
  rw [d2_count]
  suffices (crosses (reflection v) s).card ≤ (minusRow s v).card by exact_mod_cast this
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨x,y⟩ h
    obtain ⟨he,hx,hy⟩ := mem_filter.mp h
    have hxy : x+y=v := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨hy,by simpa [← hxy] using hx⟩
  · rintro ⟨x,y⟩ ha ⟨z,w⟩ hb he
    have h₁ : x+y=v := (mem_filter.mp (mem_filter.mp ha).1).2
    have h₂ : z+w=v := (mem_filter.mp (mem_filter.mp hb).1).2
    change y=w at he
    subst w
    exact Prod.ext (add_right_cancel (h₁.trans h₂.symm)) rfl

theorem diff_subset (v : ZMod N) (s : Finset (ZMod N)) :
    crosses (difference v) s ⊆
      (plusRow s v).image (fun y => (y-v,y)) ∪ (plusRow s (-v)).image (fun y => (y+v,y)) := by
  rintro ⟨x,y⟩ h
  obtain ⟨he,hx,hy⟩ := mem_filter.mp h
  have hh : x+v=y ∨ y+v=x := (mem_filter.mp he).2
  rcases hh with h'|h'
  · have heq : y-v=x := by rw [← h',add_sub_cancel_right]
    exact mem_union_left _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,by rwa [heq]⟩,Prod.ext heq rfl⟩)
  exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr
    ⟨hy,by rwa [sub_neg_eq_add,h']⟩,Prod.ext h' rfl⟩)

theorem difference_count (v : ZMod N) (s : Finset (ZMod N)) :
    d2 (difference v) s ≤ (plusRow s v).card + ((plusRow s (-v)).card:ℝ) := by
  rw [d2_count]
  exact_mod_cast (card_le_card (diff_subset v s)).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

theorem link_count (v : ZMod N) (s : Finset (ZMod N)) :
    d2 (link v) s ≤ d2 (difference v) s + d2 (reflection v) s := by
  classical
  have he : crosses (link v) s ⊆ crosses (difference v) s ∪ crosses (reflection v) s := by
    intro p hp
    obtain ⟨hl,hc⟩ := mem_filter.mp hp
    rcases (mem_filter.mp hl).2.2.2.2.2.2 with hf | hd
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hf⟩,hc⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hd⟩,hc⟩)
  rw [d2_count,d2_count,d2_count]
  exact_mod_cast (card_le_card he).trans (card_union_le _ _)

theorem singleton_count (v : ZMod N) (s : Finset (ZMod N)) (hv : v = -v) :
    d2 (link v) s ≤ (plusRow s v).card + ((minusRow s v).card:ℝ) := by
  have ha := diff_subset v s
  have he : (fun y : ZMod N => (y+v,y)) = (fun y => (y-v,y)) := by
    funext y
    rw [sub_eq_add_neg,← hv]
  rw [he,← hv,union_idempotent] at ha
  have hd : d2 (difference v) s ≤ (plusRow s v).card := by
    rw [d2_count]
    exact_mod_cast (card_le_card ha).trans card_image_le
  exact (link_count v s).trans (add_le_add hd (reflection_count _ _))

theorem arithmetic_of_links (s : Finset (ZMod N)) (t δ V : ℝ)
    (hd : 0 ≤ δ) (hv : 0 ≤ V)
    (hV : ∀ x ∈ available s, ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V)
    (hT : ∀ x ∈ available s, x = -x → 3*t-δ ≤ 3/2*d2 (link x) s)
    (hF : ∀ x ∈ available s, x ≠ -x → 3*t-δ ≤ 3*d2 (reflection x) s)
    (hD : ∀ x ∈ available s, x ≠ -x → -x ∉ s → 3*t-δ ≤ 3/2*d2 (difference x) s) :
    ArithmeticRows s t δ V := by
  refine ⟨hd,hv,hV,?_,?_,?_⟩
  · intro x hx h
    linarith [hT _ hx h,singleton_count x s h]
  · intro x hx h
    linarith [hF _ hx h,reflection_count x s]
  intro x hx h hs
  linarith [hD _ hx h hs,difference_count x s]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)}

def arith (s : Finset (ZMod N)) (x : ZMod N) := band s x ∪ plusRow s (-x)

def trimmed (s : Finset (ZMod N)) (x : ZMod N) := ((arith s x) ∩ ordinarySet s).erase x

theorem mem_arith {x y : ZMod N} :
    y ∈ arith s x ↔ y ∈ available s ∧ (x+y ∈ s ∨ x-y ∈ s ∨ y-x ∈ s) := by
  simp only [arith,band,plusRow,minusRow,mem_union,mem_filter,sub_neg_eq_add,add_comm y x]
  tauto

theorem graph_degree {x : ZMod N} (hx : x ∈ ordinarySet s) :
    graphDegree s x = (trimmed s x).card := by
  classical
  let f := fun y : ZMod N => (x,({y} : Finset (ZMod N)))
  have he : (idealHost s ∅ x).filter (fun e => e.2.card = 1) = (trimmed s x).image f := by
    ext e
    constructor
    · intro he
      obtain ⟨ha,h1⟩ := mem_filter.mp he
      obtain ⟨he',hx',_,hs,_⟩ := ideal_member s x ha
      obtain ⟨y,hy⟩ := card_eq_one.mp h1
      have hm : y ∈ e.2 := by simp [hy]
      have hv := hs hm
      have hb := (mem_filter.mp ha).2.2.2 y hy
      exact mem_image.mpr ⟨y,mem_erase.mpr ⟨fun eq => hx' (eq ▸ hm),
        mem_inter.mpr ⟨mem_arith.mpr ⟨(mem_filter.mp hv).1,hb⟩,hv⟩⟩,Prod.ext he'.symm hy.symm⟩
    · intro he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      obtain ⟨hne,h⟩ := mem_erase.mp hy
      obtain ⟨ha,ho⟩ := mem_inter.mp h
      obtain ⟨hq,hb⟩ := mem_arith.mp ha
      have hc : Conflict s x y := by unfold Conflict;tauto
      have hp : Candidate s x {y} := .inl ⟨y,hq,hne.symm,hc,rfl⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,(mem_filter.mp hx).2,?_,?_⟩,card_singleton _⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,hp⟩,insert_ne_empty _ _⟩
      · intro z hz
        obtain rfl := mem_singleton.mp hz
        exact (mem_filter.mp ho).2
      intro z hz
      obtain rfl := singleton_inj.mp hz
      exact hb
  have hi : Function.Injective f := fun _ _ h => singleton_inj.mp (congrArg Prod.snd h)
  rw [graphDegree,he,card_image_of_injective _ hi]

theorem trimmed_subset {x : ZMod N} (hx : x ∈ ordinarySet s) :
    trimmed s x ⊆ (crosses (link x) s).image Prod.snd := by
  classical
  intro y hy
  obtain ⟨hne,h⟩ := mem_erase.mp hy
  obtain ⟨hq,hb⟩ := mem_arith.mp (mem_inter.mp h).1
  have hx' := (mem_filter.mp hx).1
  obtain ⟨hn,hl⟩ := mem_available.mp hx'
  have hz := no_zero (legal_mono (subset_insert x s) hl)
  have hy0 : y ≠ 0 := fun he => no_zero (mem_available.mp hq).2 (by simp [he])
  have hw : ∃ a ∈ s, a+y=x ∨ a+x=y ∨ y+x=a := by
    rcases hb with h|h|h
    · exact ⟨_,h,.inr (.inr (add_comm _ _))⟩
    · exact ⟨_,h,.inl (sub_add_cancel _ _)⟩
    exact ⟨_,h,.inr (.inl (sub_add_cancel _ _))⟩
  obtain ⟨a,ha,hc⟩ := hw
  have hy' : a ≠ y := fun he => (mem_available.mp hq).1 (he ▸ ha)
  have hx'' : a ≠ x := fun he => hn (he ▸ ha)
  have ha0 : a ≠ 0 := fun he => hz (he ▸ ha)
  have hlink : (a,y) ∈ link x :=
    mem_filter.mpr ⟨mem_univ _,hy',ha0,hy0,hx'',hne,hc⟩
  exact mem_image.mpr ⟨(a,y),mem_filter.mpr ⟨hlink,ha,hq⟩,rfl⟩

theorem graph_upper {x : ZMod N} (hx : x ∈ ordinarySet s) :
    graphDegree s x ≤ d2 (link x) s := by
  rw [graph_degree hx,d2_count]
  exact_mod_cast (card_le_card (trimmed_subset hx)).trans card_image_le

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {B : ℕ}

theorem available_ne_zero {x : ZMod N} (h : x ∈ available s) : x ≠ 0 :=
  fun e => no_zero (mem_available.mp h).2 (by simp [e])

theorem RepCap.opposite_endpoints (h : RepCap s B) {x : ZMod N} (hx : x ≠ 0) :
    ((arith s x).filter (fun y => -y ∈ s)).card ≤ 3*(B+2) := by
  let T := (arith s x).filter (fun y => -y ∈ s)
  let A := T.filter (fun y => x+y ∈ s)
  let C := T.filter (fun y => x-y ∈ s)
  let D := T.filter (fun y => y-x ∈ s)
  have ha : A.card ≤ B+2 := by
    apply h.count Neg.neg neg_injective (fun y hy => (mem_filter.mp (mem_filter.mp hy).1).2) x hx
    right
    intro y hy
    simpa using (mem_filter.mp hy).2
  have hc : C.card ≤ B+2 := by
    apply h.count Neg.neg neg_injective (fun y hy => (mem_filter.mp (mem_filter.mp hy).1).2) x hx
    left
    intro y hy
    rw [show -y+x=x-y by ring]
    exact (mem_filter.mp hy).2
  have hd : D.card ≤ B+2 := by
    apply h.count Neg.neg neg_injective (fun y hy => (mem_filter.mp (mem_filter.mp hy).1).2)
      (-x) (neg_ne_zero.mpr hx)
    right
    intro y hy
    rw [show -x- -y=y-x by ring]
    exact (mem_filter.mp hy).2
  have he : T ⊆ A ∪ C ∪ D := by
    intro y hy
    rcases (mem_arith.mp (mem_filter.mp hy).1).2 with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,h⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)
  exact (card_le_card he).trans ((card_union_le _ _).trans (by have := card_union_le A C;omega))

theorem RepCap.trim_loss (h : RepCap s B) {x : ZMod N} (hx : x ∈ ordinarySet s) :
    ((arith s x).card:ℝ) ≤ graphDegree s x + 3*((B:ℝ)+2)+3 := by
  classical
  let D := univ.filter (fun y : ZMod N => (2:ZMod N)*y=0)
  let R := (arith s x).filter (fun y => -y ∈ s)
  have hd : D.card ≤ 2 := by simpa [D] using congruence_count 2 (by decide) (0 : ZMod N)
  have hr : R.card ≤ 3*(B+2) := h.opposite_endpoints (available_ne_zero (mem_filter.mp hx).1)
  have hs : arith s x ⊆ insert x (trimmed s x ∪ R ∪ D) := by
    intro y hy
    by_cases he : y = x
    · exact mem_insert.mpr (.inl he)
    apply mem_insert_of_mem
    by_cases hn : y = -y
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by
        rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hn⟩)
    by_cases hm : -y ∈ s
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,hm⟩))
    exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨he,mem_inter.mpr
      ⟨hy,mem_filter.mpr ⟨(mem_arith.mp hy).1,hn,hm⟩⟩⟩))
  have hq := (card_le_card hs).trans (card_insert_le _ _)
  have hu := card_union_le (trimmed s x ∪ R) D
  have hv := card_union_le (trimmed s x) R
  rw [graph_degree hx]
  exact_mod_cast (show (arith s x).card ≤ (trimmed s x).card+3*(B+2)+3 by omega)

theorem RepCap.arith_count (h : RepCap s B) {x : ZMod N} (hx : x ≠ -x) {V : ℝ}
    (hv : ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) :
    d2 (link x) s ≤ (arith s x).card + V + 4*((B:ℝ)+2) := by
  have hi : ((band s x ∩ plusRow s (-x)).card:ℝ) ≤ 4*((B:ℝ)+2) := by
    exact_mod_cast (card_le_card (inter_subset_inter (by rfl) subset_union_left)).trans (h.bands hx)
  have hu : ((arith s x).card:ℝ) + (band s x ∩ plusRow s (-x)).card =
      (band s x).card + ((plusRow s (-x)).card:ℝ) := by exact_mod_cast card_union_add_card_inter _ _
  have he : ((band s x).card:ℝ) + (plusRow s x ∩ minusRow s x).card =
      (plusRow s x).card + ((minusRow s x).card:ℝ) := by exact_mod_cast card_union_add_card_inter _ _
  linarith [link_count x s,reflection_count x s,difference_count x s]

theorem RepCap.graph_error (h : RepCap s B) {x : ZMod N} (hx : x ∈ ordinarySet s) {V : ℝ}
    (hv : ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) :
    |graphDegree s x - d2 (link x) s| ≤ V + 7*((B:ℝ)+2)+3 := by
  classical
  rw [abs_of_nonpos (sub_nonpos.mpr (graph_upper hx))]
  linarith [h.trim_loss hx,h.arith_count (mem_filter.mp hx).2.1 hv]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)}

def innerPairs (x : ZMod N) (Q : Finset (ZMod N)) :=
  (link x).filter (fun p => p.1 ∈ Q ∧ p.2 ∈ Q)

theorem d3_count (x : ZMod N) (s : Finset (ZMod N)) :
    twiceD3 (link x) s = (innerPairs x (available s)).card := by
  classical
  unfold twiceD3
  have he : ∀ p : ZMod N × ZMod N, inside p.1 p.2 s =
      if p.1 ∈ available s ∧ p.2 ∈ available s then (1 : ℝ) else 0 := by
    intro p
    by_cases h : p.1 ∈ available s ∧ p.2 ∈ available s <;> simp [inside,indicator,h]
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one,innerPairs]

theorem inner_fiber {x y : ZMod N} (hy : y ∈ ordinarySet s) :
    ((innerPairs x (ordinarySet s)).filter (fun p => p.1=y)).card =
      (thirdLabels s x y).card := by
  classical
  have he : ((innerPairs x (ordinarySet s)).filter (fun p => p.1=y)) =
      (thirdLabels s x y).image (fun z => (y,z)) := by
    ext p
    constructor
    · rintro h
      obtain ⟨z,w⟩ := p
      obtain ⟨h',heq⟩ := mem_filter.mp h
      change z=y at heq
      subst z
      obtain ⟨hl,_,hw⟩ := mem_filter.mp h'
      obtain ⟨_,h₁,_,_,h₂,h₃,h₄⟩ := mem_filter.mp hl
      refine mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,Ne.symm h₂,Ne.symm h₃,h₁,?_⟩,rfl⟩
      change y+w=x ∨ y+x=w ∨ w+x=y at h₄
      unfold Triple
      rw [add_comm x y,add_comm x w]
      tauto
    intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := mem_filter.mp hw
    have hy' := available_ne_zero (mem_filter.mp hy).1
    have hw' := available_ne_zero (mem_filter.mp h₁).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,h₄,hy',hw',h₂.symm,h₃.symm,?_⟩,hy,h₁⟩,rfl⟩
    change y+w=x ∨ y+x=w ∨ w+x=y
    unfold Triple at h₅
    rw [add_comm x y,add_comm x w] at h₅
    tauto
  rw [he,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]

theorem inner_total {x : ZMod N} (hx : x ∈ ordinarySet s) :
    ((innerPairs x (ordinarySet s)).card:ℝ) = 2*tripleDegree s x := by
  have h : ∀ p ∈ innerPairs x (ordinarySet s), p.1 ∈ ordinarySet s :=
    fun _ h => (mem_filter.mp h).2.1
  have hh := sum_fiberwise_of_maps_to (g := Prod.fst) h (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  rw [← hh,← incidence_sum]
  apply sum_congr rfl
  intro y hy
  rw [inner_fiber hy,incidence,triple_card hx hy]

theorem link_fiber (x y : ZMod N) :
    ((link x).filter (fun p => p.1=y)).card ≤ 3 := by
  classical
  have hs : ((link x).filter (fun p => p.1=y)) ⊆
      {(y,x-y),(y,y+x),(y,y-x)} := by
    rintro ⟨u,v⟩ h
    obtain ⟨h',he⟩ := mem_filter.mp h
    change u=y at he
    subst u
    have ha : y+v=x ∨ y+x=v ∨ v+x=y := (mem_filter.mp h').2.2.2.2.2.2
    rcases ha with h|h|h
    · exact mem_insert.mpr (.inl (Prod.ext rfl (by rw [← h,add_sub_cancel_left])))
    · exact mem_insert_of_mem (mem_insert.mpr (.inl (Prod.ext rfl h.symm)))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr
      (Prod.ext rfl (eq_sub_iff_add_eq.mpr h))))
  refine (card_le_card hs).trans ?_
  apply (card_insert_le _ _).trans
  have hh := card_insert_le (y,y+x) ({(y,y-x)} : Finset (ZMod N × ZMod N))
  simpa using Nat.add_le_add_right hh 1

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)}

def oppositePairs (x : ZMod N) (s : Finset (ZMod N)) :=
  (innerPairs x (available s)).filter (fun p => -p.1 ∈ s)

open scoped Classical in
def badFirst (x : ZMod N) (s : Finset (ZMod N)) :=
  (innerPairs x (available s)).filter (fun p => p.1 ∉ ordinarySet s)

theorem bad_first_count (x : ZMod N) (s : Finset (ZMod N)) :
    (badFirst x s).card ≤ (oppositePairs x s).card + 6 := by
  classical
  let D := univ.filter (fun y : ZMod N => (2:ZMod N)*y=0)
  let R := fun y => (link x).filter (fun p => p.1=y)
  have hd : D.card ≤ 2 := by simpa [D] using congruence_count 2 (by decide) (0 : ZMod N)
  have hr : (D.biUnion R).card ≤ 6 := by
    have h := sum_le_sum (s := D) (fun y _ => link_fiber x y)
    simp only [sum_const,smul_eq_mul] at h
    exact (card_biUnion_le.trans h).trans (by omega)
  have hs : badFirst x s ⊆ oppositePairs x s ∪ D.biUnion R := by
    intro p hp
    obtain ⟨h,ho⟩ := mem_filter.mp hp
    by_cases hn : -p.1 ∈ s
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hn⟩)
    obtain ⟨hl,hq,_⟩ := mem_filter.mp h
    have he : p.1 = -p.1 := by
      by_contra he
      exact ho (mem_filter.mpr ⟨hq,he,hn⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨p.1,
      mem_filter.mpr ⟨mem_univ _,by rw [two_mul];exact eq_neg_iff_add_eq_zero.mp he⟩,
      mem_filter.mpr ⟨hl,rfl⟩⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hr _))

theorem reverse_inside {x : ZMod N} {Q : Finset (ZMod N)} {p : ZMod N × ZMod N}
    (h : p ∈ innerPairs x Q) : p.swap ∈ innerPairs x Q := by
  classical
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp h
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := mem_filter.mp hl
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁.symm,h₃,h₂,h₅,h₄,?_⟩,hb,ha⟩
  simp only [Prod.fst_swap,Prod.snd_swap,add_comm p.2 p.1]
  tauto

theorem triple_error {x : ZMod N} (hx : x ∈ ordinarySet s) :
    |tripleDegree s x - twiceD3 (link x) s / 2| ≤ (oppositePairs x s).card + 6 := by
  classical
  have ha : innerPairs x (ordinarySet s) ⊆ innerPairs x (available s) := by
    intro p h
    obtain ⟨hl,h₁,h₂⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hl,(mem_filter.mp h₁).1,(mem_filter.mp h₂).1⟩
  have hb : innerPairs x (available s) ⊆ innerPairs x (ordinarySet s) ∪
      (badFirst x s ∪ (badFirst x s).image Prod.swap) := by
    intro p h
    by_cases h₁ : p.1 ∈ ordinarySet s
    · by_cases h₂ : p.2 ∈ ordinarySet s
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp h).1,h₁,h₂⟩)
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨p.swap,mem_filter.mpr ⟨reverse_inside h,h₂⟩,Prod.swap_swap _⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h,h₁⟩))
  have ht : ((innerPairs x (ordinarySet s)).card:ℝ) ≤ (innerPairs x (available s)).card :=
    by exact_mod_cast card_le_card ha
  have hu : ((innerPairs x (available s)).card:ℝ) ≤ (innerPairs x (ordinarySet s)).card +
      2*((oppositePairs x s).card+6 : ℝ) := by
    have hd := (card_le_card hb).trans (card_union_le _ _)
    have hq := card_union_le (badFirst x s) ((badFirst x s).image Prod.swap)
    have hm := card_image_le (s := badFirst x s) (f := Prod.swap)
    have hn := bad_first_count x s
    exact_mod_cast (show (innerPairs x (available s)).card ≤ (innerPairs x (ordinarySet s)).card +
      2*((oppositePairs x s).card+6) by omega)
  rw [d3_count,abs_le]
  constructor <;> linarith [inner_total hx]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {B : ℕ}

theorem host_degrees (h : RepCap s B) {d ρ η E D V K a b : ℝ} (hd : 0 < d)
    (hg : a + V + 7*((B:ℝ)+2)+3 ≤ d*η) (ht : b+K+6 ≤ d^2*η)
    (hE : d*(1+η) ≤ E) (hD : 2*d^2*(ρ+η) ≤ D)
    (v : ZMod N) (hv : v ∈ ordinarySet s)
    (hV : ((plusRow s v ∩ minusRow s v).card:ℝ) ≤ V)
    (hK : ((oppositePairs v s).card:ℝ) ≤ K)
    (h₂ : |d2 (link v) s - d| ≤ a)
    (h₃ : |twiceD3 (link v) s / 2 - d^2*ρ| ≤ b) :
    graphDegree s v ≤ E ∧ 2*tripleDegree s v ≤ D ∧
      |graphDegree s v/d - 1| ≤ η ∧ |tripleDegree s v/d^2 - ρ| ≤ η := by
  have h₄ := h.graph_error hv hV
  have h₅ := triple_error hv
  rw [abs_le] at h₂ h₃ h₄ h₅
  refine ⟨by linarith,by linarith,?_,?_⟩
  · rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ hd]; linarith
    rw [sub_le_iff_le_add,div_le_iff₀ hd]; linarith
  · rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity : 0 < d^2)]; linarith
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : 0 < d^2)]; linarith

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Matrix
noncomputable section
namespace Mixing
variable {I : Type} [Fintype I]

def energy (x : I → ℝ) := ∑ i, x i ^ 2

theorem energy_nonneg (x : I → ℝ) : 0 ≤ energy x := sum_nonneg (fun _ _ => sq_nonneg _)

theorem energy_zero {x : I → ℝ} (h : energy x = 0) : x = 0 := by
  funext i
  have he := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (mem_univ _)
  change x i = 0
  nlinarith

theorem doubling (M : Matrix I I ℝ) (hs : Mᵀ = M) (x : I → ℝ) :
    energy (M *ᵥ x) ^ 2 ≤ energy x * energy ((M*M) *ᵥ x) := by
  have he : energy (M *ᵥ x) = x ⬝ᵥ ((M*M) *ᵥ x) := by
    rw [← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,hs]
    simp [energy,dotProduct,sq]
  rw [he]
  exact sum_mul_sq_le_sq_mul_sq univ x _

theorem centered_row {x : I → ℝ} (hx : ∑ i, x i = 0) (M : Matrix I I ℝ) (i : I)
    (a : ℝ) (ha : 0 ≤ a) (hr : a ≤ ∑ j, M i j) :
    ((M *ᵥ x) i)^2 ≤
      ((∑ j, (M i j)^2) - a^2 / Fintype.card I) * energy x := by
  let n : ℝ := Fintype.card I
  have hp : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  let b := (∑ j, M i j)/n
  have he : (M *ᵥ x) i = ∑ j, (M i j-b)*x j := by
    simp [mulVec,dotProduct,sub_mul,sum_sub_distrib,← mul_sum,hx]
  have hh : (∑ j, (M i j-b)^2) = (∑ j, (M i j)^2) - (∑ j, M i j)^2/n := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,← sum_mul,
      ← mul_sum]
    change _ - 2 * _ * b + n*b^2 = _
    unfold b
    field_simp
    ring
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun j => M i j-b) x).trans ?_
  rw [hh]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hr 2) hp.le) _) (energy_nonneg _)

variable [DecidableEq I]

theorem power_rows (M : Matrix I I ℝ) (hn : ∀ i j, 0 ≤ M i j)
    {a : ℝ} (ha : 0 ≤ a) (hr : ∀ i, a ≤ ∑ j, M i j) (k : ℕ) (i : I) :
    a^k ≤ ∑ j, (M^k) i j := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ',pow_succ']
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum]
    refine (mul_le_mul_of_nonneg_right (hr i) (pow_nonneg ha k)).trans ?_
    rw [sum_mul]
    exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih j) (hn i j))

theorem trace_sum (M : Matrix I I ℝ) (hs : Mᵀ = M) (k : ℕ) :
    trace (M^(2*k)) = ∑ i, ∑ j, ((M^k) i j)^2 := by
  have hh : (M^k)ᵀ = M^k := by rw [transpose_pow,hs]
  have he : M^(2*k) = M^k*(M^k)ᵀ := by rw [hh,two_mul,pow_add]
  rw [he]
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,sq]

theorem power_centered [Nonempty I] (M : Matrix I I ℝ) (hs : Mᵀ = M)
    (hn : ∀ i j, 0 ≤ M i j) {a : ℝ} (ha : 0 ≤ a) (hr : ∀ i, a ≤ ∑ j, M i j)
    {x : I → ℝ} (hx : ∑ i, x i = 0) (k : ℕ) :
    energy ((M^k) *ᵥ x) ≤ (trace (M^(2*k)) - a^(2*k)) * energy x := by
  have hp : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine (sum_le_sum (s := univ) (fun i _ => centered_row hx (M^k) i (a^k)
    (pow_nonneg ha k) (power_rows M hn ha hr k i))).trans_eq ?_
  rw [← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hp,trace_sum M hs,
    ← pow_mul,mul_comm k 2]

end Mixing
end
end Response.SumFree

namespace Response.SumFree
open Finset Matrix
noncomputable section
namespace Mixing
variable {I : Type} [Fintype I] [DecidableEq I]

theorem log_convex (M : Matrix I I ℝ) (hs : Mᵀ=M) (x : I → ℝ) (k : ℕ) :
    energy (M^(k+1) *ᵥ x)^2 ≤ energy (M^k *ᵥ x)*energy (M^(k+2) *ᵥ x) := by
  have h := doubling M hs (M^k *ᵥ x)
  rw [mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,← pow_succ',← pow_succ'] at h
  exact h

theorem strict_step (M : Matrix I I ℝ) (hs : Mᵀ=M) {x : I → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h : b * energy x < energy (M *ᵥ x)) (k : ℕ) :
    b * energy (M^k *ᵥ x) < energy (M^(k+1) *ᵥ x) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hp : 0 < energy (M^(k+1) *ᵥ x) := (mul_nonneg hb (energy_nonneg _)).trans_lt ih
    have hc := log_convex M hs x k
    by_contra! hh
    have hu := mul_le_mul_of_nonneg_left hh (energy_nonneg (M^k *ᵥ x))
    nlinarith [mul_lt_mul_of_pos_right ih hp]

theorem strict_power (M : Matrix I I ℝ) (hs : Mᵀ=M) {x : I → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h : b * energy x < energy (M *ᵥ x)) (k : ℕ) :
    b^(k+1) * energy x < energy (M^(k+1) *ᵥ x) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ' b (k+1),mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih.le hb).trans_lt (strict_step M hs hb h (k+1))

theorem trace_contraction [Nonempty I] (M : Matrix I I ℝ) (hs : Mᵀ=M)
    (hn : ∀ i j, 0 ≤ M i j) {a : ℝ} (ha : 0 ≤ a) (hr : ∀ i, a ≤ ∑ j, M i j)
    {δ : ℝ} {k : ℕ} (hk : 0 < k)
    (h : trace (M^(2*k)) - a^(2*k) ≤ δ^(2*k))
    (x : I → ℝ) (hx : ∑ i, x i = 0) :
    energy (M *ᵥ x) ≤ δ^2 * energy x := by
  by_contra! hh
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he := strict_power M hs (sq_nonneg δ) hh k
  rw [← pow_mul] at he
  exact (not_lt.mpr ((power_centered M hs hn ha hr hx (k+1)).trans
    (mul_le_mul_of_nonneg_right h (energy_nonneg x)))) he

theorem trace_base [Nonempty I] (M : Matrix I I ℝ) (hs : Mᵀ=M)
    (hn : ∀ i j, 0 ≤ M i j) {a : ℝ} (ha : 0 ≤ a) (hr : ∀ i, a ≤ ∑ j, M i j)
    (k : ℕ) : a^(2*k) ≤ trace (M^(2*k)) := by
  have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : ∀ i : I, (a^k)^2 ≤ (∑ j, ((M^k) i j)^2)*(Fintype.card I : ℝ) := by
    intro i
    apply (pow_le_pow_left₀ (pow_nonneg ha k) (power_rows M hn ha hr k i) 2).trans
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun j => (M^k) i j) (fun _ => (1:ℝ))
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const,card_univ,nsmul_eq_mul,← sum_mul,← trace_sum M hs,← pow_mul,mul_comm k 2,
    mul_comm (Fintype.card I:ℝ)] at hh
  exact le_of_mul_le_mul_right hh hp

end Mixing
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Mixing
variable {H : Type} {A : Finset H}

theorem power_transfer {x y : H → ℝ} {p : ℕ} (hp : 1 ≤ p) {η : ℝ} (hη : 0 ≤ η)
    (h : (∑ i ∈ A, |y i|^p) ≤ η^p*(∑ i ∈ A, |x i|^p)) :
    lpSize A p y ≤ η * lpSize A p x := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  rw [← lpSize_scale A hp' x η hη]
  unfold lpSize
  simp only [rpow_natCast,abs_mul,abs_of_nonneg hη,mul_pow,← mul_sum]
  exact rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right h (by positivity)) (by positivity)

theorem block_power {x y : H → ℝ} {p : ℕ} {r L δ η : ℝ}
    (hr : 0 ≤ r) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hsmall : (2*L)^p * δ^2 ≤ η^(p+2))
    (hmin : ∀ i ∈ A, x i = 0 ∨ r ≤ |x i|)
    (hmax : ∀ i ∈ A, |y i| ≤ 2*L*r)
    (h : (∑ i ∈ A, (y i)^2) ≤ δ^2*(∑ i ∈ A, (x i)^2)) :
    lpSize A ((p+2:ℕ):ℝ) y ≤ η * lpSize A (p+2:ℕ) x := by
  apply power_transfer (by omega) hη
  have ha : ∀ i ∈ A, |y i|^(p+2) ≤ (2*L*r)^p * (y i)^2 := by
    intro i hi
    rw [pow_add,sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hmax i hi) p) (sq_nonneg _)
  have hb : ∀ i ∈ A, r^p*(x i)^2 ≤ |x i|^(p+2) := by
    intro i hi
    rw [pow_add,sq_abs]
    rcases hmin i hi with hh|hh
    · simp [hh]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hh p) (sq_nonneg _)
  have ha' := sum_le_sum ha
  have hb' := sum_le_sum hb
  rw [← mul_sum] at ha' hb'
  refine ha'.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
  rw [mul_pow]
  calc
    _ = ((2*L)^p*δ^2)*(r^p*∑ i ∈ A, (x i)^2) := by ring
    _ ≤ _ := mul_le_mul hsmall hb' (by positivity) (by positivity)

structure Bounds (A : Finset H) (T : (H → ℝ) → H → ℝ) (L δ : ℝ) : Prop where
  pos : 0 ≤ L
  add : ∀ x y, T (fun i => x i + y i) = fun i => T x i + T y i
  sup : ∀ x r, 0 ≤ r → (∀ i ∈ A, |x i| ≤ r) → ∀ i ∈ A, |T x i| ≤ L*r
  two : ∀ x, (∑ i ∈ A, (T x i)^2) ≤ δ^2*(∑ i ∈ A, (x i)^2)

variable {T : (H → ℝ) → H → ℝ} {L δ η : ℝ} {p : ℕ}

theorem Bounds.levels (B : Bounds A T L δ) (ha : A.Nonempty)
    (hη : 0 ≤ η) (hsmall : (2*L)^p * δ^2 ≤ η^(p+2))
    (x : H → ℝ) (μ : ℝ) (hμ : 0 ≤ μ) (n : ℕ)
    (hx : ∀ i ∈ A, |x i| ≤ 2^n * μ) :
    lpSize A (p+2:ℕ) (T x) ≤ L*μ + n*η*lpSize A (p+2:ℕ) x := by
  have hp : 1 ≤ ((p+2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ p+2 by omega)
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,one_mul] at hx
    simp only [Nat.cast_zero,zero_mul,add_zero]
    have hL := mul_nonneg B.pos hμ
    apply (lpSize_mono hp (y := fun _ => L*μ)
      (fun i hi => (B.sup x μ hμ hx i hi).trans (le_abs_self _))).trans_eq
    rw [lpSize_constant ha hp,abs_of_nonneg hL]
  | succ n ih =>
    let r := (2:ℝ)^n * μ
    let l : H → ℝ := fun i => if |x i| ≤ r then x i else 0
    let u : H → ℝ := fun i => if |x i| ≤ r then 0 else x i
    have hr : 0 ≤ r := by unfold r; positivity
    have hl : ∀ i ∈ A, |l i| ≤ r := by
      intro i _
      unfold l
      split
      · assumption
      · rwa [abs_zero]
    have hu : ∀ i ∈ A, |u i| ≤ 2*r := by
      intro i hi
      unfold u
      split
      · rw [abs_zero];positivity
      simpa [r,pow_succ',mul_assoc] using hx i hi
    have hn : ∀ i ∈ A, u i = 0 ∨ r ≤ |u i| := by
      intro i _
      unfold u
      split
      · exact .inl rfl
      next h => exact .inr (not_le.mp h).le
    have hb := block_power hr B.pos hη hsmall hn
      (fun i hi => (B.sup u (2*r) (by positivity) hu i hi).trans_eq (by ring :
        L*(2*r) = 2*L*r)) (B.two u)
    have hf : l + u = x := by
      funext i
      change l i + u i = x i
      unfold l u
      split <;> simp
    have he : T x = fun i => T l i + T u i := by
      rw [← B.add]
      exact congrArg _ hf.symm
    have hl' : lpSize A (p+2:ℕ) l ≤ lpSize A (p+2:ℕ) x := by
      apply lpSize_mono hp
      intro i _
      unfold l
      split <;> simp
    have hu' : lpSize A (p+2:ℕ) u ≤ lpSize A (p+2:ℕ) x := by
      apply lpSize_mono hp
      intro i _
      unfold u
      split <;> simp
    rw [he,Nat.cast_succ n]
    refine (lpSize_add A hp (T l) (T u)).trans ?_
    rw [add_mul _ _ η,one_mul,add_mul,← add_assoc]
    exact add_le_add ((ih l hl).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ (n:ℝ)*η)) _))
      (hb.trans (mul_le_mul_of_nonneg_left hu' hη))

end Mixing
end
end Response.SumFree

namespace Response.SumFree
open Finset Matrix
noncomputable section
namespace Mixing
variable {H : Type} {A : Finset H}

theorem Bounds.interpolate {T : (H → ℝ) → H → ℝ} {L δ η : ℝ} {p : ℕ}
    (B : Bounds A T L δ) (ha : A.Nonempty) (hη : 0 ≤ η)
    (hsmall : (2*L)^p * δ^2 ≤ η^(p+2))
    (n : ℕ) (hn : 3*(A.card:ℝ)^(((p+2:ℕ):ℝ)⁻¹) ≤ 2^n * η) (x : H → ℝ) :
    lpSize A (p+2:ℕ) (T x) ≤ ((L+n)*η)*lpSize A (p+2:ℕ) x := by
  have hp : 1 ≤ ((p+2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ p+2 by omega)
  have hs := lpSize_nonneg A (p+2:ℕ) x
  let μ := η*lpSize A (p+2:ℕ) x
  have hμ := mul_nonneg hη hs
  have hi : ∀ i ∈ A, |x i| ≤ 2^n * μ := by
    intro i hi
    refine (lpControl ha hp x i hi).trans ?_
    refine (mul_le_mul_of_nonneg_left (lpEnergy_bounds ha hp x).2 (by positivity)).trans ?_
    unfold μ
    rw [← mul_assoc,← mul_assoc,mul_comm _ (3:ℝ)]
    exact mul_le_mul_of_nonneg_right hn hs
  refine (B.levels ha hη hsmall x μ hμ n hi).trans_eq ?_
  unfold μ
  ring

theorem center_zero (ha : A.Nonempty) (x : H → ℝ) :
    ∑ i ∈ A, lpCenter A x i = 0 := by
  have hc : (A.card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr ha
  unfold lpCenter lpMean
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hc,sub_self]

theorem center_twice (ha : A.Nonempty) (x : H → ℝ) :
    lpCenter A (lpCenter A x) = lpCenter A x := by
  have hh : lpMean A (lpCenter A x) = 0 := by rw [lpMean,center_zero ha,zero_div]
  funext i
  exact sub_eq_self.mpr hh

theorem center_energy (ha : A.Nonempty) (x : H → ℝ) :
    (∑ i ∈ A, (lpCenter A x i)^2) ≤ ∑ i ∈ A, (x i)^2 := by
  have hc : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have he : (∑ i ∈ A, (x i)^2) =
      (∑ i ∈ A, (lpCenter A x i)^2) + A.card * (lpMean A x)^2 := by
    have ht : ∀ i, (x i)^2 = (lpCenter A x i)^2 +
        2*lpCenter A x i*lpMean A x + (lpMean A x)^2 := by
      intro i
      unfold lpCenter
      ring
    simp only [ht,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum,
      center_zero ha, mul_zero,zero_mul,add_zero]
  exact he.ge.trans' (le_add_of_nonneg_right (by positivity))

theorem center_sup (ha : A.Nonempty) (x : H → ℝ) {r : ℝ} (hx : ∀ i ∈ A, |x i| ≤ r)
    (i : H) (hi : i ∈ A) : |lpCenter A x i| ≤ 2*r := by
  have hc : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have he : |lpMean A x| ≤ r := by
    rw [lpMean,abs_div,abs_of_pos hc,div_le_iff₀ hc,mul_comm]
    exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum hx)
  exact (abs_sub _ _).trans (by linarith [hx i hi])

def centeredAction (A : Finset H) (w : H → H → ℝ) (x : H → ℝ) (i : H) :=
  ∑ j ∈ A, w i j * lpCenter A x j

def restrictMatrix (A : Finset H) (w : H → H → ℝ) : Matrix A A ℝ :=
  Matrix.of (fun i j => w i j)

theorem center_action_add (A : Finset H) (w : H → H → ℝ) (x y : H → ℝ) :
    centeredAction A w (fun i => x i+y i) =
      fun i => centeredAction A w x i + centeredAction A w y i := by
  have he : lpMean A (fun i => x i+y i) = lpMean A x+lpMean A y := by
    simp [lpMean,sum_add_distrib,add_div]
  funext i
  unfold centeredAction
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold lpCenter
  rw [he]
  ring

theorem center_action_sup (ha : A.Nonempty) {w : H → H → ℝ} {L : ℝ}
    (hw : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ w i j) (hL : ∀ i ∈ A, (∑ j ∈ A, w i j) ≤ L)
    (x : H → ℝ) (r : ℝ) (hr : 0 ≤ r) (hx : ∀ i ∈ A, |x i| ≤ r) (i : H) (hi : i ∈ A) :
    |centeredAction A w x i| ≤ 2*L*r := by
  have hh : ∀ j ∈ A, |w i j * lpCenter A x j| ≤ w i j*(2*r) := by
    intro j hj
    rw [abs_mul,abs_of_nonneg (hw _ hi _ hj)]
    exact mul_le_mul_of_nonneg_left (center_sup ha x hx _ hj) (hw _ hi _ hj)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hh).trans ?_)
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (hL _ hi) (by positivity : 0 ≤ 2*r)).trans_eq (by ring)

end Mixing
end
end Response.SumFree

namespace Response.SumFree
open Finset Matrix
noncomputable section
namespace Mixing
variable {H : Type} [DecidableEq H] {A : Finset H} {w : H → H → ℝ} {a L δ η : ℝ} {k p : ℕ}

theorem trace_operator (hA : A.Nonempty) (hw : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ w i j)
    (hs : ∀ i ∈ A, ∀ j ∈ A, w i j = w j i)
    (ha : 0 ≤ a) (hl : 0 ≤ L) (hr : ∀ i ∈ A, a ≤ (∑ j ∈ A, w i j) ∧ (∑ j ∈ A, w i j) ≤ L)
    (hk : 0 < k) (h : trace ((restrictMatrix A w)^(2*k)) - a^(2*k) ≤ δ^(2*k)) :
    Bounds A (centeredAction A w) (2*L) δ := by
  let M := restrictMatrix A w
  have hsym : Mᵀ=M := by
    ext i j
    exact hs _ j.property _ i.property
  have hn : ∀ i j, 0 ≤ M i j := fun i j => hw i i.property j j.property
  have hrow : ∀ i, a ≤ ∑ j, M i j := by
    intro i
    change a ≤ ∑ j : A, w (i:H) (j:H)
    rw [sum_coe_sort]
    exact (hr _ i.property).1
  refine ⟨by positivity,center_action_add A w,center_action_sup hA hw (fun i hi => (hr i hi).2),?_⟩
  intro x
  let v : A → ℝ := fun i => lpCenter A x i
  have hv : ∑ i, v i = 0 := by unfold v;rw [sum_coe_sort,center_zero hA]
  have he : M *ᵥ v = fun i : A => centeredAction A w x i := by
    funext i
    change ∑ j : A, w (i:H) j * lpCenter A x j = _
    exact sum_coe_sort A (fun j => w i j*lpCenter A x j)
  have : Nonempty A := by obtain ⟨i,hi⟩ := hA;exact ⟨⟨i,hi⟩⟩
  have hh := trace_contraction M hsym hn ha hrow hk h v hv
  rw [he] at hh
  unfold energy v at hh
  rw [sum_coe_sort A (fun i => (centeredAction A w x i)^2),
    sum_coe_sort A (fun i => (lpCenter A x i)^2)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (center_energy hA x) (sq_nonneg _))

theorem trace_lp (hA : A.Nonempty) (hw : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ w i j)
    (hs : ∀ i ∈ A, ∀ j ∈ A, w i j = w j i)
    (ha : 0 ≤ a) (hl : 0 ≤ L) (hr : ∀ i ∈ A, a ≤ (∑ j ∈ A, w i j) ∧ (∑ j ∈ A, w i j) ≤ L)
    (hk : 0 < k) (h : trace ((restrictMatrix A w)^(2*k)) - a^(2*k) ≤ δ^(2*k))
    (hη : 0 ≤ η) (hsmall : (4*L)^p * δ^2 ≤ η^(p+2))
    (n : ℕ) (hn : 3*(A.card:ℝ)^(((p+2:ℕ):ℝ)⁻¹) ≤ 2^n * η) (x : H → ℝ) :
    lpSize A (p+2:ℕ) (centeredAction A w x) ≤ ((2*L+n)*η)*lpSize A (p+2:ℕ) (lpCenter A x) := by
  have B := trace_operator hA hw hs ha hl hr hk h
  rw [show 4*L=2*(2*L) by ring] at hsmall
  have hb := B.interpolate hA hη hsmall n hn (lpCenter A x)
  have he : centeredAction A w (lpCenter A x) = centeredAction A w x := by
    funext i
    rw [centeredAction,center_twice hA]
    rfl
  rwa [he] at hb

end Mixing
end
end Response.SumFree

namespace Response.SumFree
open Finset Matrix
noncomputable section
namespace Protected
open Mixing
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {d : ℝ}

def edgeWeight (s : Finset (ZMod N)) (d : ℝ) (x y : ZMod N) :=
  if y ∈ trimmed s x then 1/d else 0

theorem edge_symm {x y : ZMod N} (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) :
    edgeWeight s d x y = edgeWeight s d y x := by
  classical
  have hr : y ∈ trimmed s x ↔ x ∈ trimmed s y := by
    simp only [trimmed,mem_erase,mem_inter,mem_arith,(mem_filter.mp hx).1,(mem_filter.mp hy).1,
      hx,hy,add_comm y x,ne_comm (a := y) (b := x)]
    tauto
  simp [edgeWeight,hr]

theorem edge_sum {x : ZMod N} (hx : x ∈ ordinarySet s) :
    ∑ y ∈ ordinarySet s, edgeWeight s d x y = graphDegree s x/d := by
  have hf : (ordinarySet s).filter (fun y => y ∈ trimmed s x) = trimmed s x := by
    ext y
    exact mem_filter.trans (and_iff_right_of_imp
      (fun hy => (mem_inter.mp (mem_erase.mp hy).2).2))
  simp only [edgeWeight,← sum_filter,hf,sum_const,nsmul_eq_mul,graph_degree hx]
  ring

theorem graph_fiber {x : ZMod N} (hx : x ∈ ordinarySet s) :
    (idealHost s ∅ x).filter (fun e => e.2.card = 1) =
      (trimmed s x).image (fun y => (x,({y} : Finset (ZMod N)))) := by
  classical
  apply eq_of_subset_of_card_le
  · intro e he
    obtain ⟨ha,h1⟩ := mem_filter.mp he
    obtain ⟨he',hx',_,hs,_⟩ := ideal_member s x ha
    obtain ⟨y,hy⟩ := card_eq_one.mp h1
    have hm : y ∈ e.2 := by simp [hy]
    have hv := hs hm
    have hb := (mem_filter.mp ha).2.2.2 y hy
    exact mem_image.mpr ⟨y,mem_erase.mpr ⟨fun eq => hx' (eq ▸ hm),
      mem_inter.mpr ⟨mem_arith.mpr ⟨(mem_filter.mp hv).1,hb⟩,hv⟩⟩,Prod.ext he'.symm hy.symm⟩
  apply card_image_le.trans
  have he := graph_degree hx
  unfold graphDegree at he
  exact_mod_cast he.symm.le

theorem centered_identity {v : ZMod N} (hv : v ∈ ordinarySet s) (x : ZMod N → ℝ) :
    hostSum s (centeredGraph d (lpMean (ordinarySet s) x) x) v =
      centeredAction (ordinarySet s) (edgeWeight s d) x v := by
  have hf : (ordinarySet s).filter (fun y => y ∈ trimmed s v) = trimmed s v := by
    ext y
    exact mem_filter.trans (and_iff_right_of_imp
      (fun hy => (mem_inter.mp (mem_erase.mp hy).2).2))
  simp only [hostSum,centeredGraph,centeredAction,edgeWeight,ite_mul,zero_mul,← sum_filter,hf,
    graph_fiber hv]
  rw [sum_image]
  · apply sum_congr rfl
    intro y _
    simp [lpCenter]
    ring
  intro y _ z _ he
  exact singleton_inj.mp (congrArg Prod.snd he)

def graphTrace (s : Finset (ZMod N)) (d : ℝ) (m : ℕ) :=
  trace ((restrictMatrix (ordinarySet s) (edgeWeight s d))^m)

theorem centered_from_trace {a L δ η : ℝ} {k p : ℕ}
    (hA : (ordinarySet s).Nonempty) (hd : 0 < d)
    (ha : 0 ≤ a) (hl : 0 ≤ L)
    (hr : ∀ i ∈ ordinarySet s, a ≤ graphDegree s i/d ∧ graphDegree s i/d ≤ L)
    (hk : 0 < k) (h : graphTrace s d (2*k) - a^(2*k) ≤ δ^(2*k))
    (hη : 0 ≤ η) (hsmall : (4*L)^p * δ^2 ≤ η^(p+2))
    (n : ℕ) (hn : 3*((ordinarySet s).card:ℝ)^(((p+2:ℕ):ℝ)⁻¹) ≤ 2^n * η) (x : ZMod N → ℝ) :
    lpSize (ordinarySet s) (p+2:ℕ) (hostSum s (centeredGraph d (lpMean (ordinarySet s) x) x)) ≤
      ((2*L+n)*η)*lpSize (ordinarySet s) (p+2:ℕ) (lpCenter (ordinarySet s) x) := by
  have hw : ∀ i ∈ ordinarySet s, ∀ j ∈ ordinarySet s, 0 ≤ edgeWeight s d i j := by
    intro i _ j _
    unfold edgeWeight
    split <;> positivity
  have hp : 1 ≤ ((p+2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ p+2 by omega)
  apply le_trans _ (trace_lp hA hw (fun _ hi _ hj => edge_symm hi hj) ha hl
    (fun i hi => by rw [edge_sum hi];exact hr i hi) hk h hη hsmall n hn x)
  apply lpSize_mono hp
  intro v hv
  rw [centered_identity hv]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Matrix
noncomputable section
namespace Protected
open Mixing
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {d : ℝ}

theorem graphTrace_base {a : ℝ} (hA : (ordinarySet s).Nonempty) (hd : 0 < d)
    (ha : 0 ≤ a) (hr : ∀ i ∈ ordinarySet s, a ≤ graphDegree s i/d)
    (k : ℕ) : a^(2*k) ≤ graphTrace s d (2*k) := by
  have : Nonempty (ordinarySet s) := by obtain ⟨i,hi⟩ := hA;exact ⟨⟨i,hi⟩⟩
  apply trace_base (restrictMatrix _ _) _ _ ha _ k
  · ext i j
    exact edge_symm j.property i.property
  · intro i j
    change 0 ≤ edgeWeight s d i j
    unfold edgeWeight
    split <;> positivity
  intro i
  change a ≤ ∑ j : ordinarySet s, edgeWeight s d i j
  rw [sum_coe_sort,edge_sum i.property]
  exact hr i i.property

end Protected

open scoped Classical in
theorem restrict_final {H : Type} [AddCommGroup H] [DecidableEq H] [Fintype H]
    (guard : ℕ → Finset H → Prop) (j : ℕ) (ok : Finset H → Prop) (f : Finset H → ℝ)
    (n i : ℕ) (hi : i+n=j) (s : Finset H) :
    restricted (fun l t => guard l t ∧ (l=j → ok t)) f n i s =
      restricted guard (fun t => if ok t then f t else 0) n i s := by
  induction n generalizing i s with
  | zero =>
    rw [Nat.add_zero] at hi
    subst i
    simp [restricted,ite_and]
  | succ n ih =>
    have h : i ≠ j := by omega
    simp only [restricted,h,false_implies,and_true,funext (ih (i+1) (by omega))]

open Protected in
theorem restricted_trace_guard {N : ℕ} [NeZero N] (guard : ℕ → Finset (ZMod N) → Prop)
    (d a δ : ℝ) (j k : ℕ) (hd : 0 < d) (ha : 0 ≤ a) (hδ : 0 < δ)
    (hr : ∀ s, guard j s → (ordinarySet s).Nonempty ∧
      ∀ i ∈ ordinarySet s, a ≤ graphDegree s i/d) :
    let ok := fun s => graphTrace s d (2*k) - a^(2*k) ≤ δ^(2*k)
    let p := restricted guard (fun _ => 1) j 0 ∅
    p - restricted (fun l t => guard l t ∧ (l=j → ok t)) (fun _ => 1) j 0 ∅ ≤
      (restricted guard (fun s => graphTrace s d (2*k)) j 0 ∅ - a^(2*k)*p) / δ^(2*k) := by
  classical
  intro ok p
  rw [restrict_final guard j ok _ j 0 (by omega)]
  let G := fun s : Finset (ZMod N) => if ok s then (1:ℝ) else 0
  have he : ∀ s, guard (0+j) s →
      δ^(2*k) * (1 + (-1:ℝ)*G s) ≤ graphTrace s d (2*k) + (-(a^(2*k))) * 1 := by
    intro s hs
    rw [zero_add] at hs
    obtain ⟨hA,hg⟩ := hr s hs
    have hb := graphTrace_base hA hd ha hg k
    unfold G ok
    split <;> linarith
  have hh := restricted_last guard
    (f := fun s => δ^(2*k) * (1 + (-1:ℝ)*G s))
    (g := fun s => graphTrace s d (2*k) + (-(a^(2*k))) * 1) j 0 ∅ he
  rw [restricted_scale,restricted_linear,restricted_linear] at hh
  rw [le_div_iff₀ (by positivity : 0 < δ^(2*k))]
  unfold p
  change (restricted guard (fun _ => 1) j 0 ∅ - restricted guard G j 0 ∅) * _ ≤ _
  linarith

end
end Response.SumFree

namespace Response.SumFree
open Finset Protected
noncomputable section
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {d ρ Z b δ : ℝ} {k : ℕ}
structure TraceHost (s : Finset (ZMod N)) (d ρ Z b δ : ℝ) (k : ℕ) where
  nonempty : (ordinarySet s).Nonempty
  q : ℕ
  η : ℝ
  E : ℝ
  D : ℝ
  γ : ℝ
  a : ℝ
  ε : ℝ
  rate : 0 ≤ γ
  noise : 0 ≤ ε
  positive : 0 < d
  mix : 0 ≤ ρ
  horizon : 0 ≤ Z
  slope : ρ*(2*Z+1) ≤ 1
  sparse : (Z+1)/d ≤ 1/4
  cap : 0 < D
  error : 0 ≤ a
  absorb : 2*a ≤ (3*γ+3*((Z+1)/d^2)*D)*ε
  taylor : E*(12*((Z+1)/d)^2)+(D/2)*(20*((Z+1)/d)^3) ≤ a
  bias : η*(Z+1) + η*(Z+1)^2 ≤ a
  degrees : ∀ v ∈ ordinarySet s, graphDegree s v ≤ E ∧ 2*tripleDegree s v ≤ D ∧
    |graphDegree s v/d - 1| ≤ η ∧ |tripleDegree s v/d^2 - ρ| ≤ η
  lower : 0 ≤ b
  upper : ℝ
  bound : 0 ≤ upper
  rows : ∀ i ∈ ordinarySet s, b ≤ graphDegree s i/d ∧ graphDegree s i/d ≤ upper
  steps : 0 < k
  levels : ℕ
  scale : ℝ
  pos : 0 ≤ scale
  small : (4*upper)^q * δ^2 ≤ scale^(q+2)
  max_input : 3*((ordinarySet s).card:ℝ)^(((q+2:ℕ):ℝ)⁻¹) ≤ 2^levels * scale
  mixing : (2*upper+levels)*scale ≤ γ

namespace TraceHost
variable (B : TraceHost s d ρ Z b δ k)

def p : ℝ := ((B.q+2:ℕ):ℝ)
def κ := 3*B.γ+3*((Z+1)/d^2)*B.D
def radius := B.E*(2/d) + 4*((Z+1)/d^2)*(B.D/2) + 2*B.a

def spectral (h : graphTrace s d (2*k)-b^(2*k) ≤ δ^(2*k)) : SpectralHost s d ρ Z where
  p := B.p
  power := by unfold p;exact_mod_cast (show 1 ≤ B.q+2 by omega)
  nonempty := B.nonempty
  η := B.η
  E := B.E
  D := B.D
  γ := B.γ
  a := B.a
  ε := B.ε
  rate := B.rate
  noise := B.noise
  positive := B.positive
  mix := B.mix
  horizon := B.horizon
  slope := B.slope
  sparse := B.sparse
  cap := B.cap
  error := B.error
  absorb := B.absorb
  taylor := B.taylor
  bias := B.bias
  degrees := B.degrees
  graph := by
    intro x
    exact (centered_from_trace B.nonempty B.positive B.lower B.bound B.rows B.steps h B.pos
      B.small B.levels B.max_input x).trans
        (mul_le_mul_of_nonneg_right B.mixing (lpSize_nonneg _ _ _))

end TraceHost

end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter
noncomputable section

theorem bennett_of_expected_trace
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ) (C : ∀ k, Finset (Residues k) → ℝ)
    (b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (hpar : ∀ᶠ k in Filter.atTop, 0 ≤ b k ∧ 0 < δ k)
    (htrace : Filter.Tendsto (fun k =>
      (restricted (trackingGuard r g k) (fun s => graphTrace s (d k) (2*w k)) (cutoff r k) 0 ∅ -
       b k^(2*w k)*restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅) /
       δ k^(2*w k)) Filter.atTop (nhds 0))
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in Filter.atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hbad : Filter.Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅)
      Filter.atTop (nhds 0))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      4 ≤ Real.log (1+d k) ∧
      ∃ (ρ Z : ℝ) (B : TraceHost t (d k) ρ Z (b k) (δ k) (w k)),
        d k / M k * Real.exp 2 * 2 ≤ 1 ∧ scalarGrid ρ (d k / M k) (M k) ≤ Z ∧
        (((ordinarySet t).card : ℝ)^B.p⁻¹+1) *
          (B.ε * Real.exp ((3*Real.exp (2+B.radius)*B.κ)*Z)) ≤ 1 ∧
        C k t = 2*Real.exp (2+B.radius) ∧
        ∃ a : ℕ, 8*(2*Real.exp (2+B.radius))^2*(B.E+B.D*beta (d k) (M k)) ≤ ((a:ℝ)+1)*d k ∧
          (1/2:ℝ)^(depth k) * (1+d k)^(a+2) ≤ 1/(16*d k))
    (hl : ∀ᶠ k in Filter.atTop, 0 < d k ∧
      restricted (trackingGuard r g k)
        (badRate (fun s => graphCharge (d k) (C k s) (M k) (depth k) s))
        (cutoff r k) 0 ∅ ≤ 1/(16*d k)) :
    Bennett := by
  classical
  let ok := fun k (s : Finset (Residues k)) =>
    graphTrace s (d k) (2*w k) - b k^(2*w k) ≤ δ k^(2*w k)
  let G := fun k i s => g k i s ∧ (i=cutoff r k → ok k s)
  have eg : ∀ k, trackingGuard r G k = fun i s =>
      trackingGuard r g k i s ∧ (i=cutoff r k → ok k s) := by
    intro k
    funext i s
    unfold trackingGuard G
    exact propext ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  refine bennett_of_weighted_patterns r p d G depth M C hr hsmall hscale hsize ?_ ?_ ?_
  · have hu := hbad.add htrace
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards with k
      have h := restricted_le (trackingGuard r G k) (fun _ => 1) (fun _ => 1)
        (fun _ => zero_le_one) (cutoff r k) 0 (fun _ _ => le_rfl) ∅
      rw [run_const] at h
      exact sub_nonneg.mpr h
    filter_upwards [hc,hl,hpar] with k hk hd hb
    simp only [eg k]
    have h := restricted_trace_guard (trackingGuard r g k) (d k) (b k) (δ k)
      (cutoff r k) (w k) hd.1 hb.1 hb.2 (by
        intro s hs
        obtain ⟨_,_,_,ρ,Z,B,_⟩ := hk s hs
        exact ⟨B.nonempty,fun i hi => (B.rows i hi).1⟩)
    dsimp only at h
    unfold ok
    linarith
  · filter_upwards [hc] with k hk
    intro s hs
    rw [eg k] at hs
    obtain ⟨hl,hq,hd,ρ,Z,B,hmesh,hz,hε,hC,hdepth⟩ := hk s hs.1
    exact ⟨hl,hq,hd,ρ,Z,B.spectral (hs.2 rfl),hmesh,hz,hε,hC,hdepth⟩
  filter_upwards [hl] with k hk
  refine ⟨hk.1,le_trans ?_ hk.2⟩
  rw [eg k,restrict_final _ _ _ _ _ _ (by omega)]
  apply restricted_mono
  intro s
  split
  · exact le_rfl
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro x _
  have hd := hk.1
  exact mul_nonneg (by positivity)
    (add_nonneg (add_nonneg (pathSum_nonneg _ hd _ _ _ _ _ _)
      (pairSum_nonneg _ hd _ _ _ _ _)) (pathSum_nonneg _ hd _ _ _ _ _ _))

end
end Response.SumFree

namespace Response.SumFree
open Finset Matrix
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {d : ℝ}

def steps (x y : ZMod N) : Finset (ZMod N) := {x+y,x-y,y-x}

def walk (f : Finset (ZMod N) → Finset (ZMod N) → ℝ) :
    ℕ → Finset (ZMod N) → Finset (ZMod N) → ZMod N → ZMod N → ℝ
  | 0, X, Y, x, y => if x = y then f X Y else 0
  | m+1, X, Y, x, y => ∑ z ∈ univ.erase x, ∑ w ∈ steps x z,
      walk f m (insert w X) (insert x Y) z y

def cycles (f : Finset (ZMod N) → Finset (ZMod N) → ℝ) (m : ℕ) :=
  ∑ x : ZMod N, walk f m ∅ ∅ x x

theorem walk_nonneg (f : Finset (ZMod N) → Finset (ZMod N) → ℝ) (hf : ∀ X Y, 0 ≤ f X Y)
    (m : ℕ) (X Y : Finset (ZMod N)) (x y : ZMod N) : 0 ≤ walk f m X Y x y := by
  induction m generalizing x X Y with
  | zero => rw [walk];split;exact hf _ _;exact le_rfl
  | succ m ih =>
    rw [walk]
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => ih _ _ _))

def active (s X Y : Finset (ZMod N)) := indicator (fun t => X ⊆ t ∧ Y ⊆ ordinarySet t) s

theorem active_nonneg (s X Y : Finset (ZMod N)) : 0 ≤ active s X Y := by
  unfold active indicator
  split <;> norm_num

theorem entry_walk (hd : 0 < d) (m : ℕ) (X Y : Finset (ZMod N))
    (hX : X ⊆ s) (hY : Y ⊆ ordinarySet s) (x y : ordinarySet s) :
    d^m * ((Mixing.restrictMatrix (ordinarySet s) (edgeWeight s d))^m) x y ≤
      walk (active s) m X Y x y := by
  induction m generalizing X Y x with
  | zero =>
    simp only [pow_zero,one_mul,Matrix.one_apply,walk,active,indicator,hX,hY,and_self,
      Subtype.val_inj]
    simp
  | succ m ih =>
    rw [pow_succ' (Mixing.restrictMatrix _ _),Matrix.mul_apply,mul_sum,walk]
    let F := fun z : ZMod N => ∑ w ∈ steps x z, walk (active s) m (insert w X) (insert (x:ZMod N) Y) z y
    have hf : ∀ z, 0 ≤ F z := fun _ =>
      sum_nonneg (fun _ _ => walk_nonneg _ (active_nonneg s) _ _ _ _ _)
    let H := fun z : ZMod N => if z = x then 0 else F z
    apply le_trans (b := ∑ z : ordinarySet s, H z)
    · apply sum_le_sum
      intro z _
      change d^(m+1) * (edgeWeight s d x z * _) ≤ H z
      by_cases hz : (z:ZMod N) ∈ trimmed s x
      · obtain ⟨hne,hz⟩ := mem_erase.mp hz
        obtain ⟨w,hw,hw'⟩ : ∃ w ∈ steps (x:ZMod N) z, w ∈ s := by
          obtain h|h|h := (mem_arith.mp (mem_inter.mp hz).1).2
          · exact ⟨_,by simp [steps],h⟩
          · exact ⟨_,by simp [steps],h⟩
          · exact ⟨_,by simp [steps],h⟩
        have he := ih (insert w X) (insert (x:ZMod N) Y) (insert_subset hw' hX)
          (insert_subset x.property hY) z
        have hmem : (z:ZMod N) ∈ trimmed s x := mem_erase.mpr ⟨hne,hz⟩
        simp only [H,hne,ite_false,edgeWeight,hmem,ite_true]
        rw [pow_succ,← mul_assoc,mul_assoc (d^m),mul_one_div_cancel hd.ne',mul_one]
        exact he.trans (single_le_sum (f := fun w =>
          walk (active s) m (insert w X) (insert (x:ZMod N) Y) z y)
          (fun _ _ => walk_nonneg _ (active_nonneg s) _ _ _ _ _) hw)
      simp only [edgeWeight,hz,ite_false,zero_mul,mul_zero,H]
      split
      · exact le_rfl
      exact hf _
    rw [sum_coe_sort]
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (f := H)
      (fun z _ _ => by unfold H;split;exact le_rfl;exact hf z)).trans
    rw [← add_sum_erase univ H (mem_univ (x:ZMod N))]
    have hh : H x = 0 := by simp [H]
    rw [hh,zero_add]
    apply sum_le_sum
    intro z hz
    simp [H,(mem_erase.mp hz).1,F]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Matrix
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {d : ℝ}

theorem trace_walk (hd : 0 < d) (m : ℕ) (s : Finset (ZMod N)) :
    d^m * graphTrace s d m ≤ cycles (active s) m := by
  unfold graphTrace Matrix.trace
  rw [mul_sum]
  apply (sum_le_sum (s := univ) (fun x _ => entry_walk hd m ∅ ∅ (empty_subset s)
    (empty_subset _) x x)).trans
  rw [sum_coe_sort (ordinarySet s) (fun i => walk (active s) m ∅ ∅ i i)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => walk_nonneg _ (active_nonneg s) _ _ _ _ _)

theorem walk_mono {f g : Finset (ZMod N) → Finset (ZMod N) → ℝ}
    {h : ℕ} (hf : ∀ X Y, X.card+Y.card ≤ h → f X Y ≤ g X Y)
    (m : ℕ) (X Y : Finset (ZMod N)) (hn : X.card+Y.card+2*m ≤ h)
    (x y : ZMod N) : walk f m X Y x y ≤ walk g m X Y x y := by
  induction m generalizing X Y x with
  | zero =>
    rw [walk,walk]
    split
    · exact hf _ _ (by omega)
    exact le_rfl
  | succ m ih =>
    rw [walk,walk]
    apply sum_le_sum
    intro z _
    apply sum_le_sum
    intro w _
    apply ih
    have h₁ := card_insert_le w X
    have h₂ := card_insert_le x Y
    omega

theorem restrict_walk (guard : ℕ → Finset (ZMod N) → Prop) (j : ℕ) (m : ℕ)
    (X Y : Finset (ZMod N)) (x y : ZMod N) :
    restricted guard (fun t => walk (active t) m X Y x y) j 0 ∅ =
      walk (fun V W => restricted guard (fun t => active t V W) j 0 ∅) m X Y x y := by
  induction m generalizing X Y x with
  | zero =>
    simp only [walk]
    split
    · exact rfl
    have h := restricted_scale guard (fun _ => 1) 0 j 0 ∅
    simpa using h
  | succ m ih =>
    simp only [walk,restricted_sum,ih]

theorem trace_walk_restricted (guard : ℕ → Finset (ZMod N) → Prop) (j : ℕ)
    (hd : 0 < d) (m : ℕ) :
    d^m * restricted guard (fun t => graphTrace t d m) j 0 ∅ ≤
      cycles (fun X Y => restricted guard (fun t => active t X Y) j 0 ∅) m := by
  rw [← restricted_scale]
  apply (restricted_mono guard (fun t => trace_walk hd m t) j 0 ∅).trans
  simp only [cycles,restricted_sum,restrict_walk,le_refl]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real Classical
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {d : ℝ}

def possible (X Y : Finset (ZMod N)) : Prop :=
  ∀ y ∈ Y, y ≠ -y ∧ y ∉ X ∧ -y ∉ X ∧ 0 ∉ X

theorem activation_possible {s X Y : Finset (ZMod N)}
    (hX : X ⊆ s) (hY : Y ⊆ ordinarySet s) : possible X Y := by
  intro y hy
  obtain ⟨ha,hn,ho⟩ := mem_filter.mp (hY hy)
  obtain ⟨hm,hl⟩ := mem_available.mp ha
  refine ⟨hn,fun h => hm (hX h),fun h => ho (hX h),?_⟩
  intro h
  have hz : (0:ZMod N) ∈ insert y s := mem_insert_of_mem (hX h)
  exact hl 0 hz 0 hz (by simpa using hz)

open scoped Classical in
def cycleWeight (j : ℕ) (t ν ε : ℝ) (X Y : Finset (ZMod N)) :=
  if possible X Y then table X Y j t ν ε *
      (1+(j:ℝ)*exp (ν+2*t))^(missing (X ∪ Y)).card else 0

theorem OrbitGuard.active_bound {guard : ℕ → Finset (ZMod N) → Prop}
    {τ err : ℕ → ℝ} {Nlog δ jump : ℝ} {h j : ℕ}
    (hG : OrbitGuard guard τ err Nlog δ jump h j) (X Y : Finset (ZMod N))
    (hxy : 2*(X ∪ Y).card ≤ h) :
    restricted guard (fun t => active t X Y) j 0 ∅ ≤
      cycleWeight j (τ j) (-Nlog + δ + 3*h*jump) (∑ i ∈ range j, err i) X Y := by
  unfold cycleWeight
  split
  · apply le_trans _ (hG.probability X Y hxy)
    apply restricted_mono
    intro t
    by_cases ha : X ⊆ t ∧ Y ⊆ ordinarySet t
    · have hy : Y ⊆ available t := ha.2.trans (filter_subset _ _)
      simp [active,indicator,ha,hy]
    simp only [active,indicator,ha,ite_false]
    split <;> norm_num
  next hn =>
    have he : (fun t => active t X Y) = fun _ => 0 := by
      funext t
      have h : ¬(X ⊆ t ∧ Y ⊆ ordinarySet t) :=
        fun hh => hn (activation_possible hh.1 hh.2)
      simp [active,indicator,h]
    rw [he]
    have hz := restricted_scale guard (fun _ => 1) 0 j 0 ∅
    exact (show restricted guard (fun _ => 0) j 0 ∅ = 0 by simpa using hz).le

theorem OrbitGuard.trace_bound {guard : ℕ → Finset (ZMod N) → Prop}
    {τ err : ℕ → ℝ} {Nlog δ jump : ℝ} {h j : ℕ}
    (hG : OrbitGuard guard τ err Nlog δ jump h j) (hd : 0 < d)
    (m : ℕ) (hm : 4*m ≤ h) :
    d^m * restricted guard (fun t => graphTrace t d m) j 0 ∅ ≤
      cycles (N := N) (cycleWeight j (τ j) (-Nlog + δ + 3*h*jump)
        (∑ i ∈ range j, err i)) m := by
  apply (trace_walk_restricted guard j hd m).trans
  unfold cycles
  apply sum_le_sum
  intro x _
  apply walk_mono (h := 2*m) _ _ _ _ (by simp)
  intro X Y hxy
  apply hG.active_bound
  have hcard := card_union_le X Y
  omega

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real Classical
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {c : ℝ}

omit [NeZero N] in
theorem steps_card (x y : ZMod N) : (steps x y).card ≤ 3 := by
  unfold steps
  have h₁ := card_insert_le (x+y) ({x-y,y-x} : Finset (ZMod N))
  have h₂ := card_insert_le (x-y) ({y-x} : Finset (ZMod N))
  rw [card_singleton] at h₂
  omega

omit [NeZero N] in
theorem steps_sum_le (x y : ZMod N) (hc : 0 ≤ c) (f : ZMod N → ℝ)
    (hf : ∀ w, f w ≤ c) : ∑ w ∈ steps x y, f w ≤ 3*c := by
  apply (sum_le_sum (fun w _ => hf w)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast steps_card x y) hc

theorem walk_uniform (f : Finset (ZMod N) → Finset (ZMod N) → ℝ)
    (hc : 0 ≤ c) (hf : ∀ X Y, f X Y ≤ c)
    (m : ℕ) (X Y : Finset (ZMod N)) (x y : ZMod N) :
    walk f (m+1) X Y x y ≤ (3*(N:ℝ))^m * (3*c) := by
  induction m generalizing x X Y with
  | zero =>
    rw [walk,pow_zero,one_mul]
    let g := fun z : ZMod N => if z = y then 3*c else 0
    apply le_trans (b := ∑ z ∈ univ.erase x, g z)
    · apply sum_le_sum
      intro z _
      unfold g
      split
      next he =>
        simp only [walk,he,ite_true]
        exact steps_sum_le x y hc (fun w => f (insert w X) (insert x Y)) (fun _ => hf _ _)
      next he => simp [walk,he]
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun z _ _ => by unfold g;split <;> positivity)).trans
    simp [g]
  | succ m ih =>
    rw [walk]
    have h := sum_le_sum (s := univ.erase x)
      (fun z _ => steps_sum_le x z (by positivity : 0 ≤ (3*(N:ℝ))^m * (3*c))
        (fun w => walk f (m+1) (insert w X) (insert x Y) z y) (fun _ => ih _ _ _))
    apply h.trans
    rw [sum_const,nsmul_eq_mul,pow_succ]
    have hn : ((univ.erase x).card:ℝ) ≤ N := by
      exact_mod_cast (show (univ.erase x).card ≤ N by
        simp)
    apply (mul_le_mul_of_nonneg_right hn (by positivity)).trans
    exact le_of_eq (by ring)

theorem cycles_uniform (f : Finset (ZMod N) → Finset (ZMod N) → ℝ)
    (hc : 0 ≤ c) (hf : ∀ X Y, f X Y ≤ c)
    {m : ℕ} (hm : 0 < m) : cycles f m ≤ (3*(N:ℝ))^m * c := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  unfold cycles
  apply (sum_le_sum (fun x _ => walk_uniform f hc hf m ∅ ∅ x x)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card,pow_succ]
  exact le_of_eq (by ring)

theorem walk_add (f g : Finset (ZMod N) → Finset (ZMod N) → ℝ)
    (m : ℕ) (X Y : Finset (ZMod N)) (x y : ZMod N) :
    walk (fun V W => f V W + g V W) m X Y x y =
      walk f m X Y x y + walk g m X Y x y := by
  induction m generalizing x X Y with
  | zero => simp only [walk];split <;> simp
  | succ m ih => simp only [walk,ih,sum_add_distrib]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real Classical
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {d : ℝ}

def principal (m : ℕ) (X Y : Finset (ZMod N)) : Prop :=
  X.card = m ∧ Y.card = m ∧ (X ∪ Y).card = 2*m ∧ ∀ y ∈ X ∪ Y, -y ∉ X ∪ Y

def principalCost (m j : ℕ) (t ν ε : ℝ) :=
  (j:ℝ)^m * exp (ε + m*ν - 3*m*t) * (1+(j:ℝ)*exp (ν+2*t))^(2*m)

omit [NeZero N] in
theorem principal_bound (m j : ℕ) (t ν ε : ℝ)
    (X Y : Finset (ZMod N)) (hp : principal m X Y) :
    cycleWeight j t ν ε X Y ≤ principalCost m j t ν ε := by
  unfold cycleWeight principalCost
  split
  · obtain ⟨hx,_,hc,ho⟩ := hp
    have hw : orbitCoeff X Y ∅ = (2*(m:ℝ))*3 := by
      simp only [orbitCoeff,pending,sdiff_empty]
      have he : ∀ y ∈ X ∪ Y, orbitWeight (X ∪ Y) ∅ y = 3 :=
        fun y hy => by simp [orbitWeight,ho y hy]
      rw [sum_congr rfl he,sum_const,nsmul_eq_mul,hc]
      push_cast
      rfl
    have hh : (missing (X ∪ Y)).card ≤ 2*m := by
      apply (card_le_card (sdiff_subset : missing (X ∪ Y) ⊆ (X ∪ Y).image Neg.neg)).trans
      exact card_image_le.trans hc.le
    unfold table
    rw [hx,hw,show ε + (m:ℝ)*ν + (3*m-2*m*3)*t = ε + m*ν - 3*m*t by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (le_add_of_nonneg_right (by positivity)) hh) (by positivity)
  positivity

def remainder (N m j : ℕ) [NeZero N] (t ν ε : ℝ) :=
  cycles (N := N)
    (fun X Y => if principal m X Y then 0 else cycleWeight j t ν ε X Y) m

theorem cycles_split (N m j : ℕ) [NeZero N] (t ν ε : ℝ) (hm : 0 < m) :
    cycles (N := N) (cycleWeight j t ν ε) m ≤
      (3*(N:ℝ))^m * principalCost m j t ν ε + remainder N m j t ν ε := by
  let f := fun X Y : Finset (ZMod N) => if principal m X Y then cycleWeight j t ν ε X Y else 0
  let g := fun X Y : Finset (ZMod N) => if principal m X Y then 0 else cycleWeight j t ν ε X Y
  have he : (cycleWeight j t ν ε : Finset (ZMod N) → _ → _) = fun X Y => f X Y + g X Y := by
    funext X Y
    unfold f g
    split <;> simp
  have hb : 0 ≤ principalCost m j t ν ε := by unfold principalCost;positivity
  have hf : ∀ X Y, f X Y ≤ principalCost m j t ν ε := by
    intro X Y
    unfold f
    split
    · exact principal_bound _ _ _ _ _ _ _ (by assumption)
    exact hb
  rw [he]
  simp only [cycles,walk_add,sum_add_distrib]
  exact add_le_add (cycles_uniform f hb hf hm) le_rfl

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real Classical Filter
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {d : ℝ}

def charge (N m j : ℕ) [NeZero N] (t ν ε : ℝ) :=
  (3*(N:ℝ))^m * principalCost m j t ν ε + remainder N m j t ν ε

theorem OrbitGuard.trace_interval {guard : ℕ → Finset (ZMod N) → Prop}
    {τ err : ℕ → ℝ} {Nlog η jump : ℝ} {h j : ℕ}
    (hG : OrbitGuard guard τ err Nlog η jump h j) (hd : 0 < d)
    (k : ℕ) (hk : 0 < k) (hm : 4*(2*k) ≤ h) {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ)
    (hr : ∀ s, guard j s → (ordinarySet s).Nonempty ∧
      ∀ i ∈ ordinarySet s, b ≤ graphDegree s i/d) :
    let p := restricted guard (fun _ => 1) j 0 ∅
    let t := (restricted guard (fun s => graphTrace s d (2*k)) j 0 ∅ - b^(2*k)*p) / δ^(2*k)
    let U := charge N (2*k) j (τ j) (-Nlog + η + 3*h*jump) (∑ i ∈ range j, err i)
    0 ≤ t ∧ t ≤ (U/d^(2*k) - b^(2*k)*p) / δ^(2*k) := by
  intro p t U
  constructor
  · apply div_nonneg _ (by positivity)
    apply sub_nonneg.mpr
    unfold p
    rw [← restricted_scale]
    apply restricted_last
    intro s hs
    rw [zero_add] at hs
    obtain ⟨hn,hw⟩ := hr s hs
    rw [mul_one]
    exact graphTrace_base hn hd hb hw k
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sub_le_sub _ le_rfl
  rw [le_div_iff₀ (by positivity : 0 < d^(2*k)),mul_comm]
  exact (hG.trace_bound hd (2*k) hm).trans (cycles_split N _ _ _ _ _ (by omega))

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter
noncomputable section

theorem bennett_of_cycles
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ) (C : ∀ k, Finset (Residues k) → ℝ)
    (b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (hpar : ∀ᶠ k in Filter.atTop, 0 ≤ b k ∧ 0 < δ k)
    (z : ℕ → ℝ) (hz : Filter.Tendsto z Filter.atTop (nhds 0))
    (hcycles : ∀ᶠ k in Filter.atTop, ∃ (τ err : ℕ → ℝ) (Nlog η jump : ℝ) (h : ℕ),
      OrbitGuard (trackingGuard r g k) τ err Nlog η jump h (cutoff r k) ∧
      0 < w k ∧ 4*(2*w k) ≤ h ∧
      (charge (2*(k+1)) (2*w k) (cutoff r k) (τ (cutoff r k))
         (-Nlog + η + 3*h*jump) (∑ i ∈ range (cutoff r k), err i) / d k^(2*w k) -
       b k^(2*w k)*restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅) /
       δ k^(2*w k) ≤ z k)
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in Filter.atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hbad : Filter.Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅)
      Filter.atTop (nhds 0))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      4 ≤ Real.log (1+d k) ∧
      ∃ (ρ Z : ℝ) (B : TraceHost t (d k) ρ Z (b k) (δ k) (w k)),
        d k / M k * Real.exp 2 * 2 ≤ 1 ∧ scalarGrid ρ (d k / M k) (M k) ≤ Z ∧
        (((ordinarySet t).card : ℝ)^B.p⁻¹+1) *
          (B.ε * Real.exp ((3*Real.exp (2+B.radius)*B.κ)*Z)) ≤ 1 ∧
        C k t = 2*Real.exp (2+B.radius) ∧
        ∃ a : ℕ, 8*(2*Real.exp (2+B.radius))^2*(B.E+B.D*beta (d k) (M k)) ≤ ((a:ℝ)+1)*d k ∧
          (1/2:ℝ)^(depth k) * (1+d k)^(a+2) ≤ 1/(16*d k))
    (hl : ∀ᶠ k in Filter.atTop, 0 < d k ∧
      restricted (trackingGuard r g k)
        (badRate (fun s => graphCharge (d k) (C k s) (M k) (depth k) s))
        (cutoff r k) 0 ∅ ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_expected_trace r p d g depth M C b δ w hpar ?_ hr hsmall hscale hsize
    hbad hc hl
  have hh : ∀ᶠ k in Filter.atTop,
      let t := (restricted (trackingGuard r g k) (fun s => graphTrace s (d k) (2*w k))
          (cutoff r k) 0 ∅ -
        b k^(2*w k)*restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅) /
        δ k^(2*w k)
      0 ≤ t ∧ t ≤ z k := by
    filter_upwards [hcycles,hpar,hl,hc] with k hcy hb hd hst
    obtain ⟨τ,err,Nlog,η,jump,h,hG,hw,hm,hz'⟩ := hcy
    have ht := hG.trace_interval hd.1 (w k) hw hm hb.1 hb.2 (by
      intro s hs
      obtain ⟨_,_,_,ρ,Z,B,_⟩ := hst s hs
      exact ⟨B.nonempty,fun i hi => (B.rows i hi).1⟩)
    exact ⟨ht.1,ht.2.trans hz'⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2)

end
end Response.SumFree

namespace Response.SumFree.Protected
open Finset Real Classical
noncomputable section
variable {N : ℕ} [NeZero N]

abbrev History (N : ℕ) := List (ZMod N × ZMod N)

def route : ℕ → ZMod N → ZMod N → (History N → ℝ) → ℝ
  | 0, x, y, f => if x = y then f [] else 0
  | m+1, x, y, f => ∑ z ∈ univ.erase x, ∑ w ∈ steps x z,
      route m z y (fun p => f ((x,w)::p))

def tours (m : ℕ) (f : History N → ℝ) := ∑ x : ZMod N, route m x x f

def chosen (p : History N) := (p.map Prod.snd).toFinset
def vertices (p : History N) := (p.map Prod.fst).toFinset

theorem route_walk (m : ℕ) (x y : ZMod N) (f : Finset (ZMod N) → Finset (ZMod N) → ℝ)
    (X Y : Finset (ZMod N)) :
    walk f m X Y x y = route m x y (fun p => f (X ∪ chosen p) (Y ∪ vertices p)) := by
  induction m generalizing x X Y with
  | zero => simp [walk,route,chosen,vertices]
  | succ m ih => simp only [walk,route,ih,chosen,vertices,List.map_cons,List.toFinset_cons,
      insert_union,union_insert]

theorem cycles_tours (m : ℕ) (f : Finset (ZMod N) → Finset (ZMod N) → ℝ) :
    cycles f m = tours m (fun p => f (chosen p) (vertices p)) := by
  simp [cycles,tours,route_walk]

theorem route_mono (m : ℕ) (x y : ZMod N) {f g : History N → ℝ}
    (h : ∀ p, p.length = m → f p ≤ g p) : route m x y f ≤ route m x y g := by
  induction m generalizing x f g with
  | zero =>
    simp only [route]
    split
    · exact h _ rfl
    exact le_rfl
  | succ m ih =>
    simp only [route]
    exact sum_le_sum (fun z _ => sum_le_sum (fun w _ =>
      ih z (fun p hp => h ((x,w)::p) (by simp [hp]))))

theorem route_zero (m : ℕ) (x y : ZMod N) : route m x y (fun _ => 0) = 0 := by
  induction m generalizing x <;> simp [route, *]

theorem route_sum {ι : Type} (S : Finset ι) (m : ℕ) (x y : ZMod N) (f : ι → History N → ℝ) :
    route m x y (fun p => ∑ i ∈ S, f i p) = ∑ i ∈ S, route m x y (f i) := by
  induction m generalizing x f with
  | zero => simp only [route];split <;> simp
  | succ m ih =>
    simp only [route,ih]
    rw [sum_comm (s := S)]
    exact sum_congr rfl (fun _ _ => sum_comm)

theorem route_scale (m : ℕ) (x y : ZMod N) (f : History N → ℝ) (a : ℝ) :
    route m x y (fun p => a * f p) = a * route m x y f := by
  induction m generalizing x f with
  | zero => simp only [route];split <;> simp
  | succ m ih => simp only [route,ih,mul_sum]

theorem tours_sum {ι : Type} (S : Finset ι) (m : ℕ) (f : ι → History N → ℝ) :
    tours m (fun p => ∑ i ∈ S, f i p) = ∑ i ∈ S, tours m (f i) := by
  simp only [tours,route_sum]
  exact sum_comm

theorem tours_scale (m : ℕ) (f : History N → ℝ) (a : ℝ) :
    tours m (fun p => a * f p) = a * tours m f := by
  simp only [tours,route_scale,mul_sum]

theorem tours_mono (m : ℕ) {f g : History N → ℝ}
    (h : ∀ p, p.length = m → f p ≤ g p) : tours m f ≤ tours m g :=
  sum_le_sum (fun _ _ => route_mono m _ _ h)

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical
noncomputable section
variable {N : ℕ} [NeZero N] (P : ZMod N × ZMod N → Prop)

def misses (p : History N) := (p.filter (fun e => decide (¬ P e))).length
def allow (k : ℕ) (p : History N) : ℝ := if misses P p ≤ k then 1 else 0
def hits (x z : ZMod N) : ℝ := ((steps x z).filter (fun w => P (x,w))).card

omit [NeZero N] in
theorem hits_nonneg (x z : ZMod N) : 0 ≤ hits P x z := by unfold hits;positivity

theorem route_nonneg (m : ℕ) (x y : ZMod N) (k : ℕ) :
    0 ≤ route m x y (allow P k) := by
  rw [← route_zero m x y]
  apply route_mono
  intro p _
  unfold allow
  split <;> norm_num

theorem route_next (m : ℕ) (x y : ZMod N) :
    route (m+1) x y (allow P 0) ≤ ∑ z, hits P x z * route m z y (allow P 0) := by
  rw [route]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.erase x))
    (fun z _ _ => mul_nonneg (hits_nonneg P x z) (route_nonneg P m z y 0)))
  apply sum_le_sum
  intro z _
  unfold hits
  rw [← nsmul_eq_mul,← sum_const, sum_filter]
  apply sum_le_sum
  intro w _
  split
  next hp =>
    exact route_mono _ _ _ (fun p _ => by simp [allow,misses,hp])
  next hp =>
    rw [← route_zero m z y]
    exact route_mono _ _ _ (fun p _ => by simp [allow,misses,hp])

theorem route_one (m : ℕ) (x y : ZMod N) :
    route (m+1) x y (allow P 1) ≤
      (∑ z, hits P x z * route m z y (allow P 1)) + 3 * ∑ z, route m z y (allow P 0) := by
  rw [route,mul_sum,← sum_add_distrib]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.erase x)) (fun z _ _ =>
    add_nonneg (mul_nonneg (hits_nonneg P x z) (route_nonneg P m z y 1))
      (mul_nonneg (by norm_num) (route_nonneg P m z y 0))))
  apply sum_le_sum
  intro z _
  unfold hits
  rw [← nsmul_eq_mul,← sum_const, sum_filter]
  have h := steps_sum_le x z (route_nonneg P m z y 0) (fun _ => route m z y (allow P 0))
    (fun _ => le_rfl)
  apply le_trans _ (add_le_add le_rfl h)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  split
  next hp =>
    apply le_add_of_le_of_nonneg _ (route_nonneg P m z y 0)
    exact route_mono _ _ _ (fun p _ => by simp [allow,misses,hp])
  next hp =>
    rw [zero_add]
    exact route_mono _ _ _ (fun p _ => by simp [allow,misses,hp])

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical
noncomputable section
variable {N : ℕ} [NeZero N] {P : ZMod N × ZMod N → Prop} {C : ℝ}

theorem route_columns (hc : 0 ≤ C) (hcol : ∀ z, ∑ x, hits P x z ≤ C)
    (m : ℕ) (y : ZMod N) : ∑ x, route m x y (allow P 0) ≤ C^m := by
  induction m with
  | zero => simp [route,allow,misses]
  | succ m ih =>
    apply (sum_le_sum (fun x _ => route_next P m x y)).trans
    rw [sum_comm,pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_left ih hc)
    rw [mul_sum]
    apply sum_le_sum
    intro z _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol z) (route_nonneg _ _ _ _ _)

theorem route_gap (hc : 1 ≤ C) (hrow : ∀ x, ∑ z, hits P x z ≤ C)
    (hcol : ∀ z, ∑ x, hits P x z ≤ C) (m : ℕ) (x y : ZMod N) :
    route m x y (allow P 1) ≤ (1+3*(m:ℝ))*C^m := by
  have hn : 0 ≤ C := le_trans zero_le_one hc
  induction m generalizing x with
  | zero => simp [route,allow,misses];split <;> norm_num
  | succ m ih =>
    apply (route_one P m x y).trans
    have h := sum_le_sum (s := univ) (fun z _ =>
      mul_le_mul_of_nonneg_left (ih z) (hits_nonneg P x z))
    rw [← sum_mul] at h
    have hh := h.trans (mul_le_mul_of_nonneg_right (hrow x) (by positivity))
    have hg := (route_columns hn hcol m y).trans
      (show C^m ≤ C^(m+1) from pow_le_pow_right₀ hc (by omega))
    apply (add_le_add hh (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 3))).trans
    exact le_of_eq (by push_cast;ring)

theorem tours_all (hc : 0 ≤ C) (hcol : ∀ z, ∑ x, hits P x z ≤ C)
    (m : ℕ) : tours m (allow P 0) ≤ (N:ℝ) * C^m := by
  have h : ∀ x : ZMod N, route m x x (allow P 0) ≤ C^m := fun x =>
    (single_le_sum (f := fun z => route m z x (allow P 0))
      (fun _ _ => route_nonneg _ _ _ _ _) (mem_univ x)).trans (route_columns hc hcol m x)
  apply (sum_le_sum (s := univ) (fun x _ => h x)).trans
  simp [ZMod.card]

theorem tours_gap (hc : 1 ≤ C) (hrow : ∀ x, ∑ z, hits P x z ≤ C)
    (hcol : ∀ z, ∑ x, hits P x z ≤ C) (m : ℕ) :
    tours m (allow P 1) ≤ (N:ℝ) * ((1+3*(m:ℝ))*C^m) := by
  apply (sum_le_sum (s := univ) (fun x _ => route_gap hc hrow hcol m x x)).trans
  simp [ZMod.card]

def vertexTest (V : Finset (ZMod N)) (e : ZMod N × ZMod N) := e.1 ∈ V

theorem tours_vertices (V : Finset (ZMod N)) {m : ℕ} (hm : 0 < m) :
    tours m (allow (vertexTest V) 0) ≤ (3*(V.card:ℝ))^m := by
  let P := vertexTest V
  have h : ∀ x z, hits P x z ≤ if x ∈ V then 3 else 0 := by
    intro x z
    split
    next hx =>
      have hb := steps_card x z
      simp [hits,P,vertexTest,hx]
      exact_mod_cast hb
    next hx => simp [hits,P,vertexTest,hx]
  have hcol : ∀ z, ∑ x, hits P x z ≤ 3*(V.card:ℝ) := by
    intro z
    apply (sum_le_sum (s := univ) (fun x _ => h x z)).trans
    simp [mul_comm]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hu : ∀ x, route (m+1) x x (allow P 0) ≤
      (if x ∈ V then 3 else 0) * (3*(V.card:ℝ))^m := by
    intro x
    apply (route_next P m x x).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (route_columns (by positivity) hcol m x)
      (by split <;> norm_num))
    rw [mul_sum]
    exact sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right (h x z) (route_nonneg _ _ _ _ _))
  apply (sum_le_sum (s := univ) (fun x _ => hu x)).trans
  rw [← sum_mul,pow_succ']
  simp [mul_comm]

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical
noncomputable section
variable {N : ℕ} [NeZero N]

def witnessTest (W : Finset (ZMod N)) (e : ZMod N × ZMod N) := e.2 ∈ W

omit [NeZero N] in
theorem steps_exchange {x y z : ZMod N} (h : z ∈ steps x y) : y ∈ steps x z := by
  simp only [steps,mem_insert,mem_singleton] at h ⊢
  rcases h with rfl|rfl|rfl
  · right;right;abel
  · right;left;abel
  · left;abel

omit [NeZero N] in
theorem steps_symm (x y : ZMod N) : steps x y = steps y x := by
  ext z
  simp only [steps,mem_insert,mem_singleton,add_comm y x]
  tauto

omit [NeZero N] in
theorem witness_hits (W : Finset (ZMod N)) (x z : ZMod N) :
    hits (witnessTest W) x z = ∑ w ∈ W, if z ∈ steps x w then 1 else 0 := by
  have h : (steps x z).filter (fun w => witnessTest W (x,w)) =
      W.filter (fun w => z ∈ steps x w) := by
    ext w
    rw [mem_filter,mem_filter]
    exact ⟨fun h => ⟨h.2,steps_exchange h.1⟩,fun h => ⟨steps_exchange h.2,h.1⟩⟩
  rw [hits,h,← sum_filter]
  simp

theorem witness_rows (W : Finset (ZMod N)) (x : ZMod N) :
    ∑ z, hits (witnessTest W) x z ≤ 3*(W.card:ℝ) := by
  simp only [witness_hits]
  rw [sum_comm]
  have h : ∀ w, (∑ z, if z ∈ steps x w then (1:ℝ) else 0) ≤ 3 := by
    intro w
    simp
    exact_mod_cast steps_card x w
  apply (sum_le_sum (s := W) (fun w _ => h w)).trans
  simp [mul_comm]

theorem witness_cols (W : Finset (ZMod N)) (z : ZMod N) :
    ∑ x, hits (witnessTest W) x z ≤ 3*(W.card:ℝ) := by
  apply le_trans _ (witness_rows W z)
  apply sum_le_sum
  intro x _
  rw [hits,hits,steps_symm x z]
  exact le_rfl

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical
noncomputable section
variable {N : ℕ} [NeZero N]

def representative (x : ZMod N) := if x.val ≤ (-x).val then x else -x
def orbits (X : Finset (ZMod N)) := (X.filter (fun x => x ≠ -x)).image representative
def signs (U : Finset (ZMod N)) := U ∪ U.image Neg.neg
def fixed (N : ℕ) [NeZero N] := univ.filter (fun x : ZMod N => x = -x)
def palette (U : Finset (ZMod N)) := signs U ∪ fixed N

theorem rep_neg (x : ZMod N) : representative (-x) = representative x := by
  simp only [representative,neg_neg]
  split <;> split
  · exact ZMod.val_injective _ (by omega)
  · exact rfl
  · exact rfl
  · omega

omit [NeZero N] in
theorem self_signs {x : ZMod N} {U : Finset (ZMod N)} (h : representative x ∈ U) :
    x ∈ signs U := by
  rw [signs,mem_union]
  unfold representative at h
  split at h
  · exact Or.inl h
  exact Or.inr (mem_image.mpr ⟨_,h,neg_neg x⟩)

theorem self_palette {x : ZMod N} {U : Finset (ZMod N)}
    (h : x ≠ -x → representative x ∈ U) : x ∈ palette U := by
  by_cases he : x = -x
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  exact mem_union_left _ (self_signs (h he))

omit [NeZero N] in
theorem orbit_mem {x : ZMod N} {X : Finset (ZMod N)}
    (hx : x ∈ X) (he : x ≠ -x) : representative x ∈ orbits X :=
  mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩,rfl⟩

omit [NeZero N] in
theorem orbits_card (X : Finset (ZMod N)) : (orbits X).card ≤ X.card :=
  card_image_le.trans (card_filter_le _ _)

omit [NeZero N] in
theorem signs_card (U : Finset (ZMod N)) : (signs U).card ≤ 2*U.card := by
  unfold signs
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem fixed_card (N : ℕ) [NeZero N] : (fixed N).card ≤ 2 := by
  apply le_trans _ (congruence_count (N := N) 2 (by omega) 0)
  apply card_le_card
  intro x hx
  have h := (mem_filter.mp hx).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  push_cast
  rw [two_mul,← eq_neg_iff_add_eq_zero]
  exact h

theorem palette_card (U : Finset (ZMod N)) : (palette U).card ≤ 2*U.card+2 :=
  (card_union_le _ _).trans (Nat.add_le_add (signs_card _) (fixed_card _))

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical
noncomputable section
variable {N : ℕ} [NeZero N]

def omitWitness (U : Finset (ZMod N)) (u : ZMod N) :=
  witnessTest (palette (U.erase u))

omit [NeZero N] in
theorem misses_zero {P : ZMod N × ZMod N → Prop} (p : History N)
    (h : ∀ e ∈ p, P e) : misses P p = 0 := by
  unfold misses
  rw [List.filter_eq_nil_iff.mpr]
  · exact rfl
  intro e he
  simp [h e he]

omit [NeZero N] in
theorem mem_chosen {p : History N} {e : ZMod N × ZMod N} (h : e ∈ p) : e.2 ∈ chosen p :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

omit [NeZero N] in
theorem mem_vertices {p : History N} {e : ZMod N × ZMod N} (h : e ∈ p) : e.1 ∈ vertices p :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem misses_total (U : Finset (ZMod N)) (p : History N)
    (h : ∀ e ∈ p, e.2 ≠ -e.2 → representative e.2 ∈ U) :
    (∑ u ∈ U, misses (omitWitness U u) p) ≤ p.length := by
  induction p with
  | nil => simp [misses]
  | cons e p ih =>
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have he : ∀ u ∈ U, misses (omitWitness U u) (e::p) ≤
        misses (omitWitness U u) p + if representative e.2 = u then 1 else 0 := by
      intro u _
      by_cases heq : representative e.2 = u
      · simp only [heq,ite_true,misses,List.filter_cons]
        split <;> simp
      have hg : omitWitness U u e := self_palette (fun hn =>
        mem_erase.mpr ⟨heq,h e (List.mem_cons_self) hn⟩)
      simp [misses,hg,heq]
    apply (sum_le_sum he).trans
    rw [sum_add_distrib,List.length_cons]
    apply Nat.add_le_add ht
    simp only [sum_ite_eq]
    split <;> omega

theorem one_gap (p : History N) (hl : p.length < 2*(orbits (chosen p)).card) :
    ∃ U : Finset (ZMod N), U.card+1 = (orbits (chosen p)).card ∧
      misses (witnessTest (palette U)) p ≤ 1 := by
  let V := orbits (chosen p)
  have ht := misses_total V p (fun _ he hn => orbit_mem (mem_chosen he) hn)
  have h : ∃ u ∈ V, misses (omitWitness V u) p ≤ 1 := by
    by_contra! hn
    have he := sum_le_sum (s := V) (fun u hu =>
      (show 2 ≤ misses (omitWitness V u) p from hn u hu))
    rw [sum_const,smul_eq_mul,mul_comm] at he
    exact (not_lt.mpr (he.trans ht)) hl
  obtain ⟨u,hu,he⟩ := h
  exact ⟨V.erase u,card_erase_add_one hu,he⟩

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical
noncomputable section
variable {N : ℕ} [NeZero N]

def shape (k l : ℕ) (p : History N) : Prop :=
  possible (chosen p) (vertices p) ∧
  (orbits (vertices p)).card = k ∧ (orbits (chosen p)).card = l

def mass (k l : ℕ) (p : History N) : ℝ := if shape k l p then 1 else 0

def complexity (m : ℕ) := (1+3*(m:ℝ))*(6*m+6)^m

def dimension (m k l : ℕ) := min k (if 2*l ≤ m then l+1 else l)

theorem shape_cover (m k l a gap : ℕ) (P : Finset (ZMod N) → ZMod N × ZMod N → Prop)
    {C : ℝ} (hc : 0 ≤ C)
    (cover : ∀ p, p.length = m → shape k l p → ∃ U : Finset (ZMod N), U.card = a ∧ misses (P U) p ≤ gap)
    (count : ∀ U : Finset (ZMod N), U.card = a → tours m (allow (P U) gap) ≤ C) :
    tours (N := N) m (mass k l) ≤ (N:ℝ)^a*C := by
  let S : Finset (Finset (ZMod N)) := univ.powersetCard a
  have hs : (S.card:ℝ) ≤ (N:ℝ)^a := by
    simp only [S,card_powersetCard,card_univ,ZMod.card]
    exact_mod_cast Nat.choose_le_pow N a
  let f := fun U => allow (P U) gap
  have h : tours (N := N) m (mass k l) ≤ tours m (fun p => ∑ U ∈ S, f U p) := by
    apply tours_mono
    intro p hp
    have hn : ∀ U ∈ S, 0 ≤ f U p := by
      intro U _
      unfold f allow
      split <;> norm_num
    unfold mass
    split
    next ht =>
      obtain ⟨U,hu,he⟩ := cover p hp ht
      have hm : U ∈ S := mem_powersetCard.mpr ⟨subset_univ _,hu⟩
      have hf : f U p = 1 := by simp [f,allow,he]
      exact hf.symm.le.trans (single_le_sum hn hm)
    exact sum_nonneg hn
  rw [tours_sum] at h
  apply (h.trans (sum_le_sum (fun U hu => count U (mem_powersetCard.mp hu).2))).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs hc

theorem shape_vertices {m k : ℕ} (l : ℕ) (hm : 0 < m) (hk : k ≤ m) :
    tours (N := N) m (mass k l) ≤ (N:ℝ)^k*complexity m := by
  refine shape_cover m k l k 0 (fun U => vertexTest (signs U))
    (by unfold complexity;positivity) ?_ ?_
  · intro p _ hp
    refine ⟨orbits (vertices p),hp.2.1,?_⟩
    apply le_of_eq
    apply misses_zero
    intro e he
    have h := mem_vertices he
    exact self_signs (orbit_mem h (hp.1 _ h).1)
  intro U hu
  apply (tours_vertices (signs U) hm).trans
  have h : 3*((signs U).card:ℝ) ≤ 6*m+6 := by
    have h₁ := signs_card U
    exact_mod_cast (show 3*(signs U).card ≤ 6*m+6 by omega)
  unfold complexity
  exact (pow_le_pow_left₀ (by positivity) h m).trans
    (le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m]))

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical
noncomputable section
variable {N : ℕ} [NeZero N]

theorem palette_size {m : ℕ} {U : Finset (ZMod N)} (h : U.card ≤ m) :
    3*((palette U).card:ℝ) ≤ 6*m+6 := by
  have h₁ := palette_card U
  exact_mod_cast (show 3*(palette U).card ≤ 6*m+6 by omega)

theorem shape_witnesses {m l : ℕ} (k : ℕ) (hl : l ≤ m) :
    tours (N := N) m (mass k l) ≤ (N:ℝ)^(l+1)*complexity m := by
  rw [pow_succ,mul_assoc]
  refine shape_cover m k l l 0 (fun U => witnessTest (palette U))
    (by unfold complexity;positivity) ?_ ?_
  · intro p _ hp
    refine ⟨orbits (chosen p),hp.2.2,?_⟩
    apply le_of_eq
    apply misses_zero
    intro e he
    exact self_palette (orbit_mem (mem_chosen he))
  intro U hu
  have hcol := fun z => (witness_cols (palette U) z).trans (palette_size (hu.le.trans hl))
  apply (tours_all (by positivity) hcol m).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])

theorem shape_one_gap {m l : ℕ} (k : ℕ) (hl : l ≤ m) (h : m < 2*l) :
    tours (N := N) m (mass k l) ≤ (N:ℝ)^l*complexity m := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  rw [pow_succ,mul_assoc]
  refine shape_cover m k (a+1) a 1 (fun U => witnessTest (palette U))
    (by unfold complexity;positivity) ?_ ?_
  · intro p hm hp
    obtain ⟨U,hu,he⟩ := one_gap p (by rw [hm,hp.2.2];exact h)
    rw [hp.2.2] at hu
    exact ⟨U,by omega,he⟩
  intro U hu
  have hsize := palette_size (U := U) (m := m) (by omega)
  have hrow := fun z => (witness_rows (palette U) z).trans hsize
  have hcol := fun z => (witness_cols (palette U) z).trans hsize
  exact tours_gap (by linarith [Nat.cast_nonneg (α := ℝ) m]) hrow hcol m

theorem shape_count {m k l : ℕ} (hm : 0 < m) (hk : k ≤ m) (hl : l ≤ m) :
    tours (N := N) m (mass k l) ≤ (N:ℝ)^(dimension m k l)*complexity m := by
  unfold dimension
  rcases min_choice k (if 2*l ≤ m then l+1 else l) with h|h
  · rw [h]
    exact shape_vertices l hm hk
  rw [h]
  split
  · exact shape_witnesses k hl
  next he => exact shape_one_gap k hl (by omega)

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical
noncomputable section
variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem sign_mem {x : ZMod N} {X : Finset (ZMod N)} :
    x ∈ signs X ↔ x ∈ X ∨ -x ∈ X := by
  simp only [signs,mem_union,mem_image]
  constructor
  · rintro (hx|⟨y,hy,rfl⟩)
    · exact Or.inl hx
    exact Or.inr (by simpa using hy)
  rintro (hx|hx)
  · exact Or.inl hx
  exact Or.inr ⟨_,hx,neg_neg x⟩

theorem orbit_property {x : ZMod N} {X : Finset (ZMod N)} (h : x ∈ orbits X) :
    x ∈ signs X ∧ x ≠ -x ∧ representative x = x := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  obtain ⟨hy,hn⟩ := mem_filter.mp hy
  have he : representative y = y ∨ representative y = -y := by
    unfold representative
    split <;> simp
  rcases he with he|he
  · rw [he]
    exact ⟨sign_mem.mpr (Or.inl hy),hn,he⟩
  rw [he]
  refine ⟨sign_mem.mpr (Or.inr (by simpa using hy)),by simpa using Ne.symm hn,?_⟩
  exact (rep_neg y).trans he

theorem orbits_disjoint (X : Finset (ZMod N)) :
    Disjoint (orbits X) ((orbits X).image Neg.neg) := by
  apply disjoint_left.mpr
  intro x hx h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  have h₁ := orbit_property hx
  have h₂ := orbit_property hy
  exact h₂.2.1 (h₂.2.2.symm.trans ((rep_neg y).symm.trans h₁.2.2))

theorem orbits_double (X : Finset (ZMod N)) : 2*(orbits X).card ≤ (signs X).card := by
  have h : signs (orbits X) ⊆ signs X := by
    intro x hx
    rcases sign_mem.mp hx with h|h
    · exact (orbit_property h).1
    have he := sign_mem.mp (orbit_property h).1
    exact sign_mem.mpr (by simpa [or_comm] using he)
  have he := card_le_card h
  rw [signs,card_union_of_disjoint (orbits_disjoint X),card_image_of_injective _ neg_injective,
    ← two_mul] at he
  exact he

omit [NeZero N] in
theorem signs_card_exact (X : Finset (ZMod N)) :
    (signs X).card + (X.filter (fun x => -x ∈ X)).card = 2*X.card := by
  have he : X ∩ X.image Neg.neg = X.filter (fun x => -x ∈ X) := by
    ext x
    simp only [mem_inter,mem_filter,mem_image]
    exact ⟨fun ⟨hx,y,hy,he⟩ => ⟨hx,by rw [← he,neg_neg];exact hy⟩,
      fun h => ⟨h.1,_,h.2,neg_neg x⟩⟩
  unfold signs
  rw [← he,card_union_add_card_inter,card_image_of_injective _ neg_injective,two_mul]

omit [NeZero N] in
theorem coeff_exact (X : Finset (ZMod N)) :
    coeff X ∅ = (X.card:ℝ)+(signs X).card := by
  have he : ∀ y ∈ X, orbitWeight X ∅ y = 3 - if -y ∈ X then 1 else 0 := by
    intro y _
    unfold orbitWeight
    split <;> norm_num
  unfold coeff
  rw [sum_congr rfl he,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_boole]
  have hh := signs_card_exact X
  have h : ((signs X).card:ℝ)+(X.filter (fun x => -x ∈ X)).card = 2*X.card := by
    exact_mod_cast hh
  linarith

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical Real
noncomputable section
variable {N : ℕ} [NeZero N] {X Y : Finset (ZMod N)}

omit [NeZero N] in
theorem possible.disjoint (h : possible X Y) : Disjoint X Y :=
  disjoint_left.mpr (fun y hx hy => (h y hy).2.1 hx)

omit [NeZero N] in
theorem possible.coefficients (h : possible X Y) :
    orbitCoeff X Y ∅ = (X.card:ℝ)+(signs X).card+(Y.card+(signs Y).card:ℝ) := by
  have he : orbitCoeff X Y ∅ = coeff (X ∪ Y) ∅ := by simp [orbitCoeff,pending,coeff]
  rw [he,coeff_union,coeff_exact,coeff_exact]
  intro x hx y hy
  have hn := h y hy
  exact ⟨fun he => hn.2.1 (he ▸ hx),fun he => hn.2.2.1 (by rw [← he,neg_neg];exact hx)⟩

theorem possible.lower (h : possible X Y) :
    (X.card:ℝ)+2*(orbits X).card+3*(orbits Y).card ≤ orbitCoeff X Y ∅ := by
  rw [h.coefficients]
  have hx : 2*((orbits X).card:ℝ) ≤ (signs X).card := by exact_mod_cast orbits_double X
  have hy : 2*((orbits Y).card:ℝ) ≤ (signs Y).card := by exact_mod_cast orbits_double Y
  have hy' : ((orbits Y).card:ℝ) ≤ Y.card := by exact_mod_cast orbits_card Y
  linarith

theorem maximal_orbits {m : ℕ} (h : X.card ≤ m) (he : (orbits X).card = m) :
    X.card = m ∧ ∀ y ∈ X, -y ∉ X := by
  have h₁ := signs_card_exact X
  have h₂ := orbits_double X
  refine ⟨by omega,?_⟩
  intro y hy ho
  have hpos : 0 < (X.filter (fun x => -x ∈ X)).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,ho⟩⟩
  omega

omit [NeZero N] in
theorem history_sizes (p : History N) :
    (chosen p).card ≤ p.length ∧ (vertices p).card ≤ p.length := by
  constructor
  · simpa [chosen] using (p.map Prod.snd).toFinset_card_le
  simpa [vertices] using (p.map Prod.fst).toFinset_card_le

theorem shape_principal {m : ℕ} {p : History N} (hp : p.length = m) (h : shape m m p) :
    principal m (chosen p) (vertices p) := by
  obtain ⟨hx,hx'⟩ := maximal_orbits ((history_sizes p).1.trans hp.le) h.2.2
  obtain ⟨hy,hy'⟩ := maximal_orbits ((history_sizes p).2.trans hp.le) h.2.1
  refine ⟨hx,hy,by rw [card_union_of_disjoint h.1.disjoint,hx,hy,two_mul],?_⟩
  intro x hs hn
  rcases mem_union.mp hs with hs|hs <;> rcases mem_union.mp hn with hn|hn
  · exact hx' x hs hn
  · exact (h.1 _ hn).2.2.1 (by simpa using hs)
  · exact (h.1 _ hs).2.2.1 hn
  exact hy' x hs hn

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical Real
noncomputable section
variable {N : ℕ} [NeZero N] {X Y : Finset (ZMod N)}

def price (m k l j : ℕ) (t ν ε : ℝ) :=
  (j:ℝ)^l * exp (ε + l*ν - 3*k*t) * (1+(j:ℝ)*exp (ν+2*t))^(2*m)

theorem possible.table_bound (h : possible X Y) (j : ℕ) {t ν : ℝ} (ε : ℝ)
    (ht : 0 ≤ t) (hj : (j:ℝ)*exp (ν+2*t) ≤ 1) :
    table X Y j t ν ε ≤
      (j:ℝ)^(orbits X).card * exp (ε + (orbits X).card*ν - 3*(orbits Y).card*t) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (orbits_card X)
  have hh : ((j:ℝ)*exp (ν+2*t))^u ≤ 1 := pow_le_one₀ (by positivity) hj
  rw [mul_pow,← exp_nat_mul] at hh
  apply le_trans _ (mul_le_of_le_one_right (by positivity) hh)
  unfold table
  rw [mul_mul_mul_comm,← pow_add,← exp_add,← hu]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have hd := h.lower
  rw [hu,Nat.cast_add] at hd ⊢
  nlinarith [mul_le_mul_of_nonneg_right hd ht]

theorem possible.price_bound (h : possible X Y) (j : ℕ) {t ν : ℝ} (ε : ℝ)
    (ht : 0 ≤ t) (hj : (j:ℝ)*exp (ν+2*t) ≤ 1) {m : ℕ} (hx : X.card ≤ m) (hy : Y.card ≤ m) :
    cycleWeight j t ν ε X Y ≤ price m (orbits Y).card (orbits X).card j t ν ε := by
  have hb : (missing (X ∪ Y)).card ≤ 2*m := by
    apply (card_le_card (sdiff_subset : missing (X ∪ Y) ⊆ (X ∪ Y).image Neg.neg)).trans
    exact card_image_le.trans ((card_union_le X Y).trans (by omega))
  unfold cycleWeight price
  simp only [h,ite_true]
  exact mul_le_mul (h.table_bound j ε ht hj)
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hb)
    (by positivity) (by positivity)

def shapes (m : ℕ) := ((range (m+1)) ×ˢ (range (m+1))).erase (m,m)

theorem price_cover (m j : ℕ) {t ν : ℝ} (ε : ℝ)
    (ht : 0 ≤ t) (hj : (j:ℝ)*exp (ν+2*t) ≤ 1) (p : History N) (hp : p.length = m) :
    (if principal m (chosen p) (vertices p) then 0 else cycleWeight j t ν ε (chosen p) (vertices p))
    ≤ ∑ a ∈ shapes m, price m a.1 a.2 j t ν ε * mass a.1 a.2 p := by
  have hn : ∀ a ∈ shapes m, 0 ≤ price m a.1 a.2 j t ν ε * mass a.1 a.2 p := by
    intro a _
    unfold price mass
    split <;> positivity
  split
  · exact sum_nonneg hn
  next hnpr =>
    by_cases hs : possible (chosen p) (vertices p)
    · let a := ((orbits (vertices p)).card,(orbits (chosen p)).card)
      have h : shape a.1 a.2 p := ⟨hs,rfl,rfl⟩
      have hne : a ≠ (m,m) := by
        intro he
        rw [he] at h
        exact hnpr (shape_principal hp h)
      have hx := (history_sizes p).1.trans hp.le
      have hy := (history_sizes p).2.trans hp.le
      have ha : a ∈ shapes m := mem_erase.mpr ⟨hne,mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le ((orbits_card _).trans hy)),
         mem_range.mpr (Nat.lt_succ_of_le ((orbits_card _).trans hx))⟩⟩
      apply le_trans _ (single_le_sum hn ha)
      have he : mass a.1 a.2 p = 1 := by simp [mass,h]
      rw [he,mul_one]
      exact hs.price_bound j ε ht hj hx hy
    simp only [cycleWeight,hs,ite_false]
    exact sum_nonneg hn

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical Real
noncomputable section
variable {N : ℕ} [NeZero N] {k l m j : ℕ} {t ν ε δ b : ℝ}

theorem shape_parameters (ha : (k,l) ∈ shapes m) :
    k ≤ m ∧ l ≤ m ∧ (k ≠ m ∨ l ≠ m) := by
  simp only [shapes,mem_erase,mem_product,mem_range,ne_eq,Prod.mk.injEq] at ha
  omega

theorem shape_loss (ha : (k,l) ∈ shapes m) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hgap : b+δ ≤ 1/2) (hlen : 4 + 4*δ ≤ (m:ℝ)*δ) :
    (dimension m k l:ℝ) - ((m:ℝ)+l)/2 + b*((m:ℝ)-k) ≤ -δ := by
  obtain ⟨hk,hl,hn⟩ := shape_parameters ha
  have hd : dimension m k l ≤ k := min_le_left _ _
  have he : dimension m k l ≤ l ∨ (dimension m k l ≤ l+1 ∧ 2*l ≤ m) := by
    unfold dimension
    split <;> omega
  simpa [traceExponent] using trace_exponent_loss (v := 0) (w := 0) (e := 0)
    hb hδ hgap hk hl hn hd he hlen

theorem shape_price_loss (ha : (k,l) ∈ shapes m)
    (hb : 0 ≤ b) (hδ : 0 < δ) (hgap : b+δ ≤ 1/2) (hlen : 4 + 4*δ ≤ (m:ℝ)*δ)
    (hj : 0 < j) (ht : 3*t = b*log N) (hlow : -log N/2 ≤ log j+ν) (ε : ℝ) :
    price m k l j t ν ε * (N:ℝ)^(dimension m k l) ≤
      principalCost m j t ν ε * (N:ℝ)^m * exp (-δ*log N) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hj' : 0 < (j:ℝ) := by positivity
  have h₁ := mul_le_mul_of_nonneg_right (shape_loss ha hb hδ hgap hlen)
    (log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast NeZero.one_le))
  have hl : (l:ℝ) ≤ m := by exact_mod_cast (shape_parameters ha).2.1
  have h₂ := mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hl)
  have he : (j:ℝ)^l * exp (ε+l*ν-3*k*t) * (N:ℝ)^(dimension m k l) ≤
      (j:ℝ)^m * exp (ε+m*ν-3*m*t) * (N:ℝ)^m * exp (-δ*log N) := by
    have hpow : ∀ (x : ℝ), 0 < x → ∀ n : ℕ, x^n = exp (n*log x) := fun x hx n => by rw [exp_nat_mul,exp_log hx]
    rw [hpow j hj' l,hpow N hN (dimension m k l),hpow j hj' m,hpow N hN m]
    repeat rw [← exp_add]
    apply exp_le_exp.mpr
    linarith [congrArg (fun u => u * ((m:ℝ)-k)) ht]
  unfold price principalCost
  convert mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ (1+(j:ℝ)*exp (ν+2*t))^(2*m)) using 1 <;> ring

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical Real
noncomputable section
variable {N : ℕ} [NeZero N] {m j : ℕ} {t ν δ b : ℝ}

theorem remainder_bound (hm : 0 < m) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hgap : b+δ ≤ 1/2) (hlen : 4 + 4*δ ≤ (m:ℝ)*δ)
    (hj : 0 < j) (ht : 3*t = b*log N) (hlow : -log N/2 ≤ log j+ν)
    (hupper : (j:ℝ)*exp (ν+2*t) ≤ 1) (ε : ℝ) :
    remainder N m j t ν ε ≤
      ((m:ℝ)+1)^2*(principalCost m j t ν ε * (N:ℝ)^m * exp (-δ*log N) * complexity m) := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast NeZero.one_le
  have ht' : 0 ≤ t := by linarith [mul_nonneg hb (log_nonneg hN)]
  unfold remainder
  rw [cycles_tours]
  apply (tours_mono m (price_cover m j ε ht' hupper)).trans
  rw [tours_sum]
  have h : ∀ a ∈ shapes m, tours (N := N) m
      (fun p => price m a.1 a.2 j t ν ε * mass a.1 a.2 p) ≤
      principalCost m j t ν ε * (N:ℝ)^m * exp (-δ*log N) * complexity m := by
    rintro ⟨k,l⟩ ha
    obtain ⟨hk,hl,_⟩ := shape_parameters ha
    rw [tours_scale]
    apply (mul_le_mul_of_nonneg_left (shape_count (N := N) hm hk hl)
      (by unfold price;positivity : 0 ≤ price m k l j t ν ε)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (shape_price_loss ha hb hδ hgap hlen hj ht hlow ε)
      (by unfold complexity;positivity)
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  have hn : ((shapes m).card:ℝ) ≤ ((m:ℝ)+1)^2 := by
    have hh : (shapes m).card ≤ (m+1)^2 := by
      unfold shapes
      apply (card_le_card (erase_subset _ _)).trans
      simp [sq]
    exact_mod_cast hh
  exact mul_le_mul_of_nonneg_right hn (by unfold principalCost complexity;positivity)

def momentCost (N m j : ℕ) (t ν ε δ : ℝ) :=
  principalCost m j t ν ε * (N:ℝ)^m *
    (3^m + ((m:ℝ)+1)^2*complexity m*exp (-δ*log N))

theorem charge_bound (hm : 0 < m) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hgap : b+δ ≤ 1/2) (hlen : 4 + 4*δ ≤ (m:ℝ)*δ)
    (hj : 0 < j) (ht : 3*t = b*log N) (hlow : -log N/2 ≤ log j+ν)
    (hupper : (j:ℝ)*exp (ν+2*t) ≤ 1) (ε : ℝ) :
    charge N m j t ν ε ≤ momentCost N m j t ν ε δ := by
  unfold charge momentCost
  apply (add_le_add le_rfl (remainder_bound hm hb hδ hgap hlen hj ht hlow hupper ε)).trans
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem OrbitGuard.moment {guard : ℕ → Finset (ZMod N) → Prop}
    {τ err : ℕ → ℝ} {Nlog η jump : ℝ} {h : ℕ}
    (hG : OrbitGuard guard τ err Nlog η jump h j) {d : ℝ} (hd : 0 < d)
    (hm : 0 < m) (hcard : 4*m ≤ h) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hgap : b+δ ≤ 1/2) (hlen : 4 + 4*δ ≤ (m:ℝ)*δ)
    (hj : 0 < j) (ht : 3*τ j = b*log N) (hν : ν = -Nlog + η + 3*h*jump)
    (hlow : -log N/2 ≤ log j+ν) (hupper : (j:ℝ)*exp (ν+2*τ j) ≤ 1) :
    d^m * restricted guard (fun t => graphTrace t d m) j 0 ∅ ≤
      momentCost N m j (τ j) ν (∑ i ∈ range j, err i) δ := by
  subst ν
  exact (hG.trace_bound hd m hcard).trans ((cycles_split N _ _ _ _ _ hm).trans
    (charge_bound hm hb hδ hgap hlen hj ht hlow hupper _))

end
end Response.SumFree.Protected

namespace Response.SumFree
open Finset Classical
noncomputable section
namespace Paths
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

abbrev Stream (H : Type) := ℕ → Finset H

def prepend (s : Finset H) (w : Stream H) : Stream H
  | 0 => s
  | i+1 => w i

def expect : ℕ → Finset H → (Stream H → ℝ) → ℝ
  | 0,s,f => f (fun _ => s)
  | n+1,s,f => step s (fun t => expect n t (fun w => f (prepend s w)))

theorem expect_const (n : ℕ) (s : Finset H) (a : ℝ) :
    expect n s (fun _ => a) = a := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [expect,funext (fun t => ih t)]
    exact run_const a 1 s

theorem expect_mono (n : ℕ) (s : Finset H) {f g : Stream H → ℝ}
    (h : ∀ w, f w ≤ g w) : expect n s f ≤ expect n s g := by
  induction n generalizing s f g with
  | zero => exact h _
  | succ n ih =>
    exact run_mono (fun t => ih t (fun w => h (prepend s w))) 1 s

theorem expect_linear (n : ℕ) (s : Finset H) (f g : Stream H → ℝ) (a : ℝ) :
    expect n s (fun w => f w + a*g w) = expect n s f + a*expect n s g := by
  induction n generalizing s f g with
  | zero => rfl
  | succ n ih =>
    simp only [expect,ih]
    exact run_linear _ _ a 1 s

theorem expect_scale (n : ℕ) (s : Finset H) (f : Stream H → ℝ) (a : ℝ) :
    expect n s (fun w => a*f w) = a*expect n s f := by
  simpa [expect_const] using expect_linear n s (fun _ => 0) f a

theorem expect_sum {ι : Type} (S : Finset ι) (n : ℕ) (s : Finset H)
    (f : ι → Stream H → ℝ) :
    expect n s (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, expect n s (f i) := by
  induction n generalizing s f with
  | zero => rfl
  | succ n ih =>
    simp only [expect,ih]
    exact run_sum S (fun i t => expect n t (fun w => f i (prepend s w))) 1 s

def safe (G : ℕ → Finset H → Prop) (i j : ℕ) (w : Stream H) : Prop :=
  ∀ u ≤ j, G (i+u) (w u)

omit [AddCommGroup H] [Fintype H] [DecidableEq H] in
theorem safe_succ (G : ℕ → Finset H → Prop) (i j : ℕ) (s : Finset H) (w : Stream H) :
    safe G i (j+1) (prepend s w) ↔ G i s ∧ safe G (i+1) j w := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),?_⟩
    intro u hu
    simpa [prepend,add_assoc,add_comm 1 u] using h (u+1) (by omega)
  rintro ⟨hs,hw⟩ (_|u) hu
  · exact hs
  simpa [prepend,add_assoc,add_comm 1 u] using hw u (by omega)

theorem expect_restricted (G : ℕ → Finset H → Prop) (i j n : ℕ) (h : j ≤ n)
    (s : Finset H) (f : Finset H → ℝ) :
    expect n s (fun w => if safe G i j w then f (w j) else 0) = restricted G f j i s := by
  induction j generalizing i n s with
  | zero =>
    cases n with
    | zero => simp [expect,restricted,safe]
    | succ n =>
      simp only [expect,show ∀ w, safe G i 0 (prepend s w) ↔ G i s by simp [safe,prepend],
        prepend,expect_const]
      exact run_const _ 1 s
  | succ j ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp only [expect,restricted,safe_succ,prepend]
    by_cases hs : G i s
    · simp only [hs,true_and,ite_true,ih (i+1) n (by omega)]
    simp only [hs,false_and,ite_false,expect_const]
    exact run_const 0 1 s

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical
noncomputable section
namespace Paths
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

def pass (G A : ℕ → Finset H → Prop) (j : ℕ) (w : Stream H) : Prop :=
  safe G 0 j w ∧ A j (w j)

def mark (P : Prop) : ℝ := if P then 1 else 0

def tested (G A : ℕ → Finset H → Prop) (j : ℕ) (u : ℕ) (s : Finset H) : Prop :=
  G u s ∧ (u = j → A j s)

theorem expect_bad (G A : ℕ → Finset H → Prop) (j n : ℕ) (h : j ≤ n)
    (s : Finset H) :
    expect n s (fun w => mark (¬pass G A j w)) =
      1 - restricted (tested G A j) (fun _ => 1) j 0 s := by
  have he : (fun w => mark (¬pass G A j w)) =
      (fun w => 1 + (-1:ℝ)*(if safe (tested G A j) 0 j w then 1 else 0)) := by
    funext w
    have hh : safe (tested G A j) 0 j w ↔ pass G A j w := by
      simp only [safe,tested,pass,zero_add]
      constructor
      · intro hh
        exact ⟨fun i hi => (hh i hi).1,(hh j le_rfl).2 rfl⟩
      rintro ⟨hg,ha⟩ i hi
      exact ⟨hg i hi,fun he => he.symm ▸ ha⟩
    rw [hh]
    by_cases hp : pass G A j w <;> norm_num [mark,hp]
  rw [he,expect_linear,expect_const,expect_restricted _ _ _ _ h s (fun _ => 1)]
  ring

def spent (G A : ℕ → Finset H → Prop) (D : Finset ℕ) (ω : ℕ → ℝ) (w : Stream H) :=
  ∑ j ∈ D, ω j * mark (¬pass G A j w)

theorem weighted_bad (G A : ℕ → Finset H → Prop) (n : ℕ) (s : Finset H)
    (D : Finset ℕ) (ω e : ℕ → ℝ)
    (hD : ∀ j ∈ D, j ≤ n) (hw : ∀ j ∈ D, 0 ≤ ω j)
    (h : ∀ j ∈ D, 1 - restricted (tested G A j) (fun _ => 1) j 0 s ≤ e j) :
    expect n s (fun w => mark (1 < spent G A D ω w)) ≤ ∑ j ∈ D, ω j * e j := by
  have he : ∀ w, mark (1 < spent G A D ω w) ≤ spent G A D ω w := by
    intro w
    unfold mark
    split
    next ht => exact ht.le
    exact sum_nonneg (fun j hj => mul_nonneg (hw j hj) (by unfold mark;split <;> norm_num))
  apply (expect_mono n s he).trans
  unfold spent
  rw [expect_sum]
  apply sum_le_sum
  intro j hj
  rw [expect_scale,expect_bad _ _ _ _ (hD j hj)]
  exact mul_le_mul_of_nonneg_left (h j hj) (hw j hj)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N]

def traceTest (d a δ : ℕ → ℝ) (k : ℕ → ℕ) (j : ℕ) (s : Finset (ZMod N)) : Prop :=
  graphTrace s (d j) (2*k j) - (a j)^(2*k j) ≤ (δ j)^(2*k j)

structure Moment (G : ℕ → Finset (ZMod N) → Prop) (j k : ℕ) (d a δ : ℝ) where
  τ : ℕ → ℝ
  err : ℕ → ℝ
  η : ℝ
  jump : ℝ
  h : ℕ
  b : ℝ
  g : ℝ
  guard : OrbitGuard G τ err (log N) η jump h j
  positive : 0 < d
  lower : 0 ≤ a
  threshold : 0 < δ
  degree : ∀ s, G j s → (ordinarySet s).Nonempty ∧ ∀ i ∈ ordinarySet s, a ≤ graphDegree s i/d
  half : 0 < k
  capacity : 4*(2*k) ≤ h
  scale : 0 ≤ b
  gap : 0 < g
  slack : b+g ≤ 1/2
  length : 4+4*g ≤ ((2*k:ℕ):ℝ)*g
  time : 0 < j
  exponent : 3*τ j = b*log N
  low : -log N/2 ≤ log j+(-log N+η+3*h*jump)
  high : (j:ℝ)*exp ((-log N+η+3*h*jump)+2*τ j) ≤ 1

namespace Moment
variable {G : ℕ → Finset (ZMod N) → Prop} {j k : ℕ} {d a δ : ℝ}
  (B : Moment G j k d a δ)

def cost := momentCost N (2*k) j (B.τ j) (-log N+B.η+3*B.h*B.jump)
  (∑ i ∈ range j, B.err i) B.g

def excess :=
  (B.cost / d^(2*k) - a^(2*k) * restricted G (fun _ => 1) j 0 ∅) / δ^(2*k)

theorem price :
    charge N (2*k) j (B.τ j) (-log N+B.η+3*B.h*B.jump)
      (∑ i ∈ range j, B.err i) ≤ B.cost :=
  charge_bound (by have := B.half; omega) B.scale B.gap B.slack B.length
    B.time B.exponent B.low B.high _

theorem loss :
    let ok := fun s => graphTrace s d (2*k) - a^(2*k) ≤ δ^(2*k)
    1 - restricted (fun l s => G l s ∧ (l=j → ok s)) (fun _ => 1) j 0 ∅ ≤
      1 - restricted G (fun _ => 1) j 0 ∅ + B.excess := by
  intro ok
  have ht := restricted_trace_guard G d a δ j k B.positive B.lower B.threshold B.degree
  have hm := B.guard.moment B.positive (show 0 < 2*k by have := B.half;omega) B.capacity
    B.scale B.gap B.slack B.length B.time B.exponent rfl B.low B.high
  have hd := B.positive
  have hδ := B.threshold
  have hu : restricted G (fun s => graphTrace s d (2*k)) j 0 ∅ ≤ B.cost / d^(2*k) :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm];exact hm)
  have hb := ht.trans (div_le_div_of_nonneg_right (sub_le_sub hu le_rfl)
    (pow_nonneg hδ.le (2*k)))
  unfold excess ok
  linarith

end Moment

theorem weighted_trace (G : ℕ → Finset (ZMod N) → Prop) (n : ℕ)
    (D : Finset ℕ) (ω d a δ : ℕ → ℝ) (k : ℕ → ℕ)
    (hD : ∀ j ∈ D, j ≤ n) (hw : ∀ j ∈ D, 0 ≤ ω j)
    (B : ∀ j ∈ D, Moment G j (k j) (d j) (a j) (δ j)) (e : ℕ → ℝ)
    (he : ∀ j, ∀ hj : j ∈ D,
      1 - restricted G (fun _ => 1) j 0 ∅ + (B j hj).excess ≤ e j) :
    expect n ∅ (fun w => mark (1 < spent G (traceTest d a δ k) D ω w)) ≤
      ∑ j ∈ D, ω j * e j :=
  weighted_bad G _ n ∅ D ω e hD hw (fun j hj => (B j hj).loss.trans (he j hj))

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter Paths
noncomputable section

theorem bennett_of_moments
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ) (C : ∀ k, Finset (Residues k) → ℝ)
    (b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (hpar : ∀ᶠ k in Filter.atTop, 0 ≤ b k ∧ 0 < δ k)
    (z : ℕ → ℝ) (hz : Filter.Tendsto z Filter.atTop (nhds 0))
    (hmoment : ∀ᶠ k in Filter.atTop,
      ∃ B : Moment (trackingGuard r g k) (cutoff r k) (w k) (d k) (b k) (δ k),
        B.excess ≤ z k)
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in Filter.atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hbad : Filter.Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅)
      Filter.atTop (nhds 0))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      4 ≤ Real.log (1+d k) ∧
      ∃ (ρ Z : ℝ) (B : TraceHost t (d k) ρ Z (b k) (δ k) (w k)),
        d k / M k * Real.exp 2 * 2 ≤ 1 ∧ scalarGrid ρ (d k / M k) (M k) ≤ Z ∧
        (((ordinarySet t).card : ℝ)^B.p⁻¹+1) *
          (B.ε * Real.exp ((3*Real.exp (2+B.radius)*B.κ)*Z)) ≤ 1 ∧
        C k t = 2*Real.exp (2+B.radius) ∧
        ∃ a : ℕ, 8*(2*Real.exp (2+B.radius))^2*(B.E+B.D*beta (d k) (M k)) ≤ ((a:ℝ)+1)*d k ∧
          (1/2:ℝ)^(depth k) * (1+d k)^(a+2) ≤ 1/(16*d k))
    (hl : ∀ᶠ k in Filter.atTop, 0 < d k ∧
      restricted (trackingGuard r g k)
        (badRate (fun s => graphCharge (d k) (C k s) (M k) (depth k) s))
        (cutoff r k) 0 ∅ ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_cycles r p d g depth M C b δ w hpar z hz ?_ hr hsmall hscale hsize
    hbad hc hl
  filter_upwards [hmoment] with k hk
  obtain ⟨B,hB⟩ := hk
  refine ⟨B.τ,B.err,Real.log (2*(k+1):ℕ),B.η,B.jump,B.h,B.guard,B.half,B.capacity,?_⟩
  have hd := B.positive
  have hδ := B.threshold
  exact le_trans (div_le_div_of_nonneg_right
    (sub_le_sub (div_le_div_of_nonneg_right B.price (by positivity)) le_rfl)
      (by positivity)) hB

end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Mixing
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)}

def multiplicity (s : Finset (ZMod N)) (x y : ZMod N) :=
  (((crosses (link x) s).filter (fun p => p.2 = y)).card:ℝ)

def rowCentered (s : Finset (ZMod N)) (u : ZMod N → ℝ) (x : ZMod N) :=
  ∑ a ∈ crosses (link x) s,
    if a.2 ∈ ordinarySet s then lpCenter (ordinarySet s) u a.2 else 0

theorem rowCentered_sum (s : Finset (ZMod N)) (u : ZMod N → ℝ) (x : ZMod N) :
    rowCentered s u x =
      ∑ y ∈ ordinarySet s, multiplicity s x y * lpCenter (ordinarySet s) u y := by
  let F := fun y : ZMod N => if y ∈ ordinarySet s then lpCenter (ordinarySet s) u y else 0
  have he : ∀ a ∈ crosses (link x) s, a.2 ∈ univ := fun _ _ => mem_univ _
  change (∑ a ∈ crosses (link x) s, F a.2) = _
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) he]
  have h : ∀ y, (∑ a ∈ (crosses (link x) s).filter (fun p => p.2=y), F a.2) =
      if y ∈ ordinarySet s then multiplicity s x y * lpCenter (ordinarySet s) u y else 0 := by
    intro y
    rw [sum_congr rfl (fun a ha => congrArg F (mem_filter.mp ha).2)]
    simp [F,multiplicity]
  simp only [h,← sum_filter]
  simp

theorem multiplicity_row (s : Finset (ZMod N)) (x : ZMod N) :
    ∑ y ∈ ordinarySet s, multiplicity s x y ≤ d2 (link x) s := by
  have he : ∀ a ∈ crosses (link x) s, a.2 ∈ univ := fun _ _ => mem_univ _
  have h := sum_fiberwise_of_maps_to (g := Prod.snd) he (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [d2_count,← h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)

theorem multiplicity_symm {x y : ZMod N} (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) :
    multiplicity s x y = multiplicity s y x := by
  let F := fun x y : ZMod N => (crosses (link x) s).filter (fun p => p.2 = y)
  have h : ∀ x ∈ ordinarySet s, ∀ y ∈ ordinarySet s, (F x y).card ≤ (F y x).card := by
    intro a ha b hb
    apply card_le_card_of_injOn (fun p => (p.1,a))
    · rintro ⟨z,t⟩ hp
      obtain ⟨hp',heq⟩ := mem_filter.mp hp
      change t = b at heq
      subst t
      obtain ⟨hl,hz,hq⟩ := mem_filter.mp hp'
      obtain ⟨_,hne,h0,hb0,hna,hba,hlink⟩ := mem_filter.mp hl
      have ha' := (mem_filter.mp ha).1
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hz,ha'⟩,rfl⟩
      refine mem_filter.mpr ⟨mem_univ _,hna,h0,available_ne_zero ha',hne,Ne.symm hba,?_⟩
      simp only [add_comm a b] at hlink ⊢
      tauto
    intro p hp q hq he
    have hfst := congrArg Prod.fst he
    exact Prod.ext hfst ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  exact congrArg Nat.cast (Nat.le_antisymm (h _ hx _ hy) (h _ hy _ hx))

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Mixing
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {d p D : ℝ} {B : ℕ}

omit [NeZero N] in
theorem schur_center (A : Finset (ZMod N)) (hp : 1 ≤ p) (w : ZMod N → ZMod N → ℝ)
    (hw : ∀ v ∈ A, ∀ y ∈ A, 0 ≤ w v y)
    (hs : ∀ v ∈ A, ∀ y ∈ A, w v y = w y v)
    (hd : 0 < D) (hD : ∀ v ∈ A, ∑ y ∈ A, w v y ≤ D) (x : ZMod N → ℝ) :
    lpSize A p (centeredAction A w x) ≤ D * lpSize A p (lpCenter A x) := by
  apply le_trans _ (lp_schur hp w hw hs hd hD (lpCenter A x))
  apply lpSize_mono hp
  intro v hv
  apply le_trans _ (le_abs_self _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro y hy
  rw [abs_mul,abs_of_nonneg (hw v hv y hy)]

def correction (s : Finset (ZMod N)) (d : ℝ) (x y : ZMod N) :=
  multiplicity s x y / d - edgeWeight s d x y

theorem correction_nonneg (hd : 0 < d) {x : ZMod N}
    (hx : x ∈ ordinarySet s) (y : ZMod N) : 0 ≤ correction s d x y := by
  apply sub_nonneg.mpr
  unfold edgeWeight
  split
  next hy =>
    obtain ⟨a,ha,he⟩ := mem_image.mp (trimmed_subset hx hy)
    have hp : 0 < ((crosses (link x) s).filter (fun p => p.2=y)).card :=
      card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,he⟩⟩
    exact div_le_div_of_nonneg_right (by unfold multiplicity;exact_mod_cast hp) hd.le
  unfold multiplicity
  positivity

theorem correction_symm {x y : ZMod N} (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) :
    correction s d x y = correction s d y x := by
  unfold correction
  rw [multiplicity_symm hx hy,edge_symm hx hy]

theorem RepCap.correction_sum (h : RepCap s B) {x : ZMod N}
    (hx : x ∈ ordinarySet s) (hd : 0 < d) {V : ℝ}
    (hv : ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) :
    ∑ y ∈ ordinarySet s, correction s d x y ≤ (V + 7*((B:ℝ)+2)+3)/d := by
  unfold correction
  rw [sum_sub_distrib,← sum_div,edge_sum hx,← sub_div]
  apply div_le_div_of_nonneg_right _ hd.le
  linarith [multiplicity_row s x,(abs_le.mp (h.graph_error hx hv)).1]

theorem row_decomposition (s : Finset (ZMod N)) (d : ℝ) (u : ZMod N → ℝ) :
    (fun x => rowCentered s u x/d) =
      fun x => centeredAction (ordinarySet s) (edgeWeight s d) u x +
        centeredAction (ordinarySet s) (correction s d) u x := by
  funext x
  rw [rowCentered_sum,sum_div]
  unfold centeredAction
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  unfold correction
  ring

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Mixing
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)}

def insideWeight (s : Finset (ZMod N)) (x y : ZMod N) :=
  (((innerPairs x (available s)).filter (fun p => p.2 = y)).card:ℝ)

def pairCentered (s : Finset (ZMod N)) (u : ZMod N → ℝ) (x : ZMod N) :=
  ∑ a ∈ innerPairs x (available s),
    if a.2 ∈ ordinarySet s then lpCenter (ordinarySet s) u a.2 else 0

theorem pairCentered_sum (s : Finset (ZMod N)) (u : ZMod N → ℝ) (x : ZMod N) :
    pairCentered s u x =
      ∑ y ∈ ordinarySet s, insideWeight s x y * lpCenter (ordinarySet s) u y := by
  let F := fun y : ZMod N => if y ∈ ordinarySet s then lpCenter (ordinarySet s) u y else 0
  have he : ∀ a ∈ innerPairs x (available s), a.2 ∈ univ := fun _ _ => mem_univ _
  change (∑ a ∈ innerPairs x (available s), F a.2) = _
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) he]
  have h : ∀ y, (∑ a ∈ (innerPairs x (available s)).filter (fun p => p.2=y), F a.2) =
      if y ∈ ordinarySet s then insideWeight s x y * lpCenter (ordinarySet s) u y else 0 := by
    intro y
    rw [sum_congr rfl (fun a ha => congrArg F (mem_filter.mp ha).2)]
    simp [F,insideWeight]
  simp only [h,← sum_filter]
  simp

theorem insideWeight_row (s : Finset (ZMod N)) (x : ZMod N) :
    ∑ y ∈ ordinarySet s, insideWeight s x y ≤ twiceD3 (link x) s := by
  have he : ∀ a ∈ innerPairs x (available s), a.2 ∈ univ := fun _ _ => mem_univ _
  have h := sum_fiberwise_of_maps_to (g := Prod.snd) he (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [d3_count,← h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)

theorem insideWeight_symm {x y : ZMod N} (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) :
    insideWeight s x y = insideWeight s y x := by
  let F := fun x y : ZMod N => (innerPairs x (available s)).filter (fun p => p.2 = y)
  have h : ∀ x ∈ ordinarySet s, ∀ y ∈ ordinarySet s, (F x y).card ≤ (F y x).card := by
    intro a ha b hb
    apply card_le_card_of_injOn (fun p => (p.1,a))
    · rintro ⟨z,t⟩ hp
      obtain ⟨hp',heq⟩ := mem_filter.mp hp
      change t = b at heq
      subst t
      obtain ⟨hl,hz,hq⟩ := mem_filter.mp hp'
      obtain ⟨_,hne,h0,hb0,hna,hba,hlink⟩ := mem_filter.mp hl
      have ha' := (mem_filter.mp ha).1
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hz,ha'⟩,rfl⟩
      refine mem_filter.mpr ⟨mem_univ _,hna,h0,available_ne_zero ha',hne,Ne.symm hba,?_⟩
      simp only [add_comm a b] at hlink ⊢
      tauto
    intro p hp q hq he
    have hfst := congrArg Prod.fst he
    exact Prod.ext hfst ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  exact congrArg Nat.cast (Nat.le_antisymm (h _ hx _ hy) (h _ hy _ hx))

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Mixing
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {d p D γ : ℝ} {B : ℕ}

theorem pair_norm (hp : 1 ≤ p) (hD : 0 < D)
    (h : ∀ x ∈ ordinarySet s, twiceD3 (link x) s ≤ D) (u : ZMod N → ℝ) :
    lpSize (ordinarySet s) p (pairCentered s u) ≤
      D * lpSize (ordinarySet s) p (lpCenter (ordinarySet s) u) := by
  have he : pairCentered s u = centeredAction (ordinarySet s) (insideWeight s) u :=
    funext (pairCentered_sum s u)
  rw [he]
  exact schur_center _ hp _ (fun _ _ _ _ => by unfold insideWeight;positivity)
    (fun _ hx _ hy => insideWeight_symm hx hy) hD
    (fun x hx => (insideWeight_row s x).trans (h x hx)) u

theorem row_norm (hp : 1 ≤ p) (hD : 0 < D)
    (h : ∀ x ∈ ordinarySet s, d2 (link x) s ≤ D) (u : ZMod N → ℝ) :
    lpSize (ordinarySet s) p (rowCentered s u) ≤
      D * lpSize (ordinarySet s) p (lpCenter (ordinarySet s) u) := by
  have he : rowCentered s u = centeredAction (ordinarySet s) (multiplicity s) u :=
    funext (rowCentered_sum s u)
  rw [he]
  exact schur_center _ hp _ (fun _ _ _ _ => by unfold multiplicity;positivity)
    (fun _ hx _ hy => multiplicity_symm hx hy) hD
    (fun x hx => (multiplicity_row s x).trans (h x hx)) u

theorem RepCap.row_norm_mixed (h : RepCap s B) (hp : 1 ≤ p) (hd : 0 < d)
    {V : ℝ} (hv : 0 ≤ V) (hV : ∀ x ∈ ordinarySet s, ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V)
    (u : ZMod N → ℝ)
    (hg : lpSize (ordinarySet s) p (hostSum s (centeredGraph d (lpMean (ordinarySet s) u) u)) ≤
      γ * lpSize (ordinarySet s) p (lpCenter (ordinarySet s) u)) :
    lpSize (ordinarySet s) p (rowCentered s u) ≤
      (d*γ + V + 7*((B:ℝ)+2)+3) * lpSize (ordinarySet s) p (lpCenter (ordinarySet s) u) := by
  let A := ordinarySet s
  let R := V + 7*((B:ℝ)+2)+3
  have hc : 0 < R/d := by unfold R;positivity
  have he := schur_center A hp (correction s d)
    (fun _ hx y _ => correction_nonneg hd hx y)
    (fun _ hx _ hy => correction_symm hx hy)
    hc (fun x hx => h.correction_sum hx hd (hV x hx)) u
  have hb : lpSize A p (centeredAction A (edgeWeight s d) u) ≤ γ * lpSize A p (lpCenter A u) := by
    apply le_trans _ hg
    apply lpSize_mono hp
    intro x hx
    rw [centered_identity hx]
  have ht := (lpSize_add A hp (centeredAction A (edgeWeight s d) u)
    (centeredAction A (correction s d) u)).trans (add_le_add hb he)
  unfold A at ht
  rw [← row_decomposition] at ht
  have hf := mul_le_mul_of_nonneg_left ht hd.le
  rw [← lpSize_scale _ hp _ _ hd.le] at hf
  simp only [mul_div_cancel₀ _ hd.ne'] at hf
  apply hf.trans
  unfold R
  exact le_of_eq (by field_simp;ring)

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real
noncomputable section
namespace Paths
variable {H : Type} [Fintype H] [DecidableEq H] {p : ℝ} {A : Finset H}

def freeze (A : Finset H) (x : H → ℝ) (v : H) := if v ∈ A then x v else 0

theorem freeze_size (ha : A.Nonempty) (hp : 1 ≤ p) (x : H → ℝ) :
    lpSize univ p (freeze A x) =
      ((A.card:ℝ)/(Fintype.card H:ℝ))^p⁻¹ * lpSize A p x := by
  have hpos : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have hp' : p ≠ 0 := by linarith
  have he : ∀ v, |freeze A x v|^p = if v ∈ A then |x v|^p else 0 := by
    intro v
    unfold freeze
    split <;> simp [hp']
  unfold lpSize
  simp only [card_univ,he,← sum_filter]
  rw [← mul_rpow (by positivity) (by positivity)]
  have h : univ.filter (fun v => v ∈ A) = A := by ext v;simp
  rw [h]
  congr 1
  rw [div_mul_div_comm,mul_comm (A.card:ℝ),← div_div]
  field_simp

theorem freeze_mono (A : Finset H) (hp : 1 ≤ p) (x : H → ℝ) :
    lpSize univ p (freeze A x) ≤ lpSize univ p x := by
  apply lpSize_mono hp
  intro v _
  unfold freeze
  split
  · exact le_rfl
  simp

theorem freeze_control (ha : A.Nonempty) (hp : 1 ≤ p) (x y : H → ℝ)
    {D : ℝ} (hd : 0 ≤ D)
    (h : lpSize A p y ≤ D * lpSize A p (lpCenter A x)) :
    lpSize univ p (freeze A y) ≤ (2*D) * lpSize univ p x := by
  have he := lpSize_add A hp x (fun _ => -lpMean A x)
  rw [lpSize_constant ha hp,abs_neg] at he
  have ht : lpSize A p (lpCenter A x) ≤ 2 * lpSize A p x := by
    change lpSize A p (fun v => x v + -lpMean A x) ≤ _
    linarith [lpMean_le ha hp x]
  apply le_trans _ (mul_le_mul_of_nonneg_left (freeze_mono A hp x) (by positivity : 0 ≤ 2*D))
  rw [freeze_size ha hp,freeze_size ha hp]
  apply (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left ht hd))
    (by positivity : 0 ≤ ((A.card:ℝ)/(Fintype.card H:ℝ))^p⁻¹)).trans
  exact le_of_eq (by ring)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {D E p : ℝ}

def firstLead (s : Finset (ZMod N)) (u z : ZMod N → ℝ) (v : ZMod N) :=
  (2 / √(N:ℝ)) * freeze (ordinarySet s) z v -
    (1/(available s).card) * freeze (ordinarySet s) (rowCentered s u) v

def secondLead (s : Finset (ZMod N)) (u : ZMod N → ℝ) (v : ZMod N) :=
  -(√(N:ℝ)/((available s).card:ℝ)^2 * freeze (ordinarySet s) (pairCentered s u) v)

def growth (s : Finset (ZMod N)) (D E : ℝ) :=
  2 / √(N:ℝ) + (1/(available s).card)*(2*D) + (√(N:ℝ)/((available s).card:ℝ)^2)*(2*E)

theorem norm_neg (hp : 1 ≤ p) (u : ZMod N → ℝ) :
    lpSize univ p (fun v => -u v) ≤ lpSize univ p u := by
  apply lpSize_mono hp
  intro v _
  rw [abs_neg]

theorem lead_norm (ha : (ordinarySet s).Nonempty) (hp : 1 ≤ p)
    (hD : 0 ≤ D) (hE : 0 < E)
    (u z : ZMod N → ℝ)
    (hrow : lpSize (ordinarySet s) p (rowCentered s u) ≤
      D * lpSize (ordinarySet s) p (lpCenter (ordinarySet s) u))
    (hpair : ∀ x ∈ ordinarySet s, twiceD3 (link x) s ≤ E) :
    lpSize univ p (firstLead s u z) + lpSize univ p (secondLead s u) ≤
      growth s D E * (lpSize univ p u + lpSize univ p z) := by
  let A := ordinarySet s
  let r := 2 / √(N:ℝ)
  let α := 1/((available s).card:ℝ)
  let β := √(N:ℝ)/((available s).card:ℝ)^2
  have hr : 0 ≤ r := by unfold r;positivity
  have hα : 0 ≤ α := by unfold α;positivity
  have hβ : 0 ≤ β := by unfold β;positivity
  have hf : lpSize univ p (firstLead s u z) ≤
      r*lpSize univ p z + α*(2*D*lpSize univ p u) := by
    apply (lpSize_add univ hp (fun v => r*freeze A z v)
      (fun v => -(α*freeze A (rowCentered s u) v))).trans
    apply add_le_add
    · rw [lpSize_scale _ hp _ _ hr]
      exact mul_le_mul_of_nonneg_left (freeze_mono _ hp z) hr
    apply (norm_neg hp (fun v => α*freeze A (rowCentered s u) v)).trans
    rw [lpSize_scale _ hp _ _ hα]
    exact mul_le_mul_of_nonneg_left (freeze_control ha hp _ _ hD hrow) hα
  have hg : lpSize univ p (secondLead s u) ≤ β*(2*E*lpSize univ p u) := by
    apply (norm_neg hp (fun v => β*freeze A (pairCentered s u) v)).trans
    rw [lpSize_scale _ hp _ _ hβ]
    exact mul_le_mul_of_nonneg_left
      (freeze_control ha hp _ _ hE.le (pair_norm hp hE hpair u)) hβ
  apply (add_le_add hf hg).trans
  change _ ≤ (r + α*(2*D) + β*(2*E)) * _
  have hu := lpSize_nonneg univ p u
  have hz := lpSize_nonneg univ p z
  linarith [mul_nonneg hr hu,mul_nonneg (mul_nonneg hα hD) hz,mul_nonneg (mul_nonneg hβ hE.le) hz]

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real
noncomputable section
namespace Paths
variable {H : Type} [Fintype H] {p : ℝ}

theorem gronwall (f g : ℕ → ℝ) (n : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (hg : ∀ i < n, 0 ≤ g i)
    (h : ∀ j ≤ n, f j ≤ B + ∑ i ∈ range j, g i*f i) :
    f n ≤ B * exp (∑ i ∈ range n, g i) := by
  have he : ∀ j ≤ n, B + ∑ i ∈ range j, g i*f i ≤ B * exp (∑ i ∈ range j, g i) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hh := ih (by omega)
      have hf := (h j (by omega)).trans hh
      rw [sum_range_succ,sum_range_succ,← add_assoc,exp_add,← mul_assoc]
      apply (add_le_add hh (mul_le_mul_of_nonneg_left hf (hg j hj))).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (g j)) (by positivity))
      exact le_of_eq (by ring)
  exact (h n le_rfl).trans (he n le_rfl)

theorem norm_sum_time (hp : 1 ≤ p) (f : ℕ → H → ℝ) (j : ℕ) :
    lpSize univ p (fun v => ∑ i ∈ range j, f i v) ≤ ∑ i ∈ range j, lpSize univ p (f i) := by
  induction j with
  | zero =>
    have h : 0 < p := by linarith
    simp [lpSize,h.ne']
  | succ j ih =>
    simp only [sum_range_succ]
    exact (lpSize_add univ hp _ _).trans (add_le_add ih le_rfl)

def source (x f : ℕ → H → ℝ) (j : ℕ) (v : H) := x j v - ∑ i ∈ range j, f i v

theorem norm_source (hp : 1 ≤ p) (x f : ℕ → H → ℝ) (j : ℕ) :
    lpSize univ p (x j) ≤ lpSize univ p (source x f j) + ∑ i ∈ range j, lpSize univ p (f i) := by
  have h := lpSize_add univ hp (source x f j) (fun v => ∑ i ∈ range j, f i v)
  simp only [source,sub_add_cancel] at h
  exact h.trans (add_le_add le_rfl (norm_sum_time hp f j))

theorem norm_gronwall (hp : 1 ≤ p) (x y f g : ℕ → H → ℝ) (n : ℕ) (r : ℕ → ℝ)
    {B : ℝ} (hb : 0 ≤ B)
    (hr : ∀ i < n, 0 ≤ r i)
    (hs : ∀ j ≤ n, lpSize univ p (source x f j) + lpSize univ p (source y g j) ≤ B)
    (hl : ∀ i < n, lpSize univ p (f i) + lpSize univ p (g i) ≤
      r i * (lpSize univ p (x i) + lpSize univ p (y i))) :
    lpSize univ p (x n) + lpSize univ p (y n) ≤ B * exp (∑ i ∈ range n, r i) := by
  apply gronwall (fun i => lpSize univ p (x i) + lpSize univ p (y i)) r n hb hr
  intro j hj
  have hc := sum_le_sum (s := range j) (fun i hi =>
    hl i (lt_of_lt_of_le (mem_range.mp hi) hj))
  rw [sum_add_distrib] at hc
  linarith [norm_source hp x f j,norm_source hp y g j,hs j hj]

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {d a δ : ℝ} {k q : ℕ}

structure DriftRows (s : Finset (ZMod N)) (k q : ℕ) (d a δ : ℝ) where
  nonempty : (ordinarySet s).Nonempty
  B : ℕ
  rep : RepCap s B
  V : ℝ
  positive : 0 ≤ V
  overlap : ∀ x ∈ ordinarySet s, ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V
  E : ℝ
  ep : 0 < E
  pair : ∀ x ∈ ordinarySet s, twiceD3 (link x) s ≤ E
  D : ℝ
  dp : 0 < D
  row : ∀ x ∈ ordinarySet s, d2 (link x) s ≤ D
  degree : 0 < d
  lower : 0 ≤ a
  L : ℝ
  upper : 0 ≤ L
  rows : ∀ i ∈ ordinarySet s, a ≤ graphDegree s i/d ∧ graphDegree s i/d ≤ L
  half : 0 < k
  levels : ℕ
  ξ : ℝ
  scale : 0 ≤ ξ
  small : (4*L)^q * δ^2 ≤ ξ^(q+2)
  max_input : 3*((ordinarySet s).card:ℝ)^(((q+2:ℕ):ℝ)⁻¹) ≤ 2^levels * ξ

namespace DriftRows
variable (R : DriftRows s k q d a δ)

def corrected := d*((2*R.L+R.levels)*R.ξ) + R.V + 7*((R.B:ℝ)+2)+3

theorem corrected_nonneg : 0 ≤ R.corrected := by
  have := R.degree
  have := R.positive
  have := R.upper
  have := R.scale
  unfold corrected
  positivity

theorem drift (u z : ZMod N → ℝ) (ok : Prop)
    (hg : ok → graphTrace s d (2*k) - a^(2*k) ≤ δ^(2*k))
    (r w : ℝ) (hr : growth s R.corrected R.E ≤ r) (hw : growth s R.D R.E ≤ r+w) :
    let p := ((q+2:ℕ):ℝ)
    lpSize univ p (firstLead s u z) + lpSize univ p (secondLead s u) ≤
      (r+w*mark (¬ok))*(lpSize univ p u + lpSize univ p z) := by
  intro p
  have hp : 1 ≤ p := by unfold p;exact_mod_cast (show 1 ≤ q+2 by omega)
  have hn := add_nonneg (lpSize_nonneg univ p u) (lpSize_nonneg univ p z)
  by_cases h : ok
  · have hs := centered_from_trace R.nonempty R.degree R.lower R.upper R.rows R.half
      (hg h) R.scale R.small R.levels R.max_input u
    have he := R.rep.row_norm_mixed hp R.degree R.positive R.overlap u hs
    simp only [mark,h,not_true_eq_false,ite_false,mul_zero,add_zero]
    exact (lead_norm R.nonempty hp R.corrected_nonneg R.ep u z he R.pair).trans
      (mul_le_mul_of_nonneg_right hr hn)
  simp only [mark,h,not_false_eq_true,ite_true,mul_one]
  exact (lead_norm R.nonempty hp R.dp.le R.ep u z (row_norm hp R.dp R.row u) R.pair).trans
    (mul_le_mul_of_nonneg_right hw hn)

end DriftRows
end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N]

def firstSeries (w : Stream (ZMod N)) (offset : ℕ) (u z : ℕ → ZMod N → ℝ) (i : ℕ) :=
  firstLead (w (offset+i)) (u i) (z i)

def secondSeries (w : Stream (ZMod N)) (offset : ℕ) (u : ℕ → ZMod N → ℝ) (i : ℕ) :=
  secondLead (w (offset+i)) (u i)

def interval (offset n : ℕ) := (range n).image (fun i => offset+i)

theorem trajectory_gronwall (w : Stream (ZMod N)) (offset n q : ℕ)
    (G : ℕ → Finset (ZMod N) → Prop) (d a δ : ℕ → ℝ) (k : ℕ → ℕ)
    (r ω : ℕ → ℝ) {B K : ℝ}
    (u z : ℕ → ZMod N → ℝ) (hb : 0 ≤ B) (hc : 0 ≤ K)
    (hrows : ∀ i < n, ∃ R : DriftRows (w (offset+i)) (k (offset+i)) q
        (d (offset+i)) (a (offset+i)) (δ (offset+i)),
      0 ≤ r i ∧ 0 ≤ ω (offset+i) ∧
      growth (w (offset+i)) R.corrected R.E ≤ r i ∧
      growth (w (offset+i)) R.D R.E ≤ r i + K*ω (offset+i))
    (hbad : spent G (traceTest d a δ k) (interval offset n) ω w ≤ 1)
    (hs : ∀ j ≤ n,
      lpSize univ ((q+2:ℕ):ℝ) (source u (firstSeries w offset u z) j) +
        lpSize univ ((q+2:ℕ):ℝ) (source z (secondSeries w offset u) j) ≤ B) :
    lpSize univ ((q+2:ℕ):ℝ) (u n) + lpSize univ ((q+2:ℕ):ℝ) (z n) ≤
      B * exp ((∑ i ∈ range n, r i) + K) := by
  let ok := fun i => pass G (traceTest d a δ k) (offset+i) w
  let f := fun i => r i + K*ω (offset+i)*mark (¬ok i)
  have hp : 1 ≤ ((q+2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ q+2 by omega)
  have hn : ∀ i < n, 0 ≤ f i := by
    intro i hi
    obtain ⟨R,hr,hω,_⟩ := hrows i hi
    unfold f mark
    split <;> positivity
  have ht : (∑ i ∈ range n, f i) ≤ (∑ i ∈ range n, r i) + K := by
    unfold f
    rw [sum_add_distrib]
    unfold spent interval at hbad
    rw [sum_image (by intro i _ j _ h;exact Nat.add_left_cancel h)] at hbad
    have h := mul_le_mul_of_nonneg_left hbad hc
    rw [mul_one,mul_sum] at h
    apply add_le_add le_rfl
    simpa only [ok,mul_assoc] using h
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht) hb)
  apply norm_gronwall hp u z _ _ n f hb hn hs
  intro i hi
  obtain ⟨R,_,_,hr,hw⟩ := hrows i hi
  exact R.drift (u i) (z i) (ok i) (fun h => h.2) (r i) (K*ω (offset+i)) hr hw

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real
noncomputable section
namespace Paths
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

abbrev Increment (H : Type) := ℕ → Finset H → Finset H → ℝ

def partialSum (z : Increment H) (i j : ℕ) (w : Stream H) :=
  ∑ l ∈ range j, z (i+l) (w l) (w (l+1))

def activeUntil (G : ℕ → Finset H → Prop) (i j : ℕ) (w : Stream H) :=
  ∀ l < j, G (i+l) (w l)

def reaches (G : ℕ → Finset H → Prop) (z : Increment H) (k i : ℕ) (b : ℝ)
    (w : Stream H) := ∃ j ≤ k, activeUntil G i j w ∧ b ≤ partialSum z i j w

omit [AddCommGroup H] [Fintype H] [DecidableEq H] in
theorem reaches_succ (G : ℕ → Finset H → Prop) (z : Increment H) (k i : ℕ) (b : ℝ)
    (s : Finset H) (w : Stream H) :
    reaches G z (k+1) i b (prepend s w) ↔ b ≤ 0 ∨
      (G i s ∧ reaches G z k (i+1) (b-z i s (w 0)) w) := by
  have he : ∀ j, partialSum z i (j+1) (prepend s w) = z i s (w 0) + partialSum z (i+1) j w := by
    intro j
    rw [partialSum,sum_range_succ']
    simp [prepend,partialSum,add_assoc,add_comm 1]
    exact add_comm _ _
  constructor
  · rintro ⟨(_|j),hj,hg,hb⟩
    · left
      simpa [partialSum] using hb
    right
    refine ⟨hg 0 (by omega),j,by omega,?_,?_⟩
    · intro l hl
      simpa [prepend,add_assoc,add_comm 1 l] using hg (l+1) (by omega)
    rw [he] at hb
    linarith
  rintro (h|⟨hg,j,hj,ha,hb⟩)
  · exact ⟨0,by omega,by simp [activeUntil],by simpa [partialSum]⟩
  refine ⟨j+1,by omega,?_,?_⟩
  · rintro (_|l) hl
    · exact hg
    simpa [prepend,add_assoc,add_comm 1 l] using ha l (by omega)
  rw [he]
  linarith

theorem expect_reaches (G : ℕ → Finset H → Prop) (z : Increment H) (k i n : ℕ)
    (h : k ≤ n) (s : Finset H) (b : ℝ) :
    expect n s (fun w => mark (reaches G z k i b w)) = crossProb G z k i s b := by
  induction k generalizing i n s b with
  | zero =>
    simp only [reaches,Nat.le_zero,exists_eq_left,activeUntil,not_lt_zero,false_implies,
      implies_true,true_and,partialSum,range_zero,sum_empty,expect_const,crossProb]
    rfl
  | succ k ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [expect,crossProb]
    simp only [reaches_succ]
    by_cases hb : b ≤ 0
    · simp only [hb,true_or,ite_true,mark,expect_const,step_const]
    by_cases hg : G i s
    · simp only [hb,hg,false_or,true_and,ite_false,ite_true]
      congr 1
      funext t
      rw [← ih (i+1) n (by omega) t (b-z i s t)]
      cases n <;> simp [expect,prepend]
    simp only [hb,hg,false_or,false_and,ite_false,mark,expect_const,step_const]

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real
noncomputable section
namespace Paths
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

def noise (G : ℕ → Finset H → Prop) (z : Increment H) (k i : ℕ) (b : ℝ)
    (w : Stream H) := ∃ j ≤ k, activeUntil G i j w ∧ b ≤ |partialSum (centered z) i j w|

def negate (z : Increment H) : Increment H := fun j s t => -z j s t

theorem negate_centered (z : Increment H) (j : ℕ) (s t : Finset H) :
    centered (negate z) j s t = -centered z j s t := by
  have h : step s (fun t => -z j s t) = -step s (z j s) := by
    simpa using step_scale (z j s) s (-1)
  unfold centered negate
  rw [h]
  ring

theorem noise_split (G : ℕ → Finset H → Prop) (z : Increment H) (k i : ℕ) (b : ℝ)
    (w : Stream H) :
    mark (noise G z k i b w) ≤ mark (reaches G (centered z) k i b w) +
      mark (reaches G (centered (negate z)) k i b w) := by
  have h : noise G z k i b w →
      reaches G (centered z) k i b w ∨ reaches G (centered (negate z)) k i b w := by
    rintro ⟨j,hj,hg,hb⟩
    by_cases he : 0 ≤ partialSum (centered z) i j w
    · exact .inl ⟨j,hj,hg,by rwa [abs_of_nonneg he] at hb⟩
    rw [abs_of_neg (not_le.mp he)] at hb
    exact .inr ⟨j,hj,hg,by simpa only [partialSum,negate_centered,sum_neg_distrib] using hb⟩
  unfold mark
  split_ifs <;> norm_num
  tauto

structure NoiseBudget (G : ℕ → Finset H → Prop) (z : Increment H) (k i : ℕ)
    (V J : ℝ) : Prop where
  positive : 0 < J
  localBound : ∃ jump v : ℕ → ℝ, (∀ j, 0 ≤ v j) ∧ (∑ l ∈ range k, v (i+l)) ≤ V ∧
    ∀ j, i ≤ j → j < i+k → ∀ s, G j s →
      available s ≠ ∅ ∧ jump j ≤ J ∧
      (∀ x ∈ available s, |z j s (insert x s)| ≤ jump j) ∧
      jump j * step s (fun t => |z j s t|) ≤ v j

theorem NoiseBudget.tail {G : ℕ → Finset H → Prop} {z : Increment H} {k i : ℕ}
    {V J : ℝ} (B : NoiseBudget G z k i V J) (n : ℕ) (h : k ≤ n) (s : Finset H) {b : ℝ}
    (hb : 0 < b) :
    expect n s (fun w => mark (noise G z k i b w)) ≤ 2*exp (-(b^2) / (4*V+2*b*(2*J))) := by
  obtain ⟨jump,v,hv,hV,hz⟩ := B.localBound
  apply (expect_mono n s (noise_split G z k i b)).trans
  have he := expect_linear n s (fun w => mark (reaches G (centered z) k i b w))
    (fun w => mark (reaches G (centered (negate z)) k i b w)) 1
  simp only [one_mul] at he
  rw [he,expect_reaches _ _ _ _ _ h,expect_reaches _ _ _ _ _ h,two_mul]
  apply add_le_add (centered_maximal G z jump v hv k i s b V J hb B.positive hV hz)
  apply centered_maximal G (negate z) jump v hv k i s b V J hb B.positive hV
  simpa only [negate,abs_neg] using hz

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real
noncomputable section
namespace Paths
variable {H I : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

def quiet (G : ℕ → Finset H → Prop) (S : Finset I) (f : I → Increment H) (k i : ℕ) (b : ℝ)
    (w : Stream H) := ∀ x ∈ S, ¬noise G (f x) k i b w

theorem noise_union {G : ℕ → Finset H → Prop} (S : Finset I) {f : I → Increment H}
    {k i : ℕ} {V J : ℝ} (B : ∀ x ∈ S, NoiseBudget G (f x) k i V J)
    (n : ℕ) (h : k ≤ n) (s : Finset H) {b : ℝ} (hb : 0 < b) :
    expect n s (fun w => mark (¬quiet G S f k i b w)) ≤
      (S.card:ℝ) * (2*exp (-(b^2) / (4*V+2*b*(2*J)))) := by
  have he : ∀ w, mark (¬quiet G S f k i b w) ≤ ∑ x ∈ S, mark (noise G (f x) k i b w) := by
    intro w
    have hn : ∀ x ∈ S, 0 ≤ mark (noise G (f x) k i b w) := by
      intro x _
      unfold mark
      split <;> norm_num
    by_cases hq : quiet G S f k i b w
    · simp [mark,hq]
    have hh := hq
    unfold quiet at hh
    push Not at hh
    obtain ⟨x,hx,ha⟩ := hh
    apply le_trans _ (single_le_sum hn hx)
    simp [mark,hq,ha]
  apply (expect_mono n s he).trans
  rw [expect_sum]
  apply (sum_le_sum (s := S) (fun x hx => (B x hx).tail n h s hb)).trans
  rw [sum_const,nsmul_eq_mul]

def accumulated (f : I → Increment H) (w : Stream H) (offset : ℕ) (init : I → ℝ)
    (j : ℕ) (x : I) :=
  init x + ∑ l ∈ range j, f x (offset+l) (w (offset+l)) (w (offset+l+1))

omit [AddCommGroup H] [Fintype H] [DecidableEq H] in
theorem partial_difference (f : Increment H) (w : Stream H) (offset j : ℕ) :
    (∑ l ∈ range j, f (offset+l) (w (offset+l)) (w (offset+l+1))) =
      partialSum f 0 (offset+j) w - partialSum f 0 offset w := by
  simp only [partialSum,zero_add,sum_range_add,add_sub_cancel_left]

theorem accumulated_error {G : ℕ → Finset H → Prop} {w : Stream H}
    {f : I → Increment H} {S : Finset I} {b : ℝ} {k : ℕ}
    (hq : quiet G S f k 0 b w) {offset j : ℕ} (hj : offset+j ≤ k)
    (ha : activeUntil G 0 (offset+j) w) (init : I → ℝ)
    (lead : ℕ → I → ℝ) (err : ℕ → ℝ) (x : I) (hx : x ∈ S)
    (hl : ∀ l < j, |step (w (offset+l)) (f x (offset+l) (w (offset+l))) - lead l x| ≤ err l) :
    |accumulated f w offset init j x - ∑ l ∈ range j, lead l x| ≤
      |init x| + 2*b + ∑ l ∈ range j, err l := by
  have hn : ∀ u ≤ offset+j, |partialSum (centered (f x)) 0 u w| < b := by
    intro u hu
    exact lt_of_not_ge (fun hh => hq x hx ⟨u,hu.trans hj,fun l h => ha l (h.trans_le hu),hh⟩)
  let F := fun l => step (w (offset+l)) (f x (offset+l) (w (offset+l))) - lead l x
  have he : accumulated f w offset init j x - ∑ l ∈ range j, lead l x =
      init x + (partialSum (centered (f x)) 0 (offset+j) w -
        partialSum (centered (f x)) 0 offset w) + ∑ l ∈ range j, F l := by
    rw [← partial_difference]
    simp only [F,centered,accumulated,sum_sub_distrib]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add _ ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun l h => hl l (mem_range.mp h))))
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hn _ le_rfl).le (hn offset (by omega)).le)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s t : Finset (ZMod N)}

abbrev Field (N : ℕ) := ℕ → Finset (ZMod N) → ZMod N → ℝ

def uRow : Field N := fun j s x =>
  √(N:ℝ) * d2 (link x) s / (available s).card - 3*(j:ℝ)/√(N:ℝ)

def zRow : Field N := fun _ s x =>
  (N:ℝ)*(twiceD3 (link x) s / 2) / ((available s).card:ℝ)^2 - 3/2

def ordinaryJump (X : Field N) (x : ZMod N) : Increment (ZMod N) :=
  fun j s t => if x ∈ ordinarySet s ∧ x ∉ t ∧ -x ∉ t then X (j+1) t x - X j s x else 0

def copies (X : Field N) (w : Stream (ZMod N)) (offset : ℕ) :=
  accumulated (ordinaryJump X) w offset (freeze (ordinarySet (w offset)) (X offset (w offset)))

theorem ordinary_anti (h : s ⊆ t) : ordinarySet t ⊆ ordinarySet s := by
  intro x hx
  obtain ⟨ha,hn,ho⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨available_anti h ha,hn,fun hv => ho (h hv)⟩

theorem copies_agree (X : Field N) (w : Stream (ZMod N)) (offset j : ℕ)
    (hw : ∀ i < j, w (offset+i) ⊆ w (offset+i+1)) (x : ZMod N)
    (hx : x ∈ ordinarySet (w (offset+j))) :
    copies X w offset j x = X (offset+j) (w (offset+j)) x := by
  induction j with
  | zero => simp [copies,accumulated,freeze,show x ∈ ordinarySet (w offset) by simpa using hx]
  | succ j ih =>
    rw [← Nat.add_assoc] at hx ⊢
    have he : x ∈ ordinarySet (w (offset+j)) := ordinary_anti (hw j (by omega)) hx
    have hh := ih (fun i hi => hw i (by omega)) he
    obtain ⟨ha,_,hn⟩ := mem_filter.mp hx
    have ha' := (mem_available.mp ha).1
    have hj : ordinaryJump X x (offset+j) (w (offset+j)) (w (offset+j+1)) =
        X (offset+j+1) (w (offset+j+1)) x - X (offset+j) (w (offset+j)) x := by
      simp [ordinaryJump,he,ha',hn]
    unfold copies accumulated at hh ⊢
    rw [sum_range_succ,← add_assoc,hh,hj]
    ring

theorem row_eq {x y : ZMod N → ℝ} (h : ∀ v ∈ ordinarySet s, x v = y v) :
    rowCentered s x = rowCentered s y ∧ pairCentered s x = pairCentered s y := by
  have he : lpMean (ordinarySet s) x = lpMean (ordinarySet s) y := by
    rw [lpMean,lpMean,sum_congr rfl h]
  have hc : ∀ v ∈ ordinarySet s, lpCenter (ordinarySet s) x v = lpCenter (ordinarySet s) y v :=
    fun v hv => by rw [lpCenter,lpCenter,he,h v hv]
  constructor
  · funext v
    rw [rowCentered_sum,rowCentered_sum]
    exact sum_congr rfl (fun i hi => by rw [hc i hi])
  funext v
  rw [pairCentered_sum,pairCentered_sum]
  exact sum_congr rfl (fun i hi => by rw [hc i hi])

theorem series_eq (w : Stream (ZMod N)) (offset j : ℕ)
    (hw : ∀ i < j, w (offset+i) ⊆ w (offset+i+1)) :
    let a := offset+j
    let s := w a
    firstSeries w offset (copies uRow w offset) (copies zRow w offset) j =
      firstLead s (uRow a s) (zRow a s) ∧
    secondSeries w offset (copies uRow w offset) j = secondLead s (uRow a s) := by
  intro a s
  have he := row_eq (copies_agree uRow w offset j hw)
  have hz : freeze (ordinarySet s) (copies zRow w offset j) =
      freeze (ordinarySet s) (zRow a s) := by
    funext v
    unfold freeze
    split
    next h => exact copies_agree zRow w offset j hw v h
    exact rfl
  constructor
  · funext v
    unfold firstSeries firstLead
    rw [he.1,hz]
  funext v
  unfold secondSeries secondLead
  rw [he.2]

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {w : Stream (ZMod N)} {G : ℕ → Finset (ZMod N) → Prop}
  {p b I : ℝ} {offset n k : ℕ}

theorem restart_source (X : Field N) (lead : ℕ → ZMod N → ℝ)
    (hp : 1 ≤ p) (hb : 0 ≤ b) (hi : 0 ≤ I) (hk : offset+n ≤ k)
    (hq : quiet G univ (ordinaryJump X) k 0 b w)
    (ha : activeUntil G 0 (offset+n) w)
    (hI : ∀ x ∈ ordinarySet (w offset), |X offset (w offset) x| ≤ I)
    (err : ℕ → ℝ) (he : ∀ l < n, 0 ≤ err l)
    (hl : ∀ l < n, ∀ x, |step (w (offset+l)) (ordinaryJump X x (offset+l) (w (offset+l))) -
      lead l x| ≤ err l) (j : ℕ) (hj : j ≤ n) :
    lpSize univ p (source (copies X w offset) lead j) ≤ I+2*b+∑ l ∈ range n, err l := by
  let init := freeze (ordinarySet (w offset)) (X offset (w offset))
  have hf : ∀ x, |init x| ≤ I := by
    intro x
    unfold init freeze
    split
    next h => exact hI x h
    simpa
  have ht : ∑ l ∈ range j, err l ≤ ∑ l ∈ range n, err l :=
    sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun l h _ => he l (mem_range.mp h))
  let B := I+2*b+∑ l ∈ range n, err l
  have hB : 0 ≤ B := add_nonneg (by positivity)
    (sum_nonneg (fun l h => he l (mem_range.mp h)))
  apply le_trans (b := lpSize (univ : Finset (ZMod N)) p (fun _ => B))
  · apply lpSize_mono hp
    intro x _
    rw [abs_of_nonneg hB]
    have h := accumulated_error hq (offset := offset) (j := j) (by omega)
      (fun l h => ha l (by omega)) init lead err x (mem_univ x)
      (fun l h => hl l (by omega) x)
    exact h.trans (add_le_add (add_le_add (hf x) le_rfl) ht)
  rw [lpSize_constant univ_nonempty hp,abs_of_nonneg hB]

def LocalErrors (s : Finset (ZMod N)) (i : ℕ) (e : ℝ) :=
  ∀ x, |step s (ordinaryJump uRow x i s) - firstLead s (uRow i s) (zRow i s) x| ≤ e ∧
       |step s (ordinaryJump zRow x i s) - secondLead s (uRow i s) x| ≤ e

theorem sources (hp : 1 ≤ p) (hb : 0 ≤ b) (hi : 0 ≤ I) (hk : offset+n ≤ k)
    (hu : quiet G univ (ordinaryJump uRow) k 0 b w)
    (hz : quiet G univ (ordinaryJump zRow) k 0 b w)
    (ha : activeUntil G 0 (offset+n) w)
    (hw : ∀ l < n, w (offset+l) ⊆ w (offset+l+1))
    (hI : ∀ x ∈ ordinarySet (w offset), |uRow offset (w offset) x| ≤ I ∧
      |zRow offset (w offset) x| ≤ I)
    (err : ℕ → ℝ) (he : ∀ l < n, 0 ≤ err l)
    (hl : ∀ l < n, ∀ s, G (offset+l) s → LocalErrors s (offset+l) (err l))
    (j : ℕ) (hj : j ≤ n) :
    let u := copies uRow w offset
    let z := copies zRow w offset
    lpSize univ p (source u (firstSeries w offset u z) j) +
      lpSize univ p (source z (secondSeries w offset u) j) ≤ 2*(I+2*b+∑ l ∈ range n, err l) := by
  intro u z
  have hg : ∀ l < n, G (offset+l) (w (offset+l)) := by
    intro l h
    simpa using ha (offset+l) (by omega)
  rw [two_mul]
  apply add_le_add
  · apply restart_source uRow _ hp hb hi hk hu ha (fun _ h => (hI _ h).1) err he _ j hj
    intro l h x
    unfold u z
    rw [(series_eq w offset l (fun a ha => hw a (by omega))).1]
    exact (hl l h _ (hg l h) x).1
  apply restart_source zRow _ hp hb hi hk hz ha (fun _ h => (hI _ h).2) err he _ j hj
  intro l h x
  unfold u
  rw [(series_eq w offset l (fun a ha => hw a (by omega))).2]
  exact (hl l h _ (hg l h) x).2

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {w : Stream (ZMod N)} {G : ℕ → Finset (ZMod N) → Prop}
  {p b I : ℝ} {offset n k : ℕ}

def limitError (N q n : ℕ) (I b K : ℝ) (r err : ℕ → ℝ) :=
  (N:ℝ)^(((q+2:ℕ):ℝ)⁻¹) * (2*(I+2*b+∑ i ∈ range n, err i)) * exp ((∑ i ∈ range n, r i) + K)

def ordinaryTight (i : ℕ) (s : Finset (ZMod N)) (B : ℝ) :=
  ∀ x ∈ ordinarySet s, |uRow i s x| + |zRow i s x| ≤ B

theorem coordinate_bound (hp : 1 ≤ p) (f : ZMod N → ℝ) (x : ZMod N) :
    |f x| ≤ (N:ℝ)^p⁻¹ * lpSize univ p f := by
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  unfold lpSize
  rw [card_univ,ZMod.card,← mul_rpow hN.le (by positivity),mul_div_cancel₀ _ hN.ne']
  have hh := rpow_le_rpow (by positivity : 0 ≤ |f x|^p)
    (single_le_sum (f := fun w => |f w|^p) (fun _ _ => by positivity) (mem_univ x))
    (by positivity : 0 ≤ p⁻¹)
  rwa [rpow_rpow_inv (abs_nonneg _) (by linarith : p ≠ 0)] at hh

theorem ordinary_estimate (q : ℕ) (d a δ : ℕ → ℝ) (h : ℕ → ℕ)
    (r ω : ℕ → ℝ) {K : ℝ}
    (hb : 0 ≤ b) (hi : 0 ≤ I) (hc : 0 ≤ K) (hk : offset+n ≤ k)
    (hu : quiet G univ (ordinaryJump uRow) k 0 b w)
    (hz : quiet G univ (ordinaryJump zRow) k 0 b w)
    (ha : activeUntil G 0 (offset+n) w)
    (hw : ∀ l < n, w (offset+l) ⊆ w (offset+l+1))
    (hI : ∀ x ∈ ordinarySet (w offset), |uRow offset (w offset) x| ≤ I ∧
      |zRow offset (w offset) x| ≤ I)
    (err : ℕ → ℝ) (he : ∀ l < n, 0 ≤ err l)
    (hl : ∀ l < n, ∀ s, G (offset+l) s → LocalErrors s (offset+l) (err l))
    (hrows : ∀ i < n, ∀ s, G (offset+i) s →
      ∃ R : DriftRows s (h (offset+i)) q (d (offset+i)) (a (offset+i)) (δ (offset+i)),
        0 ≤ r i ∧ 0 ≤ ω (offset+i) ∧
        growth s R.corrected R.E ≤ r i ∧ growth s R.D R.E ≤ r i + K*ω (offset+i))
    (hbad : spent G (traceTest d a δ h) (interval offset n) ω w ≤ 1) :
    ordinaryTight (offset+n) (w (offset+n)) (limitError N q n I b K r err) := by
  let p := ((q+2:ℕ):ℝ)
  have hp : 1 ≤ p := by unfold p;exact_mod_cast (show 1 ≤ q+2 by omega)
  have hB : 0 ≤ 2*(I+2*b+∑ l ∈ range n, err l) := mul_nonneg (by norm_num)
    (add_nonneg (by positivity) (sum_nonneg (fun l h => he l (mem_range.mp h))))
  have hs := sources hp hb hi hk hu hz ha hw hI err he hl
  have ht := trajectory_gronwall w offset n q G d a δ h r ω (copies uRow w offset)
    (copies zRow w offset) hB hc (fun i h => hrows i h _ (by simpa using ha (offset+i) (by omega)))
      hbad hs
  intro x hx
  rw [← copies_agree uRow w offset n hw x hx,← copies_agree zRow w offset n hw x hx]
  apply (add_le_add (coordinate_bound hp _ _) (coordinate_bound hp _ _)).trans
  rw [← mul_add]
  unfold limitError
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {H : Type} [AddCommGroup H] [DecidableEq H] [Fintype H]

theorem expect_supported (n : ℕ) (s : Finset H) {f g : Stream H → ℝ}
    (h : ∀ w, w 0 = s → (∀ i, w i ⊆ w (i+1)) → f w ≤ g w) :
    expect n s f ≤ expect n s g := by
  induction n generalizing s f g with
  | zero => exact h _ rfl (fun _ => Subset.rfl)
  | succ n ih =>
    have he : ∀ t, s ⊆ t → expect n t (fun w => f (prepend s w)) ≤
        expect n t (fun w => g (prepend s w)) := by
      intro t ht
      apply ih
      intro w hw hm
      apply h _ rfl
      rintro (_|i)
      · change s ⊆ w 0
        rwa [hw]
      exact hm i
    simp only [expect]
    by_cases hq : available s = ∅
    · simpa [step,hq] using he s Subset.rfl
    exact step_mono hq (fun x _ => he _ (subset_insert _ _))

omit [AddCommGroup H] [DecidableEq H] [Fintype H] in
theorem spent_mono {G A : ℕ → Finset H → Prop} {w : Stream H} {offset j n : ℕ}
    {ω : ℕ → ℝ} (hw : ∀ i < n, 0 ≤ ω (offset+i)) (hj : j ≤ n) :
    spent G A (interval offset j) ω w ≤ spent G A (interval offset n) ω w := by
  apply sum_le_sum_of_subset_of_nonneg (image_mono (fun i => offset+i) (range_mono hj))
  intro i hi _
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  exact mul_nonneg (hw u (mem_range.mp hu)) (by unfold mark;split <;> norm_num)

theorem expect_mark_union (n : ℕ) (s : Finset H) {F A B C : Stream H → Prop}
    (h : ∀ w, w 0 = s → (∀ i, w i ⊆ w (i+1)) → F w → A w ∨ B w ∨ C w) :
    expect n s (fun w => mark (F w)) ≤ expect n s (fun w => mark (A w)) +
      expect n s (fun w => mark (B w)) + expect n s (fun w => mark (C w)) := by
  have he : ∀ a b, expect n s (fun w => a w + b w) = expect n s a + expect n s b :=
    fun a b => by simpa using expect_linear n s a b 1
  rw [← he,← he]
  apply expect_supported
  intro w hs hm
  have ht := h w hs hm
  unfold mark
  split_ifs <;> norm_num
  tauto

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N]

def escapes (G : ℕ → Finset (ZMod N) → Prop) (offset n q : ℕ)
    (I b K : ℝ) (r err : ℕ → ℝ) (w : Stream (ZMod N)) : Prop :=
  ordinaryTight offset (w offset) I ∧
    ∃ j ≤ n, activeUntil G 0 (offset+j) w ∧
      ¬ ordinaryTight (offset+j) (w (offset+j)) (limitError N q j I b K r err)

theorem ordinary_maximal (G : ℕ → Finset (ZMod N) → Prop) (offset n q : ℕ)
    (d a δ : ℕ → ℝ) (h : ℕ → ℕ)
    (r ω err e : ℕ → ℝ) {K I b V J : ℝ}
    (hb : 0 < b) (hi : 0 ≤ I) (hc : 0 ≤ K)
    (hu : ∀ x, NoiseBudget G (ordinaryJump uRow x) (offset+n) 0 V J)
    (hz : ∀ x, NoiseBudget G (ordinaryJump zRow x) (offset+n) 0 V J)
    (he : ∀ l < n, 0 ≤ err l) (hw : ∀ l < n, 0 ≤ ω (offset+l))
    (hl : ∀ l < n, ∀ s, G (offset+l) s → LocalErrors s (offset+l) (err l))
    (hrows : ∀ i < n, ∀ s, G (offset+i) s →
      ∃ R : DriftRows s (h (offset+i)) q (d (offset+i)) (a (offset+i)) (δ (offset+i)),
        0 ≤ r i ∧ 0 ≤ ω (offset+i) ∧
        growth s R.corrected R.E ≤ r i ∧ growth s R.D R.E ≤ r i + K*ω (offset+i))
    (B : ∀ j ∈ interval offset n, Moment G j (h j) (d j) (a j) (δ j))
    (ht : ∀ j, ∀ hj : j ∈ interval offset n,
      1 - restricted G (fun _ => 1) j 0 ∅ + (B j hj).excess ≤ e j) :
    expect (offset+n) ∅ (fun w => mark (escapes G offset n q I b K r err w)) ≤
      4*N*exp (-(b^2)/(4*V+2*b*(2*J))) + ∑ j ∈ interval offset n, ω j * e j := by
  have hm : ∀ j ∈ interval offset n, j ≤ offset+n := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact Nat.add_le_add_left (mem_range.mp hi).le _
  have hω : ∀ j ∈ interval offset n, 0 ≤ ω j := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hw i (mem_range.mp hi)
  have h₁ := noise_union univ (fun x _ => hu x) (offset+n) le_rfl ∅ hb
  have h₂ := noise_union univ (fun x _ => hz x) (offset+n) le_rfl ∅ hb
  have h₃ := weighted_trace G (offset+n) (interval offset n) ω d a δ h hm hω B e ht
  apply le_trans _ ((add_le_add (add_le_add h₁ h₂) h₃).trans (by
    rw [card_univ,ZMod.card]
    exact le_of_eq (by ring)))
  apply expect_mark_union
  intro w _ hmono hf
  by_contra! hn
  obtain ⟨hu',hz',hbad⟩ := hn
  obtain ⟨hI,j,hj,ha,hfail⟩ := hf
  apply hfail
  refine ordinary_estimate q d a δ h r ω hb.le hi hc (Nat.add_le_add_left hj _) hu' hz' ha
    (fun l _ => hmono (offset+l)) ?_ err
    (fun l hl => he l (hl.trans_le hj)) (fun l hh => hl l (hh.trans_le hj))
    (fun i hh => hrows i (hh.trans_le hj)) ((spent_mono hw hj).trans hbad)
  intro x hx
  have hsum := hI x hx
  constructor <;> linarith [abs_nonneg (uRow offset (w offset) x),abs_nonneg (zRow offset (w offset) x)]

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N}

def rawJump (X : Field N) (x : ZMod N) : Increment (ZMod N) :=
  fun j s t => X (j+1) t x - X j s x

def pause (X : Field N) (x : ZMod N) : Increment (ZMod N) :=
  fun j s t => ordinaryJump X x j s t - rawJump X x j s t

def missed (s : Finset (ZMod N)) (x : ZMod N) :=
  (innerPairs x (available s)).filter (fun p => Conflict s p.1 p.2)

def common (s : Finset (ZMod N)) (x : ZMod N) :=
  ∑ p ∈ innerPairs x (available s),
    ((danger s {p.1} ∩ danger s {p.2}).card:ℝ) / (available s).card

def defect (s : Finset (ZMod N)) (j : ℕ) (y : ZMod N) :=
  √(N:ℝ) * (meanHazard s - hazard s {y}) +
    freeze (ordinarySet s) (lpCenter (ordinarySet s) (uRow j s)) y

theorem pause_step (X : Field N) (j : ℕ) :
    step s (ordinaryJump X x j s) = step s (rawJump X x j s) + step s (pause X x j s) := by
  unfold pause
  rw [step_sub]
  ring

theorem birth_sum (x : ZMod N) (s : Finset (ZMod N)) :
    ∑ p ∈ link x, birth p.1 p.2 s = twiceD3 (link x) s - (missed s x).card := by
  let U := innerPairs x (available s)
  let P := fun p : ZMod N × ZMod N => Conflict s p.1 p.2
  have he : ∀ p ∈ link x, birth p.1 p.2 s =
      if p.1 ∈ available s ∧ p.2 ∈ available s ∧ ¬P p then 1 else 0 := by
    intro p hp
    have hne := (mem_filter.mp hp).2.1.symm
    simp [birth,indicator,hne,P]
  rw [sum_congr rfl he,sum_boole,d3_count]
  have hf : (link x).filter (fun p => p.1 ∈ available s ∧ p.2 ∈ available s ∧ ¬P p) =
      U.filter (fun p => ¬P p) := by
    ext p
    simp [U,innerPairs,and_assoc]
  rw [hf,eq_sub_iff_add_eq,add_comm,← Nat.cast_add]
  exact congrArg Nat.cast (card_filter_add_card_filter_not (s := U) P)

theorem crossing_sum (x : ZMod N) (s : Finset (ZMod N)) (f : ZMod N → ℝ) :
    ∑ p ∈ link x, crossing p.1 p.2 s * f p.2 =
      ∑ p ∈ crosses (link x) s, f p.2 := by
  simp only [crossing,indicator,ite_mul,one_mul,zero_mul,← sum_filter,crosses]

theorem inside_sum (x : ZMod N) (s : Finset (ZMod N)) (f : ZMod N → ZMod N → ℝ) :
    ∑ p ∈ link x, inside p.1 p.2 s * f p.1 p.2 =
      ∑ p ∈ innerPairs x (available s), f p.1 p.2 := by
  simp only [inside,indicator,ite_mul,one_mul,zero_mul,← sum_filter,innerPairs]

theorem pair_swap (x : ZMod N) (Q : Finset (ZMod N)) (f : ZMod N → ℝ) :
    ∑ p ∈ innerPairs x Q, f p.1 = ∑ p ∈ innerPairs x Q, f p.2 := by
  have hs : ∀ p ∈ innerPairs x Q, p.swap ∈ innerPairs x Q := by
    rintro ⟨a,b⟩ h
    simp only [innerPairs,link,mem_filter,mem_univ,true_and,Prod.swap_prod_mk,add_comm b a,
      ne_comm (a := b) (b := a)] at h ⊢
    tauto
  exact sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) hs hs
    (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p) (fun _ _ => rfl)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N}

theorem raw_u (j : ℕ) (s : Finset (ZMod N)) (x : ZMod N) :
    step s (rawJump uRow x j s) =
      √(N:ℝ)*(step s (ratio (d2 (link x)) 1) - ratio (d2 (link x)) 1 s) - 3/√(N:ℝ) := by
  let f := ratio (d2 (link x)) 1
  have he : rawJump uRow x j s = fun t => √(N:ℝ)*f t - (√(N:ℝ)*f s + 3/√(N:ℝ)) := by
    funext t
    unfold f rawJump uRow ratio
    push_cast
    ring
  rw [he,step_sub,step_const,step_scale]
  unfold f
  ring

theorem raw_z (j : ℕ) (s : Finset (ZMod N)) (x : ZMod N) :
    step s (rawJump zRow x j s) =
      (N:ℝ)/2*(step s (ratio (twiceD3 (link x)) 2) - ratio (twiceD3 (link x)) 2 s) := by
  let f := ratio (twiceD3 (link x)) 2
  have he : rawJump zRow x j s = fun t => (N:ℝ)/2*f t - (N:ℝ)/2*f s := by
    funext t
    unfold f rawJump zRow ratio
    ring
  rw [he,step_sub,step_const,step_scale]
  unfold f
  ring

theorem hazard_pair_sum (x : ZMod N) (s : Finset (ZMod N)) :
    ∑ p ∈ innerPairs x (available s), (2*meanHazard s - hazard s {p.1,p.2}) =
      2*(∑ p ∈ innerPairs x (available s), (meanHazard s - hazard s {p.2})) + common s x := by
  have he : ∀ p : ZMod N × ZMod N, 2*meanHazard s - hazard s {p.1,p.2} =
      (meanHazard s - hazard s {p.1}) + (meanHazard s - hazard s {p.2}) +
      ((danger s {p.1} ∩ danger s {p.2}).card:ℝ) / (available s).card := by
    intro p
    rw [pair_hazard]
    ring
  simp only [he,sum_add_distrib]
  rw [pair_swap x (available s) (fun v => meanHazard s - hazard s {v}),two_mul,common]

def uRemainder (j : ℕ) (s : Finset (ZMod N)) (x : ZMod N) :=
  √(N:ℝ)*(step s (quotientError (d2 (link x)) 1 s) -
    (missed s x).card / ((available s).card:ℝ)^2) +
  (∑ p ∈ crosses (link x) s, defect s j p.2) / (available s).card +
  step s (pause uRow x j s)

def zRemainder (j : ℕ) (s : Finset (ZMod N)) (x : ZMod N) :=
  (N:ℝ)/2*(step s (quotientError (twiceD3 (link x)) 2 s) +
    common s x / ((available s).card:ℝ)^2) +
  √(N:ℝ)*(∑ p ∈ innerPairs x (available s), defect s j p.2) / ((available s).card:ℝ)^2 +
  step s (pause zRow x j s)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N}

theorem u_drift (j : ℕ) (hx : x ∈ ordinarySet s) :
    step s (ordinaryJump uRow x j s) - firstLead s (uRow j s) (zRow j s) x =
      uRemainder j s x := by
  have hq := nonempty_iff_ne_empty.mp (show (available s).Nonempty from
    ⟨x,(mem_filter.mp hx).1⟩)
  have hd : ∑ p ∈ crosses (link x) s, defect s j p.2 =
      √(N:ℝ)*(∑ p ∈ crosses (link x) s, (meanHazard s - hazard s {p.2})) +
        rowCentered s (uRow j s) x := by
    simp only [defect,sum_add_distrib,← mul_sum,rowCentered,freeze]
  rw [pause_step,raw_u,ratio_d2 _ hq,birth_sum,
    crossing_sum x s (fun y => meanHazard s - hazard s {y}),uRemainder,hd]
  simp only [firstLead,freeze,hx,ite_true,zRow]
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have he : (2:ℝ)/√(N:ℝ) * ((N:ℝ)*(twiceD3 (link x) s / 2) / ((available s).card:ℝ)^2 - 3/2) =
      √(N:ℝ)*twiceD3 (link x) s / ((available s).card:ℝ)^2 - 3/√(N:ℝ) := by
    have hz : (N:ℝ)/√(N:ℝ) = √(N:ℝ) := by
      rw [div_eq_iff (by positivity),← sq,sq_sqrt hn.le]
    linear_combination (twiceD3 (link x) s / ((available s).card:ℝ)^2) * hz
  rw [he]
  ring

theorem z_drift (j : ℕ) (hx : x ∈ ordinarySet s) :
    step s (ordinaryJump zRow x j s) - secondLead s (uRow j s) x =
      zRemainder j s x := by
  have hq := nonempty_iff_ne_empty.mp (show (available s).Nonempty from
    ⟨x,(mem_filter.mp hx).1⟩)
  have hd : ∑ p ∈ innerPairs x (available s), defect s j p.2 =
      √(N:ℝ)*(∑ p ∈ innerPairs x (available s), (meanHazard s - hazard s {p.2})) +
        pairCentered s (uRow j s) x := by
    simp only [defect,sum_add_distrib,← mul_sum,pairCentered,freeze]
  rw [pause_step,raw_z,ratio_d3 _ hq,
    inside_sum x s (fun y z => 2*meanHazard s - hazard s {y,z}),hazard_pair_sum,zRemainder,hd]
  simp only [secondLead,freeze,hx,ite_true]
  have he := sq_sqrt (by positivity : 0 ≤ (N:ℝ))
  linear_combination
    (-(∑ p ∈ innerPairs x (available s), (meanHazard s - hazard s {p.2})) /
      ((available s).card:ℝ)^2) * he

theorem local_of_remainders (j : ℕ) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ x ∈ ordinarySet s, |uRemainder j s x| ≤ e ∧ |zRemainder j s x| ≤ e) :
    LocalErrors s j e := by
  intro x
  by_cases hx : x ∈ ordinarySet s
  · rw [u_drift j hx,z_drift j hx]
    exact h x hx
  have hz : ∀ X : Field N, ordinaryJump X x j s = fun _ => 0 := by
    intro X
    funext t
    simp [ordinaryJump,hx]
  rw [hz,hz,step_const]
  simp [firstLead,secondLead,freeze,hx,he]

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N} {B : ℕ}

theorem danger_degree (hx : x ∈ available s) :
    (danger s {x}).card = 1 + (neighbors s x).card := by
  have he : danger s {x} = insert x (neighbors s x) := by
    ext y
    rw [danger,mem_filter,mem_insert,neighbors,mem_filter]
    simp only [mem_singleton,exists_eq_left,
      Conflict,add_comm y x]
    by_cases h : y=x
    · subst y
      simp [hx]
    simp only [h,Ne.symm h,false_or]
    tauto
  rw [he,card_insert_of_notMem,add_comm]
  simp [neighbors]

theorem danger_arith (s : Finset (ZMod N)) (x : ZMod N) :
    danger s {x} ⊆ arith s x ∪ extras s x := by
  intro y hy
  obtain ⟨h,z,hz,hc⟩ := mem_filter.mp hy
  have he := mem_singleton.mp hz
  subst z
  simp only [mem_union,mem_arith,extras,mem_insert,mem_filter,h,true_and]
  unfold Conflict at hc
  rw [add_comm y x,eq_comm (a := x) (b := y)] at hc
  tauto

theorem danger_count (h : RepCap s B) (hx : x ∈ ordinarySet s) {V : ℝ}
    (hv : ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) :
    |((danger s {x}).card:ℝ) - d2 (link x) s| ≤ V + 7*((B:ℝ)+2)+7 := by
  have h₁ : ((arith s x).card:ℝ) ≤ (danger s {x}).card :=
    by exact_mod_cast card_le_card (band_lower s x)
  have h₂ : ((danger s {x}).card:ℝ) ≤ ((arith s x).card:ℝ) + 4 := by
    exact_mod_cast (card_le_card (danger_arith s x)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (extras_card s x) _))
  have hv' := (show 0 ≤ V from le_trans (by positivity) hv)
  rw [abs_le]
  constructor
  · linarith [h.arith_count (mem_filter.mp hx).2.1 hv,Nat.cast_nonneg (α := ℝ) B]
  linarith [h.trim_loss hx,graph_upper hx,Nat.cast_nonneg (α := ℝ) B]

theorem hazard_sum (s : Finset (ZMod N)) :
    ∑ y ∈ available s, hazard s {y} = (available s).card * meanHazard s := by
  by_cases h : available s = ∅
  · simp [h]
  have hq : ((available s).card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)
  have he : ∀ y ∈ available s, hazard s {y} =
      (1+((neighbors s y).card:ℝ)) / (available s).card := by
    intro y hy
    simp [hazard,danger_degree hy]
  rw [sum_congr rfl he,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,meanHazard]
  field_simp

theorem defect_sum (ha : (ordinarySet s).Nonempty) (j : ℕ) :
    ∑ y ∈ available s, defect s j y = 0 := by
  have he : (available s).filter (fun y => y ∈ ordinarySet s) = ordinarySet s := by
    ext y
    exact mem_filter.trans (and_iff_right_of_imp (fun h => (mem_filter.mp h).1))
  simp only [defect,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,
    hazard_sum,sub_self,mul_zero,zero_add,freeze,← sum_filter,he,Mixing.center_zero ha]

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N} {B : ℕ} {δ V : ℝ}

theorem hazard_cap (h : DegreeCap δ s) (hx : x ∈ available s) :
    0 ≤ hazard s {x} ∧ hazard s {x} ≤ δ := by
  have hq : 0 < ((available s).card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h.1)
  refine ⟨by unfold hazard;positivity,?_⟩
  unfold hazard
  apply (div_le_iff₀ hq).mpr
  rw [danger_degree hx]
  push_cast
  exact h.2 x hx

theorem mean_cap (h : DegreeCap δ s) : 0 ≤ meanHazard s ∧ meanHazard s ≤ δ := by
  have hq : 0 < ((available s).card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h.1)
  refine ⟨by unfold meanHazard;positivity,?_⟩
  have he := sum_le_sum (s := available s) (fun x hx => (hazard_cap h hx).2)
  rw [hazard_sum,sum_const,nsmul_eq_mul] at he
  exact le_of_mul_le_mul_left he hq

theorem exceptional_defect (h : DegreeCap δ s) (j : ℕ)
    (hx : x ∈ available s) (hn : x ∉ ordinarySet s) : |defect s j x| ≤ √(N:ℝ)*δ := by
  have ha := hazard_cap h hx
  have hb := mean_cap h
  simp only [defect,freeze,hn,ite_false,add_zero,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def anchor (s : Finset (ZMod N)) (j : ℕ) :=
  √(N:ℝ)*meanHazard s - 3*(j:ℝ)/√(N:ℝ) - lpMean (ordinarySet s) (uRow j s)

def tolerance (s : Finset (ZMod N)) (B : ℕ) (V : ℝ) :=
  √(N:ℝ) * (V + 7*((B:ℝ)+2)+7) / (available s).card

theorem defect_anchor (h : RepCap s B) (hx : x ∈ ordinarySet s)
    (hv : ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) (j : ℕ) :
    |anchor s j - defect s j x| ≤ tolerance s B V := by
  have he : anchor s j - defect s j x =
      √(N:ℝ) * (((danger s {x}).card:ℝ) - d2 (link x) s) / (available s).card := by
    simp only [anchor,defect,freeze,hx,ite_true,lpCenter,uRow,hazard]
    ring
  rw [he,abs_div,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (available s).card)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (danger_count h hx hv) (sqrt_nonneg _)) (by positivity)

def exceptionPrice (s : Finset (ZMod N)) (δ : ℝ) :=
  (((available s \ ordinarySet s).card:ℝ) * (√(N:ℝ)*δ)) / (ordinarySet s).card

theorem anchor_bound (h : RepCap s B) (hd : DegreeCap δ s) (ha : (ordinarySet s).Nonempty)
    (hv : ∀ x ∈ ordinarySet s, ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) (j : ℕ) :
    |anchor s j| ≤ tolerance s B V + exceptionPrice s δ := by
  let A := ordinarySet s
  let R := available s \ A
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have hh : (∑ x ∈ R, defect s j x) + (∑ x ∈ A, defect s j x) = 0 :=
    (sum_sdiff (filter_subset _ _)).trans (defect_sum ha j)
  have hr : |∑ x ∈ R, defect s j x| ≤ (R.card:ℝ)*(√(N:ℝ)*δ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (s := R) (fun x hx =>
      exceptional_defect hd j (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)).trans
    rw [sum_const,nsmul_eq_mul]
  have ht : |∑ x ∈ A, (anchor s j - defect s j x)| ≤ (A.card:ℝ)*tolerance s B V := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (s := A) (fun x hx => defect_anchor h hx (hv x hx) j)).trans
    rw [sum_const,nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ hp
  change _ ≤ (A.card:ℝ) * (_ + (R.card:ℝ)*(√(N:ℝ)*δ) / (A.card:ℝ))
  rw [mul_add,mul_div_cancel₀ _ hp.ne',← abs_of_pos hp,← abs_mul]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at ht
  rw [abs_of_pos hp]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hr).2,(abs_le.mp ht).1],
    by linarith [(abs_le.mp hr).1,(abs_le.mp ht).2]⟩

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N} {B : ℕ} {δ V : ℝ}

def ordinaryPrice (s : Finset (ZMod N)) (B : ℕ) (V δ : ℝ) :=
  2*tolerance s B V + exceptionPrice s δ

theorem defect_bound (h : RepCap s B) (hd : DegreeCap δ s)
    (hv : ∀ x ∈ ordinarySet s, ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V)
    (j : ℕ) (hx : x ∈ ordinarySet s) :
    |defect s j x| ≤ ordinaryPrice s B V δ := by
  have ha := anchor_bound h hd ⟨x,hx⟩ hv j
  have hb := defect_anchor h hx (hv _ hx) j
  unfold ordinaryPrice
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

theorem defect_total {ι : Type} (T : Finset ι) (f : ι → ZMod N)
    (hf : ∀ i ∈ T, f i ∈ available s) {e : ℝ} (he : 0 ≤ e)
    (hd : DegreeCap δ s) (j : ℕ)
    (h : ∀ x ∈ ordinarySet s, |defect s j x| ≤ e) {C : ℝ}
    (hc : ((T.filter (fun i => f i ∉ ordinarySet s)).card:ℝ) ≤ C) :
    |∑ i ∈ T, defect s j (f i)| ≤ (T.card:ℝ)*e + C*(√(N:ℝ)*δ) := by
  have hδ := (mean_cap hd).1.trans (mean_cap hd).2
  have ht : ∀ i ∈ T, |defect s j (f i)| ≤
      e + if f i ∉ ordinarySet s then √(N:ℝ)*δ else 0 := by
    intro i hi
    split
    next hn => exact le_add_of_nonneg_of_le he (exceptional_defect hd j (hf i hi) hn)
    next hn => rw [add_zero];exact h _ (not_not.mp hn)
  apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ht)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by positivity))

theorem crossing_exceptions (h : RepCap s B) (hx : x ∈ ordinarySet s)
    (hv : ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) :
    (((crosses (link x) s).filter (fun p => p.2 ∉ ordinarySet s)).card:ℝ) ≤
      V + 7*((B:ℝ)+2)+3 := by
  let T := crosses (link x) s
  let P := fun p : ZMod N × ZMod N => p.2 ∈ ordinarySet s
  have hs : trimmed s x ⊆ (T.filter P).image Prod.snd := by
    intro y hy
    obtain ⟨p,hp,he⟩ := mem_image.mp (trimmed_subset hx hy)
    have hm : y ∈ ordinarySet s := (mem_inter.mp (mem_erase.mp hy).2).2
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,by unfold P;rw [he];exact hm⟩,he⟩
  have he : graphDegree s x ≤ ((T.filter P).card:ℝ) := by
    rw [graph_degree hx]
    exact_mod_cast (card_le_card hs).trans card_image_le
  have hc : ((T.filter P).card:ℝ) + (T.filter (fun p => ¬P p)).card = d2 (link x) s := by
    rw [d2_count,← Nat.cast_add,card_filter_add_card_filter_not]
  change ((T.filter (fun p => ¬P p)).card:ℝ) ≤ _
  linarith [(abs_le.mp (h.graph_error hx hv)).1]

theorem inner_exceptions (x : ZMod N) (s : Finset (ZMod N)) :
    (((innerPairs x (available s)).filter (fun p => p.2 ∉ ordinarySet s)).card:ℝ) ≤
      (oppositePairs x s).card + (6:ℝ) := by
  have h : (innerPairs x (available s)).filter (fun p => p.2 ∉ ordinarySet s) ⊆
      (badFirst x s).image Prod.swap := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact mem_image.mpr ⟨p.swap,mem_filter.mpr ⟨reverse_inside ha,hb⟩,Prod.swap_swap p⟩
  exact_mod_cast (card_le_card h).trans (card_image_le.trans (bad_first_count x s))

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N} {B : ℕ} {δ V : ℝ}

def roots2 (x : ZMod N) := univ.filter (fun y => (2:ZMod N)*y = x)

theorem roots2_card (x : ZMod N) : (roots2 x).card ≤ 2 := by
  simpa [roots2] using congruence_count 2 (by decide) x

theorem reverse_count (hx : x ≠ 0) (Q : Finset (ZMod N)) :
    ((innerPairs x Q).filter (fun p => -p.1=p.2)).card ≤ 4 := by
  have hs : (innerPairs x Q).filter (fun p => -p.1=p.2) ⊆
      (roots2 x ∪ roots2 (-x)).image (fun y => (y,-y)) := by
    rintro ⟨a,b⟩ hp
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    change -a=b at he
    subst b
    obtain ⟨hl,_⟩ := mem_filter.mp hp'
    obtain ⟨_,_,_,_,_,_,hh⟩ := mem_filter.mp hl
    change a + -a = x ∨ a + x = -a ∨ -a + x = a at hh
    refine mem_image.mpr ⟨a,?_,rfl⟩
    simp only [mem_union,roots2,mem_filter,mem_univ,true_and,two_mul]
    rcases hh with hh|hh|hh
    · exact False.elim (hx (by simpa using hh.symm))
    · right
      calc
        _ = a + (-(a+x)) := by rw [hh,neg_neg]
        _ = _ := by abel
    left
    calc
      _ = a + (-a+x) := by rw [hh]
      _ = _ := by abel
  exact (card_le_card hs).trans (card_image_le.trans ((card_union_le _ _).trans
    (Nat.add_le_add (roots2_card x) (roots2_card (-x)))))

theorem common_bound (h : RepCap s B) (hd : DegreeCap δ s) (hx : x ≠ 0) :
    |common s x| ≤ twiceD3 (link x) s * ((16*((B:ℝ)+2)+8)/(available s).card) + 4*δ := by
  let T := innerPairs x (available s)
  let A := (16*((B:ℝ)+2)+8)/((available s).card:ℝ)
  have hδ := (mean_cap hd).1.trans (mean_cap hd).2
  have hh : ∀ p ∈ T,
      |((danger s {p.1} ∩ danger s {p.2}).card:ℝ) / (available s).card| ≤
        A + if -p.1 = p.2 then δ else 0 := by
    intro p hp
    rw [abs_of_nonneg (by positivity)]
    split
    · apply le_add_of_nonneg_of_le (by unfold A;positivity)
      have he := (hazard_cap hd (mem_filter.mp hp).2.1).2
      apply le_trans _ he
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_left)) (by positivity)
    next hn =>
      rw [add_zero]
      obtain ⟨hl,_⟩ := mem_filter.mp hp
      have hne := (mem_filter.mp hl).2.1
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast h.danger_inter hne hn
  unfold common
  apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hh)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul,d3_count]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast reverse_count hx (available s)) hδ)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N} {δ : ℝ}

theorem abs_average (f : Finset (ZMod N) → ℝ) (s : Finset (ZMod N)) :
    |step s f| ≤ step s (fun t => |f t|) := by
  unfold step
  split
  · exact le_rfl
  rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (available s).card)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

theorem pause_bound (X : Field N) (j : ℕ) (hx : x ∈ ordinarySet s) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ y ∈ available s, |rawJump X x j s (insert y s)| ≤ C) :
    |step s (pause X x j s)| ≤ 2*C/(available s).card := by
  have hq := nonempty_iff_ne_empty.mp (show (available s).Nonempty from
    ⟨x,(mem_filter.mp hx).1⟩)
  let F := fun y : ZMod N => if y ∈ ({x,-x} : Finset (ZMod N)) then C else 0
  have he : ∀ y ∈ available s, |pause X x j s (insert y s)| ≤ F y := by
    intro y hy
    unfold F
    split
    next hm =>
      have hh : ¬(x ∈ ordinarySet s ∧ x ∉ insert y s ∧ -x ∉ insert y s) := by
        intro hh
        rcases mem_insert.mp hm with hm|hm
        · exact hh.2.1 (by simp [hm])
        exact hh.2.2 (by simp [mem_singleton.mp hm])
      unfold pause
      have hz : ordinaryJump X x j s (insert y s) = 0 := by simp only [ordinaryJump,hh,ite_false]
      rw [hz,zero_sub,abs_neg]
      exact h _ hy
    next hm =>
      have hn : x ∉ insert y s ∧ -x ∉ insert y s := by
        obtain ⟨ha,_,ho⟩ := mem_filter.mp hx
        have hh := (mem_available.mp ha).1
        simp only [mem_insert,mem_singleton,not_or] at hm
        simp [hh,ho,Ne.symm hm.1,Ne.symm hm.2]
      simp [pause,ordinaryJump,hx,hn.1,hn.2,rawJump]
  apply (abs_average _ _).trans
  simp only [step,hq,ite_false]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sum_le_sum he).trans
  unfold F
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have ht : ((available s).filter (fun y => y ∈ ({x,-x} : Finset (ZMod N)))).card ≤ 2 := by
    apply (card_le_card (show _ ⊆ ({x,-x} : Finset (ZMod N)) from
      fun _ hy => (mem_filter.mp hy).2)).trans
    simpa using card_insert_le x ({-x} : Finset (ZMod N))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hc

def taylorPrice (X : Finset (ZMod N) → ℝ) (m : ℕ) (s : Finset (ZMod N)) (δ A : ℝ) :=
  12*δ*(A / ((available s).card:ℝ)^m + |X s / ((available s).card:ℝ)^m| * δ)

theorem taylor_bound (X : Finset (ZMod N) → ℝ) (m : ℕ) (hm : m = 1 ∨ m = 2)
    (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) {A : ℝ}
    (ha : step s (fun t => |X t - X s|) ≤ A) :
    |step s (quotientError X m s)| ≤ taylorPrice X m s δ A := by
  have hn := (mean_cap hd).1.trans (mean_cap hd).2
  let q := ((available s).card:ℝ)^m
  let f := fun t => |X t-X s|/q + |X s/q| * δ
  have h : ∀ x ∈ available s, |quotientError X m s (insert x s)| ≤ 12*δ*f (insert x s) := by
    intro x hx
    have he := quotient_error_bound X m hm s hd hδ hx
    have hq : 0 ≤ q := by unfold q;positivity
    dsimp only at he
    rw [abs_div,abs_of_nonneg hq] at he
    exact he
  apply (abs_average _ _).trans
  apply (step_mono (g := fun t => 12*δ*f t) hd.1 h).trans
  rw [step_scale]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold f
  rw [step_add,step_const,step_div]
  exact add_le_add (div_le_div_of_nonneg_right ha (by unfold q;positivity)) le_rfl

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {δ : ℝ}

theorem crossing_variation (hd : DegreeCap δ s) (a b : ZMod N) :
    step s (fun t => |crossing a b t - crossing a b s|) ≤
      inside a b s / (available s).card + δ * crossing a b s := by
  by_cases h : a ∈ s ∧ b ∈ available s
  · have hc : crossing a b s = 1 := by simp [crossing,indicator,h]
    have hb : birth a b s = 0 := by
      have he : a ∉ available s := fun hh => (mem_available.mp hh).1 h.1
      simp [birth,indicator,he]
    have he : (fun t => |crossing a b t - crossing a b s|) =
        fun t => 1 - crossing a b t := by
      funext t
      rw [hc]
      unfold crossing indicator
      split <;> norm_num
    rw [he,step_sub,step_const,crossing_step _ _ hd.1,hb,hc]
    have hn : 0 ≤ inside a b s / ((available s).card:ℝ) := by
      unfold inside indicator
      split <;> positivity
    rw [zero_div]
    linarith [(hazard_cap hd h.2).2]
  have hc : crossing a b s = 0 := by simp only [crossing,indicator,h,ite_false]
  have he : (fun t => |crossing a b t - crossing a b s|) = crossing a b := by
    funext t
    rw [hc]
    unfold crossing indicator
    split <;> norm_num
  rw [he,crossing_step _ _ hd.1,hc,mul_zero,zero_mul,zero_add,add_zero]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold birth inside indicator
  split_ifs <;> norm_num
  tauto

theorem inside_variation (hd : DegreeCap δ s) (a b : ZMod N) :
    step s (fun t => |inside a b t - inside a b s|) ≤ (2*δ) * inside a b s := by
  have he : ∀ x ∈ available s, |inside a b (insert x s) - inside a b s| ≤
      inside a b s - inside a b (insert x s) := by
    intro x _
    have ht : a ∈ available (insert x s) ∧ b ∈ available (insert x s) →
        a ∈ available s ∧ b ∈ available s :=
      fun hh => ⟨available_anti (subset_insert _ _) hh.1,available_anti (subset_insert _ _) hh.2⟩
    unfold inside indicator
    split_ifs <;> norm_num
    tauto
  apply (step_mono (g := fun t => inside a b s - inside a b t) hd.1 he).trans
  rw [step_sub,step_const,inside_step _ _ hd.1]
  by_cases h : a ∈ available s ∧ b ∈ available s
  · have hc : inside a b s = 1 := by simp [inside,indicator,h]
    rw [hc,pair_hazard]
    have hn : 0 ≤ ((danger s {a} ∩ danger s {b}).card:ℝ) / (available s).card := by positivity
    linarith [(hazard_cap hd h.1).2,(hazard_cap hd h.2).2]
  simp only [inside,indicator,h,ite_false,zero_mul,mul_zero,sub_zero,le_refl]

theorem row_variation (hd : DegreeCap δ s) (x : ZMod N) :
    step s (fun t => |d2 (link x) t - d2 (link x) s|) ≤
      twiceD3 (link x) s / (available s).card + δ*d2 (link x) s := by
  unfold d2 twiceD3
  apply (step_mono (g := fun t =>
    ∑ p ∈ link x, |crossing p.1 p.2 t - crossing p.1 p.2 s|) hd.1 ?_).trans
  · rw [step_sum (link x) (fun p t => |crossing p.1 p.2 t - crossing p.1 p.2 s|),
      sum_div,mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun p _ => crossing_variation hd _ _)
  intro y _
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem pair_variation (hd : DegreeCap δ s) (x : ZMod N) :
    step s (fun t => |twiceD3 (link x) t - twiceD3 (link x) s|) ≤
      (2*δ)*twiceD3 (link x) s := by
  unfold twiceD3
  apply (step_mono (g := fun t =>
    ∑ p ∈ link x, |inside p.1 p.2 t - inside p.1 p.2 s|) hd.1 ?_).trans
  · rw [step_sum (link x) (fun p t => |inside p.1 p.2 t - inside p.1 p.2 s|),mul_sum]
    exact sum_le_sum (fun p _ => inside_variation hd _ _)
  intro y _
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {δ : ℝ}

theorem row_pos (s : Finset (ZMod N)) (x : ZMod N) : 0 ≤ d2 (link x) s := by
  rw [d2_count];positivity

theorem pair_pos (s : Finset (ZMod N)) (x : ZMod N) : 0 ≤ twiceD3 (link x) s := by
  rw [d3_count];positivity

theorem row_jump_up (s : Finset (ZMod N)) (x y : ZMod N) :
    d2 (link x) (insert y s) ≤ d2 (link x) s + 3 := by
  have h : crosses (link x) (insert y s) ⊆ crosses (link x) s ∪
      ((link x).filter (fun p => p.1 = y)) := by
    intro p hp
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
    rcases mem_insert.mp ha with ha|ha
    · exact mem_union_right _ (mem_filter.mpr ⟨hl,ha⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hl,ha,available_anti (subset_insert _ _) hb⟩)
  rw [d2_count,d2_count]
  exact_mod_cast (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (link_fiber (x := x) (y := y)) _))

theorem pair_jump_up (s : Finset (ZMod N)) (x y : ZMod N) :
    twiceD3 (link x) (insert y s) ≤ twiceD3 (link x) s := by
  rw [d3_count,d3_count]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hl,available_anti (subset_insert _ _) ha,available_anti (subset_insert _ _) hb⟩

theorem surviving_half (hd : DegreeCap δ s) (hδ : δ ≤ 1/2)
    {y : ZMod N} (hy : y ∈ available s) :
    0 < ((available s).card:ℝ) ∧
    ((available s).card:ℝ)/2 ≤ (available (insert y s)).card := by
  have hq : 0 < ((available s).card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hd.1)
  have he := (deletion_bound s hd hy).2.trans hδ
  unfold deletion at he
  rw [div_le_iff₀ hq] at he
  exact ⟨hq,by linarith⟩

def rawUCap (s : Finset (ZMod N)) (x : ZMod N) :=
  √(N:ℝ)*(3*d2 (link x) s + 6)/(available s).card + 3/√(N:ℝ)

def rawZCap (s : Finset (ZMod N)) (x : ZMod N) :=
  (5*(N:ℝ)/2)*twiceD3 (link x) s/((available s).card:ℝ)^2

theorem raw_u_cap (hd : DegreeCap δ s) (hδ : δ ≤ 1/2)
    (j : ℕ) (x : ZMod N) {y : ZMod N} (hy : y ∈ available s) :
    |rawJump uRow x j s (insert y s)| ≤ rawUCap s x := by
  obtain ⟨hq,ht⟩ := surviving_half hd hδ hy
  have hn := row_pos s x
  have hn' := row_pos (insert y s) x
  have he : rawJump uRow x j s (insert y s) =
      √(N:ℝ)*d2 (link x) (insert y s)/(available (insert y s)).card -
      √(N:ℝ)*d2 (link x) s/(available s).card - 3/√(N:ℝ) := by
    unfold rawJump uRow
    push_cast
    ring
  rw [he]
  apply (abs_sub _ _).trans
  unfold rawUCap
  apply add_le_add _ (abs_of_nonneg (by positivity)).le
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  apply (add_le_add (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (row_jump_up s x y)
    (sqrt_nonneg (N:ℝ))) (by positivity) ht) le_rfl).trans
  exact le_of_eq (by ring)

theorem raw_z_cap (hd : DegreeCap δ s) (hδ : δ ≤ 1/2)
    (j : ℕ) (x : ZMod N) {y : ZMod N} (hy : y ∈ available s) :
    |rawJump zRow x j s (insert y s)| ≤ rawZCap s x := by
  obtain ⟨hq,ht⟩ := surviving_half hd hδ hy
  have hn := pair_pos s x
  have hn' := pair_pos (insert y s) x
  unfold rawJump zRow rawZCap
  rw [sub_sub_sub_cancel_right]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  have hh := pow_le_pow_left₀ (by positivity) ht 2
  apply (add_le_add (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pair_jump_up s x y) (by norm_num : (0:ℝ) ≤ 2))
    (Nat.cast_nonneg (α := ℝ) N)) (by positivity) hh) le_rfl).trans
  exact le_of_eq (by ring)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {B : ℕ} {δ V : ℝ}

def uTaylor (s : Finset (ZMod N)) (δ : ℝ) (x : ZMod N) :=
  taylorPrice (d2 (link x)) 1 s δ
    (twiceD3 (link x) s / (available s).card + δ*d2 (link x) s)

def zTaylor (s : Finset (ZMod N)) (δ : ℝ) (x : ZMod N) :=
  taylorPrice (twiceD3 (link x)) 2 s δ ((2*δ)*twiceD3 (link x) s)

def uPrice (s : Finset (ZMod N)) (B : ℕ) (V δ : ℝ) (x : ZMod N) :=
  √(N:ℝ)*(uTaylor s δ x + (missed s x).card/((available s).card:ℝ)^2) +
    (d2 (link x) s * ordinaryPrice s B V δ + (V+7*((B:ℝ)+2)+3)*(√(N:ℝ)*δ)) /
      (available s).card + 2*rawUCap s x / (available s).card

def zPrice (s : Finset (ZMod N)) (B : ℕ) (V δ : ℝ) (x : ZMod N) :=
  (N:ℝ)/2*(zTaylor s δ x + (twiceD3 (link x) s * ((16*((B:ℝ)+2)+8)/(available s).card) +
    4*δ)/((available s).card:ℝ)^2) +
    √(N:ℝ)*(twiceD3 (link x) s * ordinaryPrice s B V δ + ((oppositePairs x s).card+6)*(√(N:ℝ)*δ)) /
      ((available s).card:ℝ)^2 + 2*rawZCap s x / (available s).card

structure LocalRows (s : Finset (ZMod N)) (B : ℕ) (V δ : ℝ) : Prop where
  rep : RepCap s B
  degree : DegreeCap δ s
  half : δ ≤ 1/2
  overlap : ∀ x ∈ ordinarySet s, ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V

namespace LocalRows
variable (R : LocalRows s B V δ)

include R in
theorem price_pos (ha : (ordinarySet s).Nonempty) : 0 ≤ ordinaryPrice s B V δ := by
  obtain ⟨x,hx⟩ := ha
  exact (abs_nonneg _).trans (defect_bound R.rep R.degree R.overlap 0 hx)

include R in
theorem u_bound (j : ℕ) {x : ZMod N} (hx : x ∈ ordinarySet s) :
    |uRemainder j s x| ≤ uPrice s B V δ x := by
  have hn := row_pos s x
  have he := defect_total (crosses (link x) s) Prod.snd
    (fun _ h => (mem_filter.mp h).2.2) (R.price_pos ⟨x,hx⟩) R.degree j
    (fun _ h => defect_bound R.rep R.degree R.overlap j h)
    (crossing_exceptions R.rep hx (R.overlap x hx))
  rw [← d2_count] at he
  have hp := pause_bound uRow j hx (by unfold rawUCap;positivity : 0 ≤ rawUCap s x)
    (fun _ h => raw_u_cap R.degree R.half j x h)
  have ht := taylor_bound _ 1 (.inl rfl) R.degree R.half (row_variation R.degree x)
  unfold uRemainder uPrice
  apply (abs_add_le _ _).trans
  apply add_le_add _ hp
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ)
    (available s).card)]
  apply add_le_add _ (div_le_div_of_nonneg_right he (by positivity))
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  exact (abs_sub _ _).trans (add_le_add ht (abs_of_nonneg (by positivity)).le)

include R in
theorem z_bound (j : ℕ) {x : ZMod N} (hx : x ∈ ordinarySet s) :
    |zRemainder j s x| ≤ zPrice s B V δ x := by
  have hn := pair_pos s x
  have he := defect_total (innerPairs x (available s)) Prod.snd
    (fun _ h => (mem_filter.mp h).2.2) (R.price_pos ⟨x,hx⟩) R.degree j
    (fun _ h => defect_bound R.rep R.degree R.overlap j h)
    (inner_exceptions x s)
  rw [← d3_count] at he
  have hp := pause_bound zRow j hx (by unfold rawZCap;positivity : 0 ≤ rawZCap s x)
    (fun _ h => raw_z_cap R.degree R.half j x h)
  have ht := taylor_bound _ 2 (.inr rfl) R.degree R.half (pair_variation R.degree x)
  have hc := common_bound R.rep R.degree (available_ne_zero (mem_filter.mp hx).1)
  unfold zRemainder zPrice
  apply (abs_add_le _ _).trans
  apply add_le_add _ hp
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/2),abs_div,
    abs_of_nonneg (sq_nonneg ((available s).card:ℝ)),abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply add_le_add _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (sqrt_nonneg _)) (by positivity))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_nonneg (sq_nonneg ((available s).card:ℝ))]
  exact add_le_add ht (div_le_div_of_nonneg_right hc (by positivity))

include R in
theorem errors (j : ℕ) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ x ∈ ordinarySet s, uPrice s B V δ x ≤ e ∧ zPrice s B V δ x ≤ e) :
    LocalErrors s j e := by
  apply local_of_remainders j he
  exact fun x hx => ⟨(R.u_bound j hx).trans (h x hx).1,(R.z_bound j hx).trans (h x hx).2⟩

end LocalRows
end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {B : ℕ} {δ V : ℝ}

def logRow (j : ℕ) (s : Finset (ZMod N)) :=
  log ((available s).card:ℝ) - log N + 3*(j:ℝ)^2/(2*N)

def logJump (j : ℕ) (s t : Finset (ZMod N)) := logRow (j+1) t - logRow j s

def logPrice (s : Finset (ZMod N)) (B : ℕ) (V δ : ℝ) :=
  2*δ^2 + (tolerance s B V + exceptionPrice s δ)/√(N:ℝ) + 3/(2*N)

theorem logJump_eq (j : ℕ) (s : Finset (ZMod N)) :
    logJump j s = fun t => logChange s t + (3*(j:ℝ)/N + 3/(2*N)) := by
  funext t
  unfold logJump logRow logChange
  push_cast
  ring

theorem LocalRows.log_bound (R : LocalRows s B V δ) (ha : (ordinarySet s).Nonempty) (j : ℕ) :
    |step s (logJump j s) + lpMean (ordinarySet s) (uRow j s) / √(N:ℝ)| ≤ logPrice s B V δ := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have ht : (3*(j:ℝ)/√(N:ℝ))/√(N:ℝ) = 3*(j:ℝ)/N := by
    rw [div_div,← sq,sq_sqrt hN.le]
  have he : step s (logJump j s) + lpMean (ordinarySet s) (uRow j s) / √(N:ℝ) =
      (step s (logChange s) + meanHazard s) - anchor s j / √(N:ℝ) + 3/(2*N) := by
    rw [logJump_eq,step_add,step_const,anchor,sub_div,sub_div,mul_div_cancel_left₀ _ (by positivity),ht]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (abs_of_nonneg (by positivity)).le
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact add_le_add (log_drift s R.degree R.half)
    (div_le_div_of_nonneg_right (anchor_bound R.rep R.degree ha R.overlap j) (sqrt_nonneg _))

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x y : ZMod N} {B : ℕ} {δ : ℝ}

theorem link_swap {p : ZMod N × ZMod N} (h : p ∈ link x) : p.swap ∈ link x := by
  have hi : p ∈ innerPairs x univ := mem_filter.mpr ⟨h,mem_univ _,mem_univ _⟩
  exact (mem_filter.mp (reverse_inside hi)).1

theorem link_snd (x y : ZMod N) :
    ((link x).filter (fun p => p.2=y)).card ≤ 3 := by
  have h : (link x).filter (fun p => p.2=y) ⊆
      ((link x).filter (fun p => p.1=y)).image Prod.swap := by
    intro p hp
    obtain ⟨hl,he⟩ := mem_filter.mp hp
    exact mem_image.mpr ⟨p.swap,mem_filter.mpr ⟨link_swap hl,he⟩,Prod.swap_swap p⟩
  exact (card_le_card h).trans (card_image_le.trans (link_fiber x y))

theorem fiber_loss (x : ZMod N) (T : Finset (ZMod N)) (f : ZMod N × ZMod N → ZMod N)
    (h : ∀ y, ((link x).filter (fun p => f p=y)).card ≤ 3) :
    ((link x).filter (fun p => f p ∈ T)).card ≤ 3*T.card := by
  let F := fun y => (link x).filter (fun p => f p=y)
  have he : (link x).filter (fun p => f p ∈ T) ⊆ T.biUnion F := by
    intro p hp
    obtain ⟨hl,ht⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨f p,ht,mem_filter.mpr ⟨hl,rfl⟩⟩
  apply (card_le_card he).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (s := T) (fun y _ => h y)).trans
  rw [sum_const,smul_eq_mul,mul_comm]

theorem lost {a : ZMod N} (ha : a ∈ available s) (hy : y ∈ available s)
    (h : a ∉ available (insert y s)) : a ∈ danger s {y} := by
  have he := (survive_iff (F := {a}) (singleton_subset_iff.mpr ha) hy).not.mp
    (show ¬({a} : Finset _) ⊆ available (insert y s) by simpa only [singleton_subset_iff])
  obtain ⟨_,z,hz,hc⟩ := mem_filter.mp (not_not.mp he)
  have he' := mem_singleton.mp hz
  subst z
  refine mem_filter.mpr ⟨ha,y,mem_singleton_self _,?_⟩
  unfold Conflict at hc ⊢
  rw [add_comm y a,eq_comm (a := a) (b := y)] at hc
  tauto

theorem cross_danger {p : ZMod N × ZMod N} (h : p ∈ crosses (link x) s) :
    p.2 ∈ danger s {x} := by
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp h
  obtain ⟨_,_,_,_,_,_,hc⟩ := mem_filter.mp hl
  apply band_lower s x
  apply mem_arith.mpr
  refine ⟨hb,?_⟩
  rcases hc with hc|hc|hc
  · right;left;rw [← hc,add_sub_cancel_right];exact ha
  · right;right;rw [← hc,add_sub_cancel_right];exact ha
  left;rw [add_comm,hc];exact ha

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x y : ZMod N} {B : ℕ} {δ : ℝ}

def fall (B : ℕ) := 3*(16*((B:ℝ)+2)+8)

theorem row_fall (h : RepCap s B) (hy : y ∈ available s) (hne : x ≠ y) (ho : -x ≠ y) :
    |d2 (link x) (insert y s) - d2 (link x) s| ≤ fall B := by
  let T := danger s {x} ∩ danger s {y}
  have hs : crosses (link x) s ⊆ crosses (link x) (insert y s) ∪
      ((link x).filter (fun p => p.2 ∈ T)) := by
    intro p hp
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
    by_cases hh : p.2 ∈ available (insert y s)
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,mem_insert_of_mem ha,hh⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hl,mem_inter.mpr ⟨cross_danger hp,lost hb hy hh⟩⟩)
  have he : d2 (link x) s ≤ d2 (link x) (insert y s) + fall B := by
    rw [d2_count,d2_count,fall]
    exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((fiber_loss x T Prod.snd (link_snd x)).trans
        (Nat.mul_le_mul_left _ (h.danger_inter hne ho))) _))
  rw [abs_le]
  refine ⟨by linarith,?_⟩
  unfold fall
  linarith [row_jump_up s x y,Nat.cast_nonneg (α := ℝ) B]

theorem pair_fall (hd : DegreeCap δ s) (hy : y ∈ available s) (x : ZMod N) :
    |twiceD3 (link x) (insert y s) - twiceD3 (link x) s| ≤ 6*δ*(available s).card := by
  let T := danger s {y}
  let f := fun g : ZMod N × ZMod N → ZMod N => (link x).filter (fun p => g p ∈ T)
  have hs : innerPairs x (available s) ⊆
      innerPairs x (available (insert y s)) ∪ (f Prod.fst ∪ f Prod.snd) := by
    intro p hp
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
    by_cases ha' : p.1 ∈ available (insert y s)
    · by_cases hb' : p.2 ∈ available (insert y s)
      · exact mem_union_left _ (mem_filter.mpr ⟨hl,ha',hb'⟩)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hl,lost hb hy hb'⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hl,lost ha hy ha'⟩))
  have he : twiceD3 (link x) s ≤ twiceD3 (link x) (insert y s) + 6*(T.card:ℝ) := by
    rw [d3_count,d3_count]
    have hc : (f Prod.fst ∪ f Prod.snd).card ≤ 6*T.card := by
      apply (card_union_le _ _).trans
      exact (Nat.add_le_add (fiber_loss x T Prod.fst (link_fiber x))
        (fiber_loss x T Prod.snd (link_snd x))).trans (by omega)
    exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hc _))
  have hh : (T.card:ℝ) ≤ δ*(available s).card := by
    unfold T
    rw [danger_degree hy]
    push_cast
    exact hd.2 y hy
  rw [abs_of_nonpos (sub_nonpos.mpr (pair_jump_up s x y))]
  linarith

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x y : ZMod N} {B : ℕ} {δ : ℝ}

theorem quotient_jump (X : Finset (ZMod N) → ℝ) (m : ℕ) (hm : m = 1 ∨ m = 2)
    (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (hy : y ∈ available s) :
    |ratio X m (insert y s) - ratio X m s| ≤
      8*(|X (insert y s) - X s| + |X s| * δ) / ((available s).card:ℝ)^m := by
  let t := insert y s
  let q := ((available s).card:ℝ)^m
  let A := (X t-X s)/q
  let C := X s/q
  let E := quotientError X m s t
  obtain ⟨hz,hz'⟩ := deletion_bound s hd hy
  have hn := hz.trans hz'
  have hq : 0 ≤ q := by unfold q;positivity
  have hu : |E| ≤ 12*δ*(|A| + |C| * δ) := quotient_error_bound X m hm s hd hδ hy
  have hh : |(m:ℝ)*C*deletion s t| ≤ 2*|C| * δ := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg hz]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast (show m ≤ 2 by omega))
      (abs_nonneg _)) hz' hz (by positivity)
  have he : ratio X m (insert y s) - ratio X m s = E + (A+(m:ℝ)*C*deletion s t) := by
    unfold E A C q t quotientError ratio
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add hu ((abs_add_le _ _).trans (add_le_add le_rfl hh))).trans
  have ht : 12*δ*(|A| + |C| * δ) ≤ 6*(|A| + |C| * δ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  apply le_trans (b := 8*(|A| + |C| * δ))
  · linarith [abs_nonneg A]
  unfold A C t
  rw [abs_div,abs_div,abs_of_nonneg hq]
  unfold q
  exact le_of_eq (by ring)

def firstPrice (s : Finset (ZMod N)) (x : ZMod N) (δ A : ℝ) :=
  √(N:ℝ)*(8*(A+d2 (link x) s*δ)/((available s).card:ℝ)^1) + 3/√(N:ℝ)

def secondPrice (s : Finset (ZMod N)) (x : ZMod N) (δ A : ℝ) :=
  (N:ℝ)/2*(8*(A+twiceD3 (link x) s*δ)/((available s).card:ℝ)^2)

theorem first_raw (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (hy : y ∈ available s)
    (j : ℕ) (x : ZMod N) :
    |rawJump uRow x j s (insert y s)| ≤ firstPrice s x δ
      |d2 (link x) (insert y s)-d2 (link x) s| := by
  let X := d2 (link x)
  have he : rawJump uRow x j s (insert y s) =
      √(N:ℝ)*(ratio X 1 (insert y s)-ratio X 1 s)-3/√(N:ℝ) := by
    unfold rawJump uRow X ratio
    push_cast
    ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (by positivity : 0 ≤ 3/√(N:ℝ))]
  have hh := quotient_jump (d2 (link x)) 1 (.inl rfl) hd hδ hy
  rw [abs_of_nonneg (row_pos s x)] at hh
  exact add_le_add (mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)) le_rfl

theorem second_raw (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (hy : y ∈ available s)
    (j : ℕ) (x : ZMod N) :
    |rawJump zRow x j s (insert y s)| ≤ secondPrice s x δ
      |twiceD3 (link x) (insert y s)-twiceD3 (link x) s| := by
  let X := twiceD3 (link x)
  have he : rawJump zRow x j s (insert y s) =
      (N:ℝ)/2*(ratio X 2 (insert y s)-ratio X 2 s) := by
    unfold rawJump zRow X ratio
    ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/2)]
  have hh := quotient_jump (twiceD3 (link x)) 2 (.inr rfl) hd hδ hy
  rw [abs_of_nonneg (pair_pos s x)] at hh
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x y : ZMod N} {B : ℕ} {δ V : ℝ}

theorem jump_le (X : Field N) (x : ZMod N) (j : ℕ) (s t : Finset (ZMod N)) :
    |ordinaryJump X x j s t| ≤ |rawJump X x j s t| := by
  unfold ordinaryJump
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

theorem first_mono (s : Finset (ZMod N)) (x : ZMod N) (δ : ℝ) :
    Monotone (firstPrice s x δ) := by
  intro a b hab
  unfold firstPrice
  gcongr

theorem second_mono (s : Finset (ZMod N)) (x : ZMod N) (δ : ℝ) :
    Monotone (secondPrice s x δ) := by
  intro a b hab
  unfold secondPrice
  gcongr

namespace LocalRows
variable (R : LocalRows s B V δ)

include R in
theorem first_jump (hy : y ∈ available s) (j : ℕ) (x : ZMod N) :
    |ordinaryJump uRow x j s (insert y s)| ≤ firstPrice s x δ (fall B) := by
  by_cases h : x ∈ ordinarySet s ∧ x ∉ insert y s ∧ -x ∉ insert y s
  · have hn : x ≠ y := fun e => h.2.1 (mem_insert.mpr (.inl e))
    have ho : -x ≠ y := fun e => h.2.2 (mem_insert.mpr (.inl e))
    exact (jump_le _ _ _ _ _).trans ((first_raw R.degree R.half hy j x).trans
      (first_mono s x δ (row_fall R.rep hy hn ho)))
  have hd := (mean_cap R.degree).1.trans (mean_cap R.degree).2
  have hx := row_pos s x
  simp only [ordinaryJump,h,ite_false,abs_zero]
  unfold firstPrice fall
  positivity

include R in
theorem second_jump (hy : y ∈ available s) (j : ℕ) (x : ZMod N) :
    |ordinaryJump zRow x j s (insert y s)| ≤ secondPrice s x δ (6*δ*(available s).card) :=
  (jump_le _ _ _ _ _).trans ((second_raw R.degree R.half hy j x).trans
    (second_mono s x δ (pair_fall R.degree hy x)))

include R in
theorem first_variation (j : ℕ) (x : ZMod N) :
    step s (fun t => |ordinaryJump uRow x j s t|) ≤ firstPrice s x δ
      (twiceD3 (link x) s / (available s).card + δ*d2 (link x) s) := by
  let f := fun t => |d2 (link x) t - d2 (link x) s|
  have he : step s (fun t => firstPrice s x δ (f t)) = firstPrice s x δ (step s f) := by
    unfold firstPrice
    rw [step_add,step_const,step_scale,step_div,step_scale,step_add,step_const]
  apply le_trans _ (first_mono s x δ (row_variation R.degree x))
  rw [← he]
  exact step_mono R.degree.1 (fun y hy => (jump_le _ _ _ _ _).trans (first_raw R.degree R.half hy j x))

include R in
theorem second_variation (j : ℕ) (x : ZMod N) :
    step s (fun t => |ordinaryJump zRow x j s t|) ≤ secondPrice s x δ
      ((2*δ)*twiceD3 (link x) s) := by
  let f := fun t => |twiceD3 (link x) t - twiceD3 (link x) s|
  have he : step s (fun t => secondPrice s x δ (f t)) = secondPrice s x δ (step s f) := by
    unfold secondPrice
    rw [step_scale,step_div,step_scale,step_add,step_const]
  apply le_trans _ (second_mono s x δ (pair_variation R.degree x))
  rw [← he]
  exact step_mono R.degree.1 (fun y hy => (jump_le _ _ _ _ _).trans (second_raw R.degree R.half hy j x))

end LocalRows
end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {J v e : ℝ}

structure LocalBudget (s : Finset (ZMod N)) (J v e : ℝ) where
  B : ℕ
  V : ℝ
  δ : ℝ
  rows : LocalRows s B V δ
  jump : 0 ≤ J
  variance : 0 ≤ v
  bias : 0 ≤ e
  first : ∀ x ∈ ordinarySet s, firstPrice s x δ (fall B) ≤ J ∧
    J * firstPrice s x δ (twiceD3 (link x) s/(available s).card + δ*d2 (link x) s) ≤ v
  second : ∀ x ∈ ordinarySet s, secondPrice s x δ (6*δ*(available s).card) ≤ J ∧
    J * secondPrice s x δ ((2*δ)*twiceD3 (link x) s) ≤ v
  prices : ∀ x ∈ ordinarySet s, uPrice s B V δ x ≤ e ∧ zPrice s B V δ x ≤ e

def IncrementBounds (s : Finset (ZMod N)) (j : ℕ) (J v : ℝ) (f : Increment (ZMod N)) :=
  (∀ y ∈ available s, |f j s (insert y s)| ≤ J) ∧
    J * step s (fun t => |f j s t|) ≤ v

namespace LocalBudget
variable (R : LocalBudget s J v e)

include R in
theorem inactive {x : ZMod N} (hx : x ∉ ordinarySet s) (j : ℕ) (X : Field N) :
    IncrementBounds s j J v (ordinaryJump X x) := by
  have he : ordinaryJump X x j s = fun _ => 0 := by
    funext t
    simp [ordinaryJump,hx]
  simp only [IncrementBounds,he,abs_zero,step_const,mul_zero]
  exact ⟨fun _ _ => R.jump,R.variance⟩

include R in
theorem first_bound (x : ZMod N) (j : ℕ) :
    IncrementBounds s j J v (ordinaryJump uRow x) := by
  by_cases hx : x ∈ ordinarySet s
  · obtain ⟨ha,hb⟩ := R.first x hx
    exact ⟨fun _ hy => (R.rows.first_jump hy j x).trans ha,
      (mul_le_mul_of_nonneg_left (R.rows.first_variation j x) R.jump).trans hb⟩
  exact R.inactive hx _ _

include R in
theorem second_bound (x : ZMod N) (j : ℕ) :
    IncrementBounds s j J v (ordinaryJump zRow x) := by
  by_cases hx : x ∈ ordinarySet s
  · obtain ⟨ha,hb⟩ := R.second x hx
    exact ⟨fun _ hy => (R.rows.second_jump hy j x).trans ha,
      (mul_le_mul_of_nonneg_left (R.rows.second_variation j x) R.jump).trans hb⟩
  exact R.inactive hx _ _

include R in
theorem local_errors (j : ℕ) : LocalErrors s j e := R.rows.errors j R.bias R.prices

end LocalBudget

structure TimeBudget (G : ℕ → Finset (ZMod N) → Prop) (n : ℕ) (V J : ℝ) where
  jump : ℕ → ℝ
  variance : ℕ → ℝ
  bias : ℕ → ℝ
  positive : 0 < J
  cap : ∀ i < n, jump i ≤ J
  nonneg : ∀ i, 0 ≤ variance i
  error : ∀ i, 0 ≤ bias i
  total : (∑ i ∈ range n, variance i) ≤ V
  budget : ∀ i < n, ∀ s, G i s → LocalBudget s (jump i) (variance i) (bias i)

theorem TimeBudget.noise {G : ℕ → Finset (ZMod N) → Prop} {n : ℕ} {V J : ℝ}
    (T : TimeBudget G n V J) (x : ZMod N) :
    NoiseBudget G (ordinaryJump uRow x) n 0 V J ∧ NoiseBudget G (ordinaryJump zRow x) n 0 V J := by
  have hV : (∑ i ∈ range n, T.variance (0+i)) ≤ V := by simpa using T.total
  constructor
  · refine ⟨T.positive,T.jump,T.variance,T.nonneg,hV,?_⟩
    intro j _ hj s hs
    rw [zero_add] at hj
    let R := T.budget j hj s hs
    exact ⟨R.rows.degree.1,T.cap _ hj,R.first_bound x j⟩
  refine ⟨T.positive,T.jump,T.variance,T.nonneg,hV,?_⟩
  intro j _ hj s hs
  rw [zero_add] at hj
  let R := T.budget j hj s hs
  exact ⟨R.rows.degree.1,T.cap _ hj,R.second_bound x j⟩

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N]

theorem ordinary_of_local_counts (G : ℕ → Finset (ZMod N) → Prop) (offset n q : ℕ)
    (d a δ : ℕ → ℝ) (h : ℕ → ℕ)
    (r ω e : ℕ → ℝ) {K I b V J : ℝ}
    (hb : 0 < b) (hi : 0 ≤ I) (hc : 0 ≤ K)
    (T : TimeBudget G (offset+n) V J) (hw : ∀ l < n, 0 ≤ ω (offset+l))
    (hrows : ∀ i < n, ∀ s, G (offset+i) s →
      ∃ R : DriftRows s (h (offset+i)) q (d (offset+i)) (a (offset+i)) (δ (offset+i)),
        0 ≤ r i ∧ 0 ≤ ω (offset+i) ∧
        growth s R.corrected R.E ≤ r i ∧ growth s R.D R.E ≤ r i + K*ω (offset+i))
    (B : ∀ j ∈ interval offset n, Moment G j (h j) (d j) (a j) (δ j))
    (ht : ∀ j, ∀ hj : j ∈ interval offset n,
      1 - restricted G (fun _ => 1) j 0 ∅ + (B j hj).excess ≤ e j) :
    expect (offset+n) ∅ (fun w => mark (escapes G offset n q I b K r (fun i => T.bias (offset+i)) w)) ≤
      4*N*exp (-(b^2)/(4*V+2*b*(2*J))) + ∑ j ∈ interval offset n, ω j * e j := by
  exact ordinary_maximal G offset n q d a δ h r ω (fun i => T.bias (offset+i)) e
    hb hi hc (fun x => (T.noise x).1) (fun x => (T.noise x).2)
    (fun _ _ => T.error _) hw
    (fun l hl s hs => (T.budget (offset+l) (by omega) s hs).local_errors _)
    hrows B ht

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N}

def doubles (x : ZMod N) (s : Finset (ZMod N)) :=
  (innerPairs x (available s)).filter (fun p => p.1+p.1=p.2)

theorem doubles_count (x : ZMod N) (s : Finset (ZMod N)) : (doubles x s).card ≤ 4 := by
  let T := univ.filter (fun y : ZMod N => (3:ZMod N)*y=x)
  have ht : T.card ≤ 3 := by simpa [T] using congruence_count 3 (by omega) x
  have hi : (doubles x s).card ≤ (insert (-x) T).card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨a,b⟩ hp
      obtain ⟨hi,he⟩ := mem_filter.mp hp
      change a+a=b at he
      subst b
      obtain ⟨hl,_⟩ := mem_filter.mp hi
      obtain ⟨_,_,_,_,hn,_,hh⟩ := mem_filter.mp hl
      change a+(a+a)=x ∨ a+x=a+a ∨ a+a+x=a at hh
      change a ≠ x at hn
      change a ∈ insert (-x) T
      simp only [T,mem_insert,mem_filter,mem_univ,true_and]
      rcases hh with hh|hh|hh
      · right
        rw [← hh]
        ring
      · exact False.elim (hn (add_left_cancel hh).symm)
      left
      rw [eq_neg_iff_add_eq_zero]
      exact add_left_cancel (show a+(a+x)=a+0 by rw [← add_assoc,hh,add_zero])
    intro p hp q hq he
    exact Prod.ext he (by rw [← (mem_filter.mp hp).2,← (mem_filter.mp hq).2,he])
  exact hi.trans ((card_insert_le _ _).trans (by omega))

def witnessMask (x : ZMod N) (s : Finset (ZMod N)) :=
  (available s).filter (fun y => y+y+x ∈ s ∨ y+y-x ∈ s ∨ x-(y+y) ∈ s)

theorem missed_cover (hx : x ∈ ordinarySet s) :
    missed s x ⊆ ((link x).filter (fun p => p.1 ∈ witnessMask x s)) ∪
      (doubles x s ∪ (doubles x s).image Prod.swap) := by
  obtain ⟨ha,_,ho⟩ := mem_filter.mp hx
  have hn := (mem_available.mp ha).1
  rintro ⟨y,z⟩ hp
  obtain ⟨hi,hc⟩ := mem_filter.mp hp
  obtain ⟨hl,hy,hz⟩ := mem_filter.mp hi
  obtain ⟨_,_,_,_,_,_,hh⟩ := mem_filter.mp hl
  change y+z=x ∨ y+x=z ∨ z+x=y at hh
  change Conflict s y z at hc
  by_cases hd : y+y=z
  · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,hd⟩))
  by_cases hr : z+z=y
  · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
      ⟨(z,y),mem_filter.mpr ⟨reverse_inside hi,hr⟩,rfl⟩))
  apply mem_union_left
  apply mem_filter.mpr
  refine ⟨hl,mem_filter.mpr ⟨hy,?_⟩⟩
  change y+y+x ∈ s ∨ y+y-x ∈ s ∨ x-(y+y) ∈ s
  rcases hh with hh|hh|hh
  · rcases hc with h|h|h|h|h
    · exact False.elim (hn (hh ▸ h))
    · right;left;rw [← hh,show y+y-(y+z)=y-z by abel];exact h
    · right;right;rw [← hh,show y+z-(y+y)=z-y by abel];exact h
    · exact False.elim (hd h)
    exact False.elim (hr h)
  · subst z
    rcases hc with h|h|h|h|h
    · left;rw [add_assoc];exact h
    · exact False.elim (ho (by rw [show -x=y-(y+x) by abel];exact h))
    · exact False.elim (hn (by simpa using h))
    · exact False.elim (hd h)
    exact False.elim (hr h)
  subst y
  rcases hc with h|h|h|h|h
  · right;left;rw [show z+x+(z+x)-x=z+x+z by abel];exact h
  · exact False.elim (hn (by simpa using h))
  · exact False.elim (ho (by rw [show -x=z-(z+x) by abel];exact h))
  · exact False.elim (hd h)
  exact False.elim (hr h)

theorem missed_count (hx : x ∈ ordinarySet s) :
    (missed s x).card ≤ 3*(witnessMask x s).card + 8 := by
  apply (card_le_card (missed_cover hx)).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (fiber_loss x _ Prod.fst (link_fiber x))
  exact (card_union_le _ _).trans (Nat.add_le_add (doubles_count _ _)
    (card_image_le.trans (doubles_count _ _)))

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N} {B : ℕ}

inductive Kind where
  | ordinary | difference | reflection | involution
  deriving DecidableEq

instance : Fintype Kind :=
  ⟨{.ordinary,.difference,.reflection,.involution},by intro i;cases i <;> simp⟩

structure Row (N : ℕ) where
  kind : Kind
  root : ZMod N
  nonzero : root ≠ 0
  typeAt : kind = .involution ↔ root = -root

namespace Row
variable (R : Row N)

def weight : ℝ := match R.kind with
  | .ordinary => 1
  | .difference => 3/2
  | .reflection => 3
  | .involution => 3/2

def edges := match R.kind with
  | .ordinary => link R.root
  | .difference => Protected.difference R.root
  | .reflection => Protected.reflection R.root
  | .involution => link R.root

def active (s : Finset (ZMod N)) : Prop := R.root ∉ s ∧ (R.kind = .reflection ∨ -R.root ∉ s)

omit [NeZero N] in
theorem positive : 0 < R.weight := by
  unfold weight
  cases R.kind <;> norm_num

omit [NeZero N] in
theorem cap : R.weight ≤ 3 := by
  unfold weight
  cases R.kind <;> norm_num

theorem subset : R.edges ⊆ link R.root := by
  unfold edges
  cases R.kind
  · exact Subset.rfl
  · exact filter_subset _ _
  · exact filter_subset _ _
  exact Subset.rfl

theorem symmetric {p : ZMod N × ZMod N} (h : p ∈ R.edges) : p.swap ∈ R.edges := by
  have ht := Paths.link_swap (R.subset h)
  unfold edges at h ⊢
  cases he : R.kind <;> rw [he] at h
  · exact ht
  · exact mem_filter.mpr ⟨ht,(mem_filter.mp h).2.symm⟩
  · exact mem_filter.mpr ⟨ht,(add_comm p.2 p.1).trans (mem_filter.mp h).2⟩
  exact ht

omit [NeZero N] in
theorem active_anti {s t : Finset (ZMod N)} (h : s ⊆ t) (ht : R.active t) : R.active s :=
  ⟨fun hx => ht.1 (h hx),ht.2.imp_right (fun hn hx => hn (h hx))⟩

def pairs (s : Finset (ZMod N)) := R.edges.filter (fun p => p.1 ∈ available s ∧ p.2 ∈ available s)
def D (s : Finset (ZMod N)) := d2 R.edges s
def H (s : Finset (ZMod N)) := twiceD3 R.edges s

theorem cross_sub (s : Finset (ZMod N)) :
    crosses R.edges s ⊆ crosses (link R.root) s := filter_subset_filter _ R.subset

theorem pairs_sub (s : Finset (ZMod N)) :
    R.pairs s ⊆ innerPairs R.root (available s) := filter_subset_filter _ R.subset

theorem D_count (s : Finset (ZMod N)) : R.D s = (crosses R.edges s).card := d2_count _ _

theorem H_count (s : Finset (ZMod N)) : R.H s = (R.pairs s).card := by
  have he : ∀ p : ZMod N × ZMod N, inside p.1 p.2 s =
      if p.1 ∈ available s ∧ p.2 ∈ available s then (1:ℝ) else 0 := by
    intro p
    by_cases h : p.1 ∈ available s ∧ p.2 ∈ available s <;>
      simp only [inside,indicator,h,ite_false]
  simp only [H,twiceD3,pairs,he,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem D_pos (s : Finset (ZMod N)) : 0 ≤ R.D s := by rw [R.D_count];positivity
theorem H_pos (s : Finset (ZMod N)) : 0 ≤ R.H s := by rw [R.H_count];positivity

end Row
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x y : ZMod N} {B : ℕ} {V : ℝ}

theorem reverse_intersection (h : RepCap s B) (hx : x ≠ -x)
    (hv : ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) :
    ((minusRow s x ∩ danger s {-x}).card:ℝ) ≤ V + 2*((B:ℝ)+2)+4 := by
  let U := plusRow s x ∩ minusRow s x
  let F := plusRow s (-x) ∩ minusRow s x
  let G := minusRow s x ∩ minusRow s (-x)
  have he : minusRow s x ∩ danger s {-x} ⊆ U ∪ (F ∪ G) ∪ extras s (-x) := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_inter.mp hz
    have ht := danger_arith s (-x) hb
    simp only [arith,band,neg_neg,mem_union] at ht
    simp only [U,F,G,mem_union,mem_inter]
    tauto
  have hh : (minusRow s x ∩ danger s {-x}).card ≤ U.card + ((B+2)+(B+2)) + 4 :=
    (card_le_card he).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left
        ((card_union_le _ _).trans (Nat.add_le_add (h.pm hx.symm) (h.mm hx))) _))
        (extras_card _ _)))
  have hh' : ((minusRow s x ∩ danger s {-x}).card:ℝ) ≤
      (U.card:ℝ)+(((B:ℝ)+2)+(B+2))+4 := by exact_mod_cast hh
  change (U.card:ℝ) ≤ V at hv
  linarith

namespace Row
variable (R : Row N)

theorem reflection_only (h : R.kind = .reflection) {p : ZMod N × ZMod N}
    (hp : p ∈ R.edges) : p.1+p.2 = R.root := by
  unfold edges at hp
  rw [h] at hp
  exact (mem_filter.mp hp).2

theorem crossing_loss (h : RepCap s B) (hv : ((plusRow s R.root ∩ minusRow s R.root).card:ℝ) ≤ V)
    (hy : y ∈ available s) (ha : R.active (insert y s)) :
    ∃ T : Finset (ZMod N), (T.card:ℝ) ≤ V + 16*((B:ℝ)+2)+8 ∧
      ∀ p ∈ crosses R.edges s, p.2 ∉ available (insert y s) → p.2 ∈ T := by
  have hn : R.root ≠ y := fun e => ha.1 (mem_insert.mpr (.inl e))
  by_cases ho : -R.root = y
  · subst y
    have hk : R.kind = .reflection := ha.2.resolve_right (fun hh => hh (mem_insert_self _ _))
    have hne : R.root ≠ -R.root := fun he => by
      have := R.typeAt.mpr he
      rw [hk] at this
      contradiction
    refine ⟨minusRow s R.root ∩ danger s {-R.root},?_,?_⟩
    · linarith [reverse_intersection h hne hv,Nat.cast_nonneg (α := ℝ) B]
    intro p hp he
    obtain ⟨hl,h₁,h₂⟩ := mem_filter.mp hp
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨h₂,?_⟩,lost h₂ hy he⟩
    rw [← R.reflection_only hk hl,add_sub_cancel_right]
    exact h₁
  refine ⟨danger s {R.root} ∩ danger s {y},?_,?_⟩
  · apply le_trans (b := 16*((B:ℝ)+2)+8)
    · exact_mod_cast h.danger_inter hn ho
    linarith [show 0 ≤ V from le_trans (by positivity) hv]
  intro p hp he
  exact mem_inter.mpr ⟨cross_danger (R.cross_sub s hp),lost (mem_filter.mp hp).2.2 hy he⟩

theorem row_up (s : Finset (ZMod N)) (y : ZMod N) :
    R.D (insert y s) ≤ R.D s + 3 := by
  have h : crosses R.edges (insert y s) ⊆ crosses R.edges s ∪
      ((link R.root).filter (fun p => p.1 = y)) := by
    intro p hp
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
    rcases mem_insert.mp ha with ha|ha
    · exact mem_union_right _ (mem_filter.mpr ⟨R.subset hl,ha⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hl,ha,available_anti (subset_insert _ _) hb⟩)
  rw [R.D_count,R.D_count]
  exact_mod_cast (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (link_fiber R.root y) _))

theorem row_change (h : RepCap s B) (hv : ((plusRow s R.root ∩ minusRow s R.root).card:ℝ) ≤ V)
    (hy : y ∈ available s) (ha : R.active (insert y s)) :
    |R.D (insert y s) - R.D s| ≤ 3*V + fall B := by
  obtain ⟨T,hT,hh⟩ := R.crossing_loss h hv hy ha
  have hs : crosses R.edges s ⊆ crosses R.edges (insert y s) ∪
      ((link R.root).filter (fun p => p.2 ∈ T)) := by
    intro p hp
    obtain ⟨hl,h₁,_⟩ := mem_filter.mp hp
    by_cases h₂ : p.2 ∈ available (insert y s)
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,mem_insert_of_mem h₁,h₂⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨R.subset hl,hh _ hp h₂⟩)
  have he : R.D s ≤ R.D (insert y s) + 3*(T.card:ℝ) := by
    rw [R.D_count,R.D_count]
    exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (fiber_loss R.root T Prod.snd (link_snd R.root)) _))
  unfold fall
  have hn := (show 0 ≤ V from le_trans (by positivity) hv)
  exact abs_le.mpr ⟨by linarith,by linarith [R.row_up s y,Nat.cast_nonneg (α := ℝ) B]⟩

end Row
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Row
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} (R : Row N)

def rejected (s : Finset (ZMod N)) := (R.pairs s).filter (fun p => Conflict s p.1 p.2)

theorem missed_cover (ha : R.active s) :
    R.rejected s ⊆ ((link R.root).filter (fun p => p.1 ∈ witnessMask R.root s)) ∪
      (doubles R.root s ∪ (doubles R.root s).image Prod.swap) := by
  let x := R.root
  have hn : x ∉ s := ha.1
  rintro ⟨y,z⟩ hp
  obtain ⟨hi,hc⟩ := mem_filter.mp hp
  have hR := (mem_filter.mp hi).1
  have hi := R.pairs_sub s hi
  obtain ⟨hl,hy,hz⟩ := mem_filter.mp hi
  obtain ⟨_,_,_,_,_,_,hh⟩ := mem_filter.mp hl
  change y+z=x ∨ y+x=z ∨ z+x=y at hh
  change Conflict s y z at hc
  by_cases hd : y+y=z
  · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,hd⟩))
  by_cases hr : z+z=y
  · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
      ⟨(z,y),mem_filter.mpr ⟨reverse_inside hi,hr⟩,rfl⟩))
  apply mem_union_left
  apply mem_filter.mpr
  refine ⟨hl,mem_filter.mpr ⟨hy,?_⟩⟩
  change y+y+x ∈ s ∨ y+y-x ∈ s ∨ x-(y+y) ∈ s
  have hdich : y+z=x ∨ -x ∉ s ∧ (y+x=z ∨ z+x=y) := by
    rcases ha.2 with hk|ho
    · exact .inl (R.reflection_only hk hR)
    exact hh.imp_right (fun he => ⟨ho,he⟩)
  rcases hdich with hh|⟨ho,hh|hh⟩
  · rcases hc with h|h|h|h|h
    · exact False.elim (hn (hh ▸ h))
    · right;left;rw [← hh,show y+y-(y+z)=y-z by abel];exact h
    · right;right;rw [← hh,show y+z-(y+y)=z-y by abel];exact h
    · exact False.elim (hd h)
    exact False.elim (hr h)
  · subst z
    rcases hc with h|h|h|h|h
    · left;rw [add_assoc];exact h
    · exact False.elim (ho (by rw [show -x=y-(y+x) by abel];exact h))
    · exact False.elim (hn (by simpa using h))
    · exact False.elim (hd h)
    exact False.elim (hr h)
  subst y
  rcases hc with h|h|h|h|h
  · right;left;rw [show z+x+(z+x)-x=z+x+z by abel];exact h
  · exact False.elim (hn (by simpa using h))
  · exact False.elim (ho (by rw [show -x=z-(z+x) by abel];exact h))
  · exact False.elim (hd h)
  exact False.elim (hr h)

theorem missed_count (ha : R.active s) :
    (R.rejected s).card ≤ 3*(witnessMask R.root s).card + 8 := by
  apply (card_le_card (R.missed_cover ha)).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (fiber_loss R.root _ Prod.fst (link_fiber R.root))
  exact (card_union_le _ _).trans (Nat.add_le_add (doubles_count _ _)
    (card_image_le.trans (doubles_count _ _)))

theorem birth_sum (s : Finset (ZMod N)) :
    ∑ p ∈ R.edges, birth p.1 p.2 s = R.H s - (R.rejected s).card := by
  let U := R.pairs s
  let P := fun p : ZMod N × ZMod N => Conflict s p.1 p.2
  have he : ∀ p ∈ R.edges, birth p.1 p.2 s =
      if p.1 ∈ available s ∧ p.2 ∈ available s ∧ ¬P p then 1 else 0 := by
    intro p hp
    have hne := (mem_filter.mp (R.subset hp)).2.1.symm
    simp [birth,indicator,hne,P]
  rw [sum_congr rfl he,sum_boole,R.H_count]
  have hf : R.edges.filter (fun p => p.1 ∈ available s ∧ p.2 ∈ available s ∧ ¬P p) =
      U.filter (fun p => ¬P p) := by
    ext p
    simp [U,pairs,and_assoc]
  rw [hf,eq_sub_iff_add_eq,add_comm,← Nat.cast_add]
  exact congrArg Nat.cast (card_filter_add_card_filter_not (s := U) P)

end Auxiliary.Row
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Row
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {y : ZMod N} {δ : ℝ} (R : Row N)

theorem pair_jump_up (s : Finset (ZMod N)) (y : ZMod N) : R.H (insert y s) ≤ R.H s := by
  rw [R.H_count,R.H_count]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hl,available_anti (subset_insert _ _) ha,available_anti (subset_insert _ _) hb⟩

theorem pair_fall (hd : DegreeCap δ s) (hy : y ∈ available s) :
    |R.H (insert y s) - R.H s| ≤ 6*δ*(available s).card := by
  let T := danger s {y}
  let f := fun g : ZMod N × ZMod N → ZMod N => (link R.root).filter (fun p => g p ∈ T)
  have hs : R.pairs s ⊆
      R.pairs (insert y s) ∪ (f Prod.fst ∪ f Prod.snd) := by
    intro p hp
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
    by_cases ha' : p.1 ∈ available (insert y s)
    · by_cases hb' : p.2 ∈ available (insert y s)
      · exact mem_union_left _ (mem_filter.mpr ⟨hl,ha',hb'⟩)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨R.subset hl,lost hb hy hb'⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨R.subset hl,lost ha hy ha'⟩))
  have he : R.H s ≤ R.H (insert y s) + 6*(T.card:ℝ) := by
    rw [R.H_count,R.H_count]
    have hc : (f Prod.fst ∪ f Prod.snd).card ≤ 6*T.card := by
      apply (card_union_le _ _).trans
      exact (Nat.add_le_add (fiber_loss R.root T Prod.fst (link_fiber R.root))
        (fiber_loss R.root T Prod.snd (link_snd R.root))).trans (by omega)
    exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hc _))
  have hh : (T.card:ℝ) ≤ δ*(available s).card := by
    unfold T
    rw [danger_degree hy]
    push_cast
    exact hd.2 y hy
  rw [abs_of_nonpos (sub_nonpos.mpr (R.pair_jump_up s y))]
  linarith

theorem row_variation (hd : DegreeCap δ s) :
    step s (fun t => |R.D t - R.D s|) ≤
      R.H s / (available s).card + δ*R.D s := by
  unfold D H d2 twiceD3
  apply (step_mono (g := fun t =>
    ∑ p ∈ R.edges, |crossing p.1 p.2 t - crossing p.1 p.2 s|) hd.1 ?_).trans
  · rw [step_sum R.edges (fun p t => |crossing p.1 p.2 t - crossing p.1 p.2 s|),
      sum_div,mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun p _ => crossing_variation hd _ _)
  intro y _
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem pair_variation (hd : DegreeCap δ s) :
    step s (fun t => |R.H t - R.H s|) ≤
      (2*δ)*R.H s := by
  unfold H twiceD3
  apply (step_mono (g := fun t =>
    ∑ p ∈ R.edges, |inside p.1 p.2 t - inside p.1 p.2 s|) hd.1 ?_).trans
  · rw [step_sum R.edges (fun p t => |inside p.1 p.2 t - inside p.1 p.2 s|),mul_sum]
    exact sum_le_sum (fun p _ => inside_variation hd _ _)
  intro y _
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

end Auxiliary.Row
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Row
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {y : ZMod N} {δ : ℝ} (R : Row N)

abbrev Coordinate (N : ℕ) := ℕ → Finset (ZMod N) → ℝ

def u : Coordinate N := fun j s =>
  R.weight*√(N:ℝ)*ratio R.D 1 s - 3*(j:ℝ)/√(N:ℝ)

def z : Coordinate N := fun _ s =>
  R.weight*((N:ℝ)/2)*ratio R.H 2 s - 3/2

def delta (X : Coordinate N) : Increment (ZMod N) := fun j s t => X (j+1) t - X j s

def stopped (X : Coordinate N) : Increment (ZMod N) :=
  fun j s t => if R.active t then delta X j s t else 0

def skip (X : Coordinate N) : Increment (ZMod N) :=
  fun j s t => R.stopped X j s t - delta X j s t

def firstPrice (s : Finset (ZMod N)) (δ A : ℝ) :=
  R.weight*√(N:ℝ)*(8*(A+R.D s*δ)/((available s).card:ℝ)^1) + 3/√(N:ℝ)

def secondPrice (s : Finset (ZMod N)) (δ A : ℝ) :=
  R.weight*((N:ℝ)/2)*(8*(A+R.H s*δ)/((available s).card:ℝ)^2)

theorem delta_u (j : ℕ) (s t : Finset (ZMod N)) :
    delta R.u j s t =
      R.weight*√(N:ℝ)*(ratio R.D 1 t-ratio R.D 1 s)-3/√(N:ℝ) := by
  unfold delta u
  push_cast
  ring

theorem delta_z (j : ℕ) (s t : Finset (ZMod N)) :
    delta R.z j s t = R.weight*((N:ℝ)/2)*(ratio R.H 2 t-ratio R.H 2 s) := by
  unfold delta z
  ring

theorem first_mono (s : Finset (ZMod N)) (δ : ℝ) : Monotone (R.firstPrice s δ) := by
  have := R.positive
  intro a b hab
  unfold firstPrice
  gcongr

theorem second_mono (s : Finset (ZMod N)) (δ : ℝ) : Monotone (R.secondPrice s δ) := by
  have := R.positive
  intro a b hab
  unfold secondPrice
  gcongr

theorem first_raw (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (hy : y ∈ available s)
    (j : ℕ) : |delta R.u j s (insert y s)| ≤ R.firstPrice s δ |R.D (insert y s)-R.D s| := by
  have := R.positive
  rw [R.delta_u]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ R.weight*√(N:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ 3/√(N:ℝ))]
  have hh := quotient_jump R.D 1 (.inl rfl) hd hδ hy
  rw [abs_of_nonneg (R.D_pos s)] at hh
  exact add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl

theorem second_raw (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (hy : y ∈ available s)
    (j : ℕ) : |delta R.z j s (insert y s)| ≤ R.secondPrice s δ |R.H (insert y s)-R.H s| := by
  have := R.positive
  rw [R.delta_z,abs_mul,abs_of_nonneg (by positivity : 0 ≤ R.weight*((N:ℝ)/2))]
  have hh := quotient_jump R.H 2 (.inr rfl) hd hδ hy
  rw [abs_of_nonneg (R.H_pos s)] at hh
  exact mul_le_mul_of_nonneg_left hh (by positivity)

omit [NeZero N] in
theorem stopped_le (X : Coordinate N) (j : ℕ) (s t : Finset (ZMod N)) :
    |R.stopped X j s t| ≤ |delta X j s t| := by
  unfold stopped
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

theorem first_variation (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (j : ℕ) :
    step s (fun t => |R.stopped R.u j s t|) ≤ R.firstPrice s δ
      (R.H s / (available s).card + δ*R.D s) := by
  let f := fun t => |R.D t - R.D s|
  have he : step s (fun t => R.firstPrice s δ (f t)) = R.firstPrice s δ (step s f) := by
    unfold firstPrice
    rw [step_add,step_const,step_scale,step_div,step_scale,step_add,step_const]
  apply le_trans _ (R.first_mono s δ (R.row_variation hd))
  rw [← he]
  exact step_mono hd.1 (fun y hy => (R.stopped_le _ _ _ _).trans (R.first_raw hd hδ hy j))

theorem second_variation (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (j : ℕ) :
    step s (fun t => |R.stopped R.z j s t|) ≤ R.secondPrice s δ ((2*δ)*R.H s) := by
  let f := fun t => |R.H t - R.H s|
  have he : step s (fun t => R.secondPrice s δ (f t)) = R.secondPrice s δ (step s f) := by
    unfold secondPrice
    rw [step_scale,step_div,step_scale,step_add,step_const]
  apply le_trans _ (R.second_mono s δ (R.pair_variation hd))
  rw [← he]
  exact step_mono hd.1 (fun y hy => (R.stopped_le _ _ _ _).trans (R.second_raw hd hδ hy j))

end Auxiliary.Row
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Row
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {y : ZMod N} {δ V : ℝ} {B : ℕ}
  (R : Row N)

theorem first_jump (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (h : RepCap s B)
    (hv : ((plusRow s R.root ∩ minusRow s R.root).card:ℝ) ≤ V)
    (hy : y ∈ available s) (j : ℕ) :
    |R.stopped R.u j s (insert y s)| ≤ R.firstPrice s δ (3*V + fall B) := by
  by_cases ha : R.active (insert y s)
  · exact (R.stopped_le _ _ _ _).trans ((R.first_raw hd hδ hy j).trans
      (R.first_mono s δ (R.row_change h hv hy ha)))
  have hn := (mean_cap hd).1.trans (mean_cap hd).2
  have hx := R.D_pos s
  have ht := R.positive
  have hv' : 0 ≤ V := le_trans (by positivity) hv
  simp only [stopped,ha,ite_false,abs_zero]
  unfold firstPrice fall
  positivity

theorem second_jump (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (hy : y ∈ available s) (j : ℕ) :
    |R.stopped R.z j s (insert y s)| ≤ R.secondPrice s δ (6*δ*(available s).card) :=
  (R.stopped_le _ _ _ _).trans ((R.second_raw hd hδ hy j).trans
    (R.second_mono s δ (R.pair_fall hd hy)))

theorem skip_bound (X : Coordinate N) (j : ℕ) (ha : R.active s) (hq : available s ≠ ∅)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ y ∈ available s, |delta X j s (insert y s)| ≤ C) :
    |step s (R.skip X j s)| ≤ 2*C/(available s).card := by
  let x := R.root
  let F := fun y : ZMod N => if y ∈ ({x,-x} : Finset (ZMod N)) then C else 0
  have he : ∀ y ∈ available s, |R.skip X j s (insert y s)| ≤ F y := by
    intro y hy
    by_cases ht : R.active (insert y s)
    · simp only [skip,stopped,ht,ite_true,sub_self,abs_zero]
      unfold F
      split <;> positivity
    have hm : y ∈ ({x,-x} : Finset (ZMod N)) := by
      by_contra hn
      simp only [mem_insert,mem_singleton,not_or] at hn
      apply ht
      refine ⟨fun h => (mem_insert.mp h).elim (Ne.symm hn.1) ha.1,?_⟩
      exact ha.2.imp_right (fun h hn' => (mem_insert.mp hn').elim (Ne.symm hn.2) h)
    simp only [skip,stopped,ht,ite_false,zero_sub,abs_neg,F,hm,ite_true]
    exact h _ hy
  apply (abs_average _ _).trans
  simp only [step,hq,ite_false]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sum_le_sum he).trans
  unfold F
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have ht : ((available s).filter (fun y => y ∈ ({x,-x} : Finset (ZMod N)))).card ≤ 2 := by
    apply (card_le_card (show _ ⊆ ({x,-x} : Finset (ZMod N)) from
      fun _ hy => (mem_filter.mp hy).2)).trans
    simpa using card_insert_le x ({-x} : Finset (ZMod N))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hc

theorem first_skip (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (ha : R.active s) (j : ℕ) :
    |step s (R.skip R.u j s)| ≤ 2*R.firstPrice s δ (R.D s + 3)/(available s).card := by
  have ht := R.positive
  have hn := R.D_pos s
  have hδ' := (mean_cap hd).1.trans (mean_cap hd).2
  apply R.skip_bound _ _ ha hd.1 (by unfold firstPrice;positivity)
  intro y hy
  apply (R.first_raw hd hδ hy j).trans
  apply R.first_mono
  exact abs_le.mpr ⟨by linarith [R.D_pos (insert y s)],by linarith [R.row_up s y]⟩

theorem second_skip (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (ha : R.active s) (j : ℕ) :
    |step s (R.skip R.z j s)| ≤ 2*R.secondPrice s δ (R.H s)/(available s).card := by
  have ht := R.positive
  have hn := R.H_pos s
  have hδ' := (mean_cap hd).1.trans (mean_cap hd).2
  apply R.skip_bound _ _ ha hd.1 (by unfold secondPrice;positivity)
  intro y hy
  apply (R.second_raw hd hδ hy j).trans
  apply R.second_mono
  exact abs_le.mpr ⟨by linarith [R.H_pos (insert y s)],by linarith [R.pair_jump_up s y]⟩

end Auxiliary.Row
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Row
variable {N : ℕ} [NeZero N] (R : Row N)

def centeredOpen (s : Finset (ZMod N)) (j : ℕ) :=
  freeze (ordinarySet s) (lpCenter (ordinarySet s) (uRow j s))

def firstLead (s : Finset (ZMod N)) (j : ℕ) :=
  2/√(N:ℝ)*R.z j s -
    R.weight*(∑ p ∈ crosses R.edges s, centeredOpen s j p.2)/(available s).card

def secondLead (s : Finset (ZMod N)) (j : ℕ) :=
  -(R.weight*√(N:ℝ)*(∑ p ∈ R.pairs s, centeredOpen s j p.2)/((available s).card:ℝ)^2)

def common (s : Finset (ZMod N)) :=
  ∑ p ∈ R.pairs s, ((danger s {p.1} ∩ danger s {p.2}).card:ℝ) / (available s).card

theorem swap_sum (s : Finset (ZMod N)) (f : ZMod N → ℝ) :
    ∑ p ∈ R.pairs s, f p.1 = ∑ p ∈ R.pairs s, f p.2 := by
  have hs : ∀ p ∈ R.pairs s, p.swap ∈ R.pairs s := by
    intro p hp
    obtain ⟨hl,h₁,h₂⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨R.symmetric hl,h₂,h₁⟩
  exact sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) hs hs
    (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p) (fun _ _ => rfl)

theorem hazard_pair_sum (s : Finset (ZMod N)) :
    ∑ p ∈ R.pairs s, (2*meanHazard s - hazard s {p.1,p.2}) =
      2*(∑ p ∈ R.pairs s, (meanHazard s - hazard s {p.2})) + R.common s := by
  have he : ∀ p : ZMod N × ZMod N, 2*meanHazard s - hazard s {p.1,p.2} =
      (meanHazard s - hazard s {p.1}) + (meanHazard s - hazard s {p.2}) +
      ((danger s {p.1} ∩ danger s {p.2}).card:ℝ) / (available s).card := by
    intro p
    rw [pair_hazard]
    ring
  simp only [he,sum_add_distrib]
  rw [R.swap_sum s (fun v => meanHazard s - hazard s {v}),two_mul,common]

theorem skip_step (X : Coordinate N) (j : ℕ) (s : Finset (ZMod N)) :
    step s (R.stopped X j s) = step s (delta X j s) + step s (R.skip X j s) := by
  unfold skip
  rw [step_sub]
  ring

theorem raw_u (j : ℕ) (s : Finset (ZMod N)) :
    step s (delta R.u j s) =
      R.weight*√(N:ℝ)*(step s (ratio R.D 1) - ratio R.D 1 s) - 3/√(N:ℝ) := by
  rw [funext (R.delta_u j s),step_sub,step_const,step_scale,step_sub,step_const]

theorem raw_z (j : ℕ) (s : Finset (ZMod N)) :
    step s (delta R.z j s) =
      R.weight*((N:ℝ)/2)*(step s (ratio R.H 2) - ratio R.H 2 s) := by
  rw [funext (R.delta_z j s),step_scale,step_sub,step_const]

theorem u_drift (j : ℕ) {s : Finset (ZMod N)} (hq : available s ≠ ∅) :
    step s (R.stopped R.u j s) - R.firstLead s j =
      R.weight*√(N:ℝ)*(step s (quotientError R.D 1 s) -
        (R.rejected s).card / ((available s).card:ℝ)^2) +
      R.weight*(∑ p ∈ crosses R.edges s, defect s j p.2) / (available s).card +
      step s (R.skip R.u j s) := by
  have hd : ∑ p ∈ crosses R.edges s, defect s j p.2 =
      √(N:ℝ)*(∑ p ∈ crosses R.edges s, (meanHazard s - hazard s {p.2})) +
        ∑ p ∈ crosses R.edges s, centeredOpen s j p.2 := by
    simp only [defect,sum_add_distrib,← mul_sum,centeredOpen]
  have hc : ∑ p ∈ R.edges, crossing p.1 p.2 s * (meanHazard s - hazard s {p.2}) =
      ∑ p ∈ crosses R.edges s, (meanHazard s - hazard s {p.2}) := by
    simp only [crossing,indicator,ite_mul,one_mul,zero_mul,← sum_filter,crosses]
  rw [R.skip_step,R.raw_u]
  unfold D
  rw [ratio_d2 _ hq,R.birth_sum,hc,hd,firstLead,z]
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hz : (N:ℝ)/√(N:ℝ) = √(N:ℝ) := by
    rw [div_eq_iff (by positivity),← sq,sq_sqrt hn.le]
  unfold ratio
  linear_combination (-R.weight*R.H s / ((available s).card:ℝ)^2) * hz

theorem z_drift (j : ℕ) {s : Finset (ZMod N)} (hq : available s ≠ ∅) :
    step s (R.stopped R.z j s) - R.secondLead s j =
      R.weight*((N:ℝ)/2)*(step s (quotientError R.H 2 s) +
        R.common s / ((available s).card:ℝ)^2) +
      R.weight*√(N:ℝ)*(∑ p ∈ R.pairs s, defect s j p.2) / ((available s).card:ℝ)^2 +
      step s (R.skip R.z j s) := by
  have hd : ∑ p ∈ R.pairs s, defect s j p.2 =
      √(N:ℝ)*(∑ p ∈ R.pairs s, (meanHazard s - hazard s {p.2})) +
        ∑ p ∈ R.pairs s, centeredOpen s j p.2 := by
    simp only [defect,sum_add_distrib,← mul_sum,centeredOpen]
  have hc : ∑ p ∈ R.edges, inside p.1 p.2 s * (2*meanHazard s - hazard s {p.1,p.2}) =
      ∑ p ∈ R.pairs s, (2*meanHazard s - hazard s {p.1,p.2}) := by
    simp only [inside,indicator,ite_mul,one_mul,zero_mul,← sum_filter,pairs]
  rw [R.skip_step,R.raw_z]
  unfold H
  rw [ratio_d3 _ hq,hc,R.hazard_pair_sum,hd,secondLead]
  have he := sq_sqrt (by positivity : 0 ≤ (N:ℝ))
  linear_combination
    (-R.weight*(∑ p ∈ R.pairs s, (meanHazard s - hazard s {p.2})) /
      ((available s).card:ℝ)^2) * he

end Auxiliary.Row
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Row
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {B : ℕ} {δ V : ℝ} (R : Row N)

theorem cross_arithmetic {p : ZMod N × ZMod N} (h : p ∈ crosses R.edges s) :
    p.2 ∈ arith s R.root := by
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp (R.cross_sub s h)
  obtain ⟨_,_,_,_,_,_,hc⟩ := mem_filter.mp hl
  apply mem_arith.mpr
  refine ⟨hb,?_⟩
  rcases hc with hc|hc|hc
  · right;left;rw [← hc,add_sub_cancel_right];exact ha
  · right;right;rw [← hc,add_sub_cancel_right];exact ha
  left;rw [add_comm,hc];exact ha

theorem crossing_exceptions (h : RepCap s B) :
    (((crosses R.edges s).filter (fun p => p.2 ∉ ordinarySet s)).card:ℝ) ≤
      3*(3*((B:ℝ)+2)+2) := by
  let T := (arith s R.root).filter (fun y => -y ∈ s) ∪ fixed N
  have ht : T.card ≤ 3*(B+2)+2 :=
    (card_union_le _ _).trans (Nat.add_le_add (h.opposite_endpoints R.nonzero) (fixed_card N))
  have he : (crosses R.edges s).filter (fun p => p.2 ∉ ordinarySet s) ⊆
      (link R.root).filter (fun p => p.2 ∈ T) := by
    intro p hp
    obtain ⟨ha,hn⟩ := mem_filter.mp hp
    obtain ⟨hl,_,hb⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨R.subset hl,?_⟩
    by_cases hh : p.2 = -p.2
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hh⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨R.cross_arithmetic ha,by
      by_contra ho
      exact hn (mem_filter.mpr ⟨hb,hh,ho⟩)⟩)
  exact_mod_cast (card_le_card he).trans
    ((fiber_loss R.root T Prod.snd (link_snd R.root)).trans (Nat.mul_le_mul_left 3 ht))

theorem inner_exceptions (s : Finset (ZMod N)) :
    (((R.pairs s).filter (fun p => p.2 ∉ ordinarySet s)).card:ℝ) ≤
      (oppositePairs R.root s).card + (6:ℝ) :=
  (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (R.pairs_sub s)))).trans
    (Paths.inner_exceptions R.root s)

theorem common_bound (h : RepCap s B) (hd : DegreeCap δ s) :
    |R.common s| ≤ R.H s * ((16*((B:ℝ)+2)+8)/(available s).card) + 4*δ := by
  let T := R.pairs s
  let A := (16*((B:ℝ)+2)+8)/((available s).card:ℝ)
  have hδ := (mean_cap hd).1.trans (mean_cap hd).2
  have hh : ∀ p ∈ T,
      |((danger s {p.1} ∩ danger s {p.2}).card:ℝ) / (available s).card| ≤
        A + if -p.1 = p.2 then δ else 0 := by
    intro p hp
    rw [abs_of_nonneg (by positivity)]
    split
    · apply le_add_of_nonneg_of_le (by unfold A;positivity)
      have he := (hazard_cap hd (mem_filter.mp hp).2.1).2
      apply le_trans _ he
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_left)) (by positivity)
    next hn =>
      rw [add_zero]
      obtain ⟨hl,_⟩ := mem_filter.mp (R.pairs_sub s hp)
      have hne := (mem_filter.mp hl).2.1
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast h.danger_inter hne hn
  have hc : (T.filter (fun p => -p.1=p.2)).card ≤ 4 :=
    (card_le_card (filter_subset_filter _ (R.pairs_sub s))).trans
      (reverse_count R.nonzero (available s))
  unfold common
  apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hh)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul,R.H_count]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hδ)

end Auxiliary.Row
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Row
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {B : ℕ} {δ V : ℝ} (R : Row N)

def uPrice (s : Finset (ZMod N)) (B : ℕ) (V δ : ℝ) :=
  R.weight*√(N:ℝ)*(taylorPrice R.D 1 s δ (R.H s/(available s).card + δ*R.D s) +
      (R.rejected s).card/((available s).card:ℝ)^2) +
    R.weight*(R.D s * ordinaryPrice s B V δ + (3*(3*((B:ℝ)+2)+2))*(√(N:ℝ)*δ)) /
      (available s).card + 2*R.firstPrice s δ (R.D s+3) / (available s).card

def zPrice (s : Finset (ZMod N)) (B : ℕ) (V δ : ℝ) :=
  R.weight*((N:ℝ)/2)*(taylorPrice R.H 2 s δ ((2*δ)*R.H s) +
    (R.H s * ((16*((B:ℝ)+2)+8)/(available s).card) + 4*δ)/((available s).card:ℝ)^2) +
    R.weight*√(N:ℝ)*(R.H s * ordinaryPrice s B V δ +
      ((oppositePairs R.root s).card+6)*(√(N:ℝ)*δ)) /
      ((available s).card:ℝ)^2 + 2*R.secondPrice s δ (R.H s) / (available s).card

theorem u_bound (H : Paths.LocalRows s B V δ) (ha : (ordinarySet s).Nonempty)
    (hr : R.active s) (j : ℕ) :
    |step s (R.stopped R.u j s) - R.firstLead s j| ≤ R.uPrice s B V δ := by
  have hw := R.positive
  have he := defect_total (crosses R.edges s) Prod.snd
    (fun _ h => (mem_filter.mp h).2.2) (H.price_pos ha) H.degree j
    (fun _ h => defect_bound H.rep H.degree H.overlap j h)
    (R.crossing_exceptions H.rep)
  rw [← R.D_count] at he
  have hp := R.first_skip H.degree H.half hr j
  have ht := taylor_bound _ 1 (.inl rfl) H.degree H.half (R.row_variation H.degree)
  rw [R.u_drift j H.degree.1]
  unfold uPrice
  apply (abs_add_le _ _).trans
  apply add_le_add _ hp
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ R.weight*√(N:ℝ)),abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (available s).card),abs_mul,abs_of_nonneg hw.le]
  apply add_le_add _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hw.le) (by positivity))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_sub _ _).trans (add_le_add ht (abs_of_nonneg (by positivity)).le)

theorem z_bound (H : Paths.LocalRows s B V δ) (ha : (ordinarySet s).Nonempty)
    (hr : R.active s) (j : ℕ) :
    |step s (R.stopped R.z j s) - R.secondLead s j| ≤ R.zPrice s B V δ := by
  have hw := R.positive
  have he := defect_total (R.pairs s) Prod.snd
    (fun _ h => (mem_filter.mp h).2.2) (H.price_pos ha) H.degree j
    (fun _ h => defect_bound H.rep H.degree H.overlap j h)
    (R.inner_exceptions s)
  rw [← R.H_count] at he
  have hp := R.second_skip H.degree H.half hr j
  have ht := taylor_bound _ 2 (.inr rfl) H.degree H.half (R.pair_variation H.degree)
  have hc := R.common_bound H.rep H.degree
  rw [R.z_drift j H.degree.1]
  unfold zPrice
  apply (abs_add_le _ _).trans
  apply add_le_add _ hp
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ R.weight*((N:ℝ)/2)),abs_div,
    abs_of_nonneg (sq_nonneg ((available s).card:ℝ)),abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ R.weight*√(N:ℝ))]
  apply add_le_add _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by positivity)) (by positivity))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_nonneg (sq_nonneg ((available s).card:ℝ))]
  exact add_le_add ht (div_le_div_of_nonneg_right hc (by positivity))

end Auxiliary.Row
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {v J e : ℝ}

omit [NeZero N] in
theorem row_injective : Function.Injective (fun R : Row N => (R.kind,R.root)) := by
  rintro ⟨k,x,hx,hk⟩ ⟨l,y,hy,hl⟩ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  rfl

instance : Fintype (Row N) := Fintype.ofInjective _ row_injective

theorem row_card (N : ℕ) [NeZero N] : Fintype.card (Row N) ≤ 4*N := by
  have h := Fintype.card_le_of_injective (fun R : Row N => (R.kind,R.root)) row_injective
  rw [Fintype.card_prod,ZMod.card,show Fintype.card Kind = 4 by decide] at h
  exact h

structure Budget (s : Finset (ZMod N)) (J v e : ℝ) where
  B : ℕ
  V : ℝ
  δ : ℝ
  rows : Paths.LocalRows s B V δ
  nonempty : (ordinarySet s).Nonempty
  jump : 0 ≤ J
  variance : 0 ≤ v
  bias : 0 ≤ e
  overlap : ∀ R : Row N, R.active s →
    ((plusRow s R.root ∩ minusRow s R.root).card:ℝ) ≤ V
  first : ∀ R : Row N, R.active s →
    R.firstPrice s δ (3*V+fall B) ≤ J ∧
    J * R.firstPrice s δ (R.H s/(available s).card + δ*R.D s) ≤ v
  second : ∀ R : Row N, R.active s →
    R.secondPrice s δ (6*δ*(available s).card) ≤ J ∧
    J * R.secondPrice s δ ((2*δ)*R.H s) ≤ v
  prices : ∀ R : Row N, R.active s → R.uPrice s B V δ ≤ e ∧ R.zPrice s B V δ ≤ e

namespace Budget
variable (T : Budget s J v e)

include T in
theorem inactive (R : Row N) (hr : ¬R.active s) (j : ℕ) (X : Row.Coordinate N) :
    IncrementBounds s j J v (R.stopped X) := by
  have he : ∀ y ∈ available s, |R.stopped X j s (insert y s)| ≤ 0 := by
    intro y _
    have h : ¬R.active (insert y s) := fun h => hr (R.active_anti (subset_insert _ _) h)
    simp [Row.stopped,h]
  have hh := step_mono (f := fun t => |R.stopped X j s t|) (g := fun _ => 0) T.rows.degree.1 he
  rw [step_const] at hh
  exact ⟨fun y hy => (he y hy).trans T.jump,
    (mul_nonpos_of_nonneg_of_nonpos T.jump hh).trans T.variance⟩

include T in
theorem first_bound (R : Row N) (j : ℕ) :
    IncrementBounds s j J v (R.stopped R.u) := by
  by_cases hr : R.active s
  · obtain ⟨ha,hb⟩ := T.first R hr
    exact ⟨fun _ hy => (R.first_jump T.rows.degree T.rows.half T.rows.rep (T.overlap R hr) hy j).trans ha,
      (mul_le_mul_of_nonneg_left (R.first_variation T.rows.degree T.rows.half j) T.jump).trans hb⟩
  exact T.inactive R hr j _

include T in
theorem second_bound (R : Row N) (j : ℕ) :
    IncrementBounds s j J v (R.stopped R.z) := by
  by_cases hr : R.active s
  · obtain ⟨ha,hb⟩ := T.second R hr
    exact ⟨fun _ hy => (R.second_jump T.rows.degree T.rows.half hy j).trans ha,
      (mul_le_mul_of_nonneg_left (R.second_variation T.rows.degree T.rows.half j) T.jump).trans hb⟩
  exact T.inactive R hr j _

include T in
theorem local_errors (R : Row N) (hr : R.active s) (j : ℕ) :
    |step s (R.stopped R.u j s) - R.firstLead s j| ≤ e ∧
    |step s (R.stopped R.z j s) - R.secondLead s j| ≤ e :=
  ⟨(R.u_bound T.rows T.nonempty hr j).trans (T.prices R hr).1,
   (R.z_bound T.rows T.nonempty hr j).trans (T.prices R hr).2⟩

end Budget
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Row
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {j : ℕ} {a : ℝ} (R : Row N)

theorem centered_bound (ha : (ordinarySet s).Nonempty) (hn : 0 ≤ a)
    (h : ∀ y ∈ ordinarySet s, |uRow j s y| ≤ a) (y : ZMod N) :
    |centeredOpen s j y| ≤ 2*a := by
  unfold centeredOpen freeze
  split
  next hy => exact Mixing.center_sup ha _ h _ hy
  rw [abs_zero]
  positivity

def r (N j : ℕ) := (3*(j:ℝ)/√(N:ℝ)+1)/√(N:ℝ)

theorem first_scale (h : |R.u j s| ≤ 1) :
    R.weight*R.D s / (available s).card ≤ r N j := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  unfold r
  rw [le_div_iff₀ (by positivity)]
  unfold u ratio at h
  rw [pow_one] at h
  apply le_trans (b := R.weight*√(N:ℝ)*(R.D s / (available s).card))
  · exact le_of_eq (by ring)
  linarith [(abs_le.mp h).2]

theorem second_scale (h : |R.z j s| ≤ 1) :
    R.weight*√(N:ℝ)*R.H s / ((available s).card:ℝ)^2 ≤ 5/√(N:ℝ) := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [le_div_iff₀ (by positivity)]
  unfold z ratio at h
  apply le_trans (b := 2*(R.weight*((N:ℝ)/2)*(R.H s/((available s).card:ℝ)^2)))
  · exact le_of_eq (by
      linear_combination (R.weight * R.H s / ((available s).card:ℝ)^2) * sq_sqrt hn.le)
  linarith [(abs_le.mp h).2]

theorem first_abs (ha : (ordinarySet s).Nonempty) (hn : 0 ≤ a)
    (h : ∀ y ∈ ordinarySet s, |uRow j s y| ≤ a) (hx : |R.u j s| ≤ 1) :
    |R.firstLead s j| ≤ (2/√(N:ℝ))*|R.z j s| + r N j * (2*a) := by
  have hw := R.positive
  have ht := sum_le_sum (s := crosses R.edges s) (fun p _ => centered_bound ha hn h p.2)
  rw [sum_const,nsmul_eq_mul,← R.D_count] at ht
  unfold firstLead
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2/√(N:ℝ)),abs_div,abs_mul,abs_of_nonneg hw.le,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (available s).card)]
  apply add_le_add le_rfl
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((abs_sum_le_sum_abs _ _).trans ht) hw.le) (by positivity)).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (R.first_scale hx) (by positivity))

theorem second_abs (ha : (ordinarySet s).Nonempty) (hn : 0 ≤ a)
    (h : ∀ y ∈ ordinarySet s, |uRow j s y| ≤ a) (hx : |R.z j s| ≤ 1) :
    |R.secondLead s j| ≤ (5/√(N:ℝ)) * (2*a) := by
  have hw := R.positive
  have ht := sum_le_sum (s := R.pairs s) (fun p _ => centered_bound ha hn h p.2)
  rw [sum_const,nsmul_eq_mul,← R.H_count] at ht
  unfold secondLead
  rw [abs_neg,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ R.weight*√(N:ℝ)),
    abs_of_nonneg (sq_nonneg ((available s).card:ℝ))]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((abs_sum_le_sum_abs _ _).trans ht) (by positivity)) (by positivity)).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (R.second_scale hx) (by positivity))

end Auxiliary.Row
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {G : ℕ → Finset (ZMod N) → Prop}
  {n : ℕ} {V J b : ℝ}

def legalSize (i : ℕ) (s : Finset (ZMod N)) :=
  ∀ R : Row N, R.active s → |R.u i s| ≤ 1 ∧ |R.z i s| ≤ 1

structure Control (G : ℕ → Finset (ZMod N) → Prop) (n : ℕ) (V J : ℝ) where
  jump : ℕ → ℝ
  variance : ℕ → ℝ
  bias : ℕ → ℝ
  positive : 0 < J
  cap : ∀ i < n, jump i ≤ J
  nonneg : ∀ i, 0 ≤ variance i
  error : ∀ i, 0 ≤ bias i
  total : (∑ i ∈ range n, variance i) ≤ V
  budget : ∀ i < n, ∀ s, G i s → Budget s (jump i) (variance i) (bias i)
  size : ∀ i < n, ∀ s, G i s → legalSize i s

def first (R : Row N) := R.stopped R.u
def second (R : Row N) := R.stopped R.z
def rowQuiet (G : ℕ → Finset (ZMod N) → Prop) (n : ℕ) (b : ℝ)
    (w : Stream (ZMod N)) := quiet G univ first n 0 b w ∧ quiet G univ second n 0 b w

namespace Control
variable (T : Control G n V J)

include T in
theorem noise (R : Row N) : NoiseBudget G (first R) n 0 V J ∧ NoiseBudget G (second R) n 0 V J := by
  have hV : (∑ i ∈ range n, T.variance (0+i)) ≤ V := by simpa using T.total
  constructor
  · refine ⟨T.positive,T.jump,T.variance,T.nonneg,hV,?_⟩
    intro j _ hj s hs
    rw [zero_add] at hj
    let H := T.budget j hj s hs
    exact ⟨H.rows.degree.1,T.cap _ hj,H.first_bound R j⟩
  refine ⟨T.positive,T.jump,T.variance,T.nonneg,hV,?_⟩
  intro j _ hj s hs
  rw [zero_add] at hj
  let H := T.budget j hj s hs
  exact ⟨H.rows.degree.1,T.cap _ hj,H.second_bound R j⟩

include T in
theorem simultaneous (hb : 0 < b) :
    expect n ∅ (fun w => mark (¬rowQuiet G n b w)) ≤
      16*N*exp (-(b^2)/(4*V+2*b*(2*J))) := by
  have h₁ := noise_union univ (fun R _ => (T.noise R).1) n le_rfl ∅ hb
  have h₂ := noise_union univ (fun R _ => (T.noise R).2) n le_rfl ∅ hb
  have he : ∀ w, mark (¬rowQuiet G n b w) ≤ mark (¬quiet G univ first n 0 b w) +
      mark (¬quiet G univ second n 0 b w) := by
    intro w
    unfold rowQuiet mark
    split_ifs <;> norm_num
    tauto
  apply (expect_mono n ∅ he).trans
  have hh := expect_linear n (∅ : Finset (ZMod N))
    (fun w => mark (¬quiet G univ first n 0 b w))
    (fun w => mark (¬quiet G univ second n 0 b w)) 1
  simp only [one_mul] at hh
  rw [hh]
  apply (add_le_add h₁ h₂).trans
  rw [card_univ]
  have hc : (Fintype.card (Row N):ℝ) ≤ 4*N := by exact_mod_cast row_card N
  linarith [mul_le_mul_of_nonneg_right hc (exp_pos (-(b^2)/(4*V+2*b*(2*J)))).le]

end Control
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {G : ℕ → Finset (ZMod N) → Prop}
  {w : Stream (ZMod N)} {n j o : ℕ} {V J b : ℝ}

omit [NeZero N] in
theorem remain_active (hw : Monotone w) {R : Row N} (ha : R.active (w (o+j))) :
    ∀ l ≤ j, R.active (w (o+l)) :=
  fun _ h => R.active_anti (hw (Nat.add_le_add_left h _)) ha

omit [NeZero N] in
theorem restart_sum (hw : Monotone w) {R : Row N} (ha : R.active (w (o+j)))
    (X : Row.Coordinate N) :
    (∑ l ∈ range j, R.stopped X (o+l) (w (o+l)) (w (o+l+1))) =
      X (o+j) (w (o+j)) - X o (w o) := by
  let f := fun i => X (o+i) (w (o+i))
  have h : ∀ l ∈ range j, R.stopped X (o+l) (w (o+l)) (w (o+l+1)) = f (l+1) - f l := by
    intro l hl
    have ht : R.active (w (o+l+1)) := remain_active hw ha (l+1) (mem_range.mp hl)
    simp only [Row.stopped,ht,ite_true]
    exact rfl
  rw [sum_congr rfl h,sum_range_sub]
  rfl

theorem restart_lead (hw : Monotone w) (hg : activeUntil G 0 (o+j) w)
    (hj : o+j ≤ n) {R : Row N} (ha : R.active (w (o+j)))
    (X : Row N → Row.Coordinate N)
    (hq : quiet G univ (fun A : Row N => A.stopped (X A)) n 0 b w)
    (err L : ℕ → ℝ)
    (h : ∀ l < j,
      |step (w (o+l)) (R.stopped (X R) (o+l) (w (o+l))) - L l| ≤ err l) :
    |X R (o+j) (w (o+j))| ≤
      |X R o (w o)| + 2*b + (∑ l ∈ range j, err l) + ∑ l ∈ range j, |L l| := by
  have he := accumulated_error hq hj hg (fun A => X A o (w o)) (fun i _ => L i) err R (mem_univ _) h
  unfold accumulated at he
  rw [restart_sum hw ha,add_sub_cancel] at he
  have ht := (abs_add_le (X R (o+j) (w (o+j)) - ∑ l ∈ range j, L l)
      (∑ l ∈ range j, L l)).trans (add_le_add he (abs_sum_le_sum_abs _ _))
  rwa [sub_add_cancel] at ht

theorem Control.prefix (T : Control G n V J) (hw : Monotone w) (hg : activeUntil G 0 (o+j) w)
    (hj : o+j ≤ n) {R : Row N} (ha : R.active (w (o+j)))
    (hq : rowQuiet G n b w) :
    let E := 2*b + ∑ l ∈ range j, T.bias (o+l)
    |R.u (o+j) (w (o+j))| ≤ |R.u o (w o)| + E +
      ∑ l ∈ range j, |R.firstLead (w (o+l)) (o+l)| ∧
    |R.z (o+j) (w (o+j))| ≤ |R.z o (w o)| + E +
      ∑ l ∈ range j, |R.secondLead (w (o+l)) (o+l)| := by
  intro E
  have ht : ∀ l < j, G (o+l) (w (o+l)) := by
    intro l hl
    simpa using hg (o+l) (by omega)
  have he := fun l (hl : l < j) => (T.budget (o+l) (by omega) _ (ht l hl)).local_errors
    R (remain_active hw ha l hl.le) (o+l)
  unfold E
  simp only [← add_assoc]
  constructor
  · exact restart_lead hw hg hj ha Row.u hq.1 (fun l => T.bias (o+l))
      (fun l => R.firstLead (w (o+l)) (o+l)) (fun l h => (he l h).1)
  exact restart_lead hw hg hj ha Row.z hq.2 (fun l => T.bias (o+l))
    (fun l => R.secondLead (w (o+l)) (o+l)) (fun l h => (he l h).2)

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {i : ℕ}

def Row.cost (i : ℕ) (s : Finset (ZMod N)) (R : Row N) :=
  if R.active s then |R.u i s| + |R.z i s| else 0

def scores (i : ℕ) (s : Finset (ZMod N)) := insert 0 (univ.image (Row.cost i s))

def error (i : ℕ) (s : Finset (ZMod N)) :=
  (scores i s).sup' (insert_nonempty _ _) id

theorem error_le {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ R : Row N, R.active s → |R.u i s| + |R.z i s| ≤ C) : error i s ≤ C := by
  apply sup'_le
  intro x hx
  rcases mem_insert.mp hx with he|he
  · exact he.symm ▸ hc
  obtain ⟨R,_,rfl⟩ := mem_image.mp he
  simp only [id,Row.cost]
  split
  next hr => exact h _ hr
  exact hc

theorem error_nonneg (i : ℕ) (s : Finset (ZMod N)) : 0 ≤ error i s :=
  le_sup' id (mem_insert_self _ _)

theorem row_below (R : Row N) (hr : R.active s) (i : ℕ) :
    |R.u i s| + |R.z i s| ≤ error i s := by
  have h : Row.cost i s R ∈ scores i s := mem_insert_of_mem (mem_image_of_mem _ (mem_univ R))
  have ht := le_sup' id h
  change Row.cost i s R ≤ error i s at ht
  simpa only [Row.cost,hr,ite_true] using ht

theorem ordinary_below {x : ZMod N} (hx : x ∈ ordinarySet s) (i : ℕ) :
    |uRow i s x| + |zRow i s x| ≤ error i s := by
  obtain ⟨ha,hn,ho⟩ := mem_filter.mp hx
  let R : Row N := ⟨.ordinary,x,available_ne_zero ha,by simp [hn]⟩
  have hr : R.active s := ⟨(mem_available.mp ha).1,Or.inr ho⟩
  have hu : uRow i s x = R.u i s := by
    simp [R,Row.u,Row.weight,Row.D,Row.edges,ratio,uRow]
    ring
  have hz : zRow i s x = R.z i s := by
    simp [R,Row.z,Row.weight,Row.H,Row.edges,ratio,zRow]
    ring
  rw [hu,hz]
  exact row_below R hr i

def feedback (N i : ℕ) := 2*Row.r N i + 10/√(N:ℝ)
def amplification (N i : ℕ) := 2/√(N:ℝ) + feedback N i

theorem feedback_nonneg (N i : ℕ) : 0 ≤ feedback N i := by
  unfold feedback Row.r
  positivity

theorem amplification_nonneg (N i : ℕ) : 0 ≤ amplification N i :=
  add_nonneg (by positivity) (feedback_nonneg N i)

theorem combined_lead (R : Row N) (hr : R.active s) (ha : (ordinarySet s).Nonempty)
    (hs : legalSize i s) {a : ℝ} (hn : 0 ≤ a) (h : ∀ y ∈ ordinarySet s, |uRow i s y| ≤ a) :
    |R.firstLead s i| + |R.secondLead s i| ≤
      2/√(N:ℝ)*|R.z i s| + feedback N i*a := by
  obtain ⟨hu,hz⟩ := hs R hr
  apply (add_le_add (R.first_abs ha hn h hu) (R.second_abs ha hn h hz)).trans
  unfold feedback
  exact le_of_eq (by ring)

theorem absolute_lead (R : Row N) (hr : R.active s) (ha : (ordinarySet s).Nonempty)
    (hs : legalSize i s) :
    |R.firstLead s i| + |R.secondLead s i| ≤ amplification N i * error i s := by
  apply (combined_lead R hr ha hs (error_nonneg i s) (fun _ hy =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans (ordinary_below hy i))).trans
  rw [amplification,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (row_below R hr i)) (by positivity)) le_rfl

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G : ℕ → Finset (ZMod N) → Prop}
  {w : Stream (ZMod N)} {n j o : ℕ} {V J b : ℝ}

omit [NeZero N] in
theorem prefix_active (hg : activeUntil G 0 (o+j) w) {l : ℕ} (hl : l ≤ j) :
    activeUntil G 0 (o+l) w := fun i h => hg i (by omega)

omit [NeZero N] in
theorem at_time (hg : activeUntil G 0 (o+j) w) (l : ℕ) (hl : l < j) :
    G (o+l) (w (o+l)) := by simpa using hg (o+l) (by omega)

namespace Control
variable (T : Control G n V J)

def allowance (b : ℝ) := 2*b + ∑ l ∈ range n, T.bias l

theorem allow_pos (hb : 0 ≤ b) : 0 ≤ T.allowance b :=
  add_nonneg (by positivity) (sum_nonneg (fun _ _ => T.error _))

theorem allow_mono (b : ℝ) (hj : o+j ≤ n) :
    2*b + ∑ l ∈ range j, T.bias (o+l) ≤ T.allowance b := by
  have h := sum_le_sum_of_subset_of_nonneg (range_mono hj)
    (fun i _ _ => T.error i)
  rw [sum_range_add] at h
  apply add_le_add le_rfl
  exact (le_add_of_nonneg_left (sum_nonneg (s := range o) (fun i _ => T.error i))).trans h

theorem row_control (hw : Monotone w) (hg : activeUntil G 0 (o+j) w)
    (hj : o+j ≤ n) {R : Row N} (ha : R.active (w (o+j))) (hq : rowQuiet G n b w)
    (F : ℕ → ℝ)
    (hf : ∀ l < j, |R.firstLead (w (o+l)) (o+l)| + |R.secondLead (w (o+l)) (o+l)| ≤ F l) :
    |R.u (o+j) (w (o+j))| + |R.z (o+j) (w (o+j))| ≤
      Auxiliary.error o (w o) + 2*T.allowance b + ∑ l ∈ range j, F l := by
  obtain ⟨hu,hz⟩ := T.prefix hw hg hj ha hq
  have ht := sum_le_sum (s := range j) (fun l h => hf l (mem_range.mp h))
  rw [sum_add_distrib] at ht
  have hi := row_below R (show R.active (w o) from remain_active hw ha 0 (by omega)) o
  linarith [T.allow_mono b hj]

theorem grow (hw : Monotone w) (hg : activeUntil G 0 (o+j) w)
    (hj : o+j ≤ n) (hb : 0 ≤ b) (hq : rowQuiet G n b w) :
    Auxiliary.error (o+j) (w (o+j)) ≤
      (Auxiliary.error o (w o) + 2*T.allowance b) * exp (∑ l ∈ range j, amplification N (o+l)) := by
  apply gronwall (fun l => Auxiliary.error (o+l) (w (o+l))) (fun l => amplification N (o+l)) j
    (add_nonneg (error_nonneg _ _) (mul_nonneg (by norm_num) (T.allow_pos hb)))
    (fun _ _ => amplification_nonneg _ _)
  intro i hi
  apply error_le
  · exact add_nonneg (add_nonneg (error_nonneg _ _) (mul_nonneg (by norm_num) (T.allow_pos hb)))
      (sum_nonneg (fun l _ => mul_nonneg (amplification_nonneg _ _) (error_nonneg _ _)))
  intro R hr
  apply T.row_control hw (prefix_active hg hi) (by omega) hr hq
  intro l hl
  have h := at_time hg l (hl.trans_le hi)
  exact absolute_lead R (remain_active hw hr l hl.le)
    (T.budget _ (by omega) _ h).nonempty (T.size _ (by omega) _ h)

end Control
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G : ℕ → Finset (ZMod N) → Prop}
  {w : Stream (ZMod N)} {n j o : ℕ} {V J b a : ℝ}

def improvedZ (N j : ℕ) (I B a : ℝ) := I + B + j*((5/√(N:ℝ))*(2*a))

def improved (N o j : ℕ) (I B a : ℝ) :=
  I + 2*B + ∑ l ∈ range j,
    (2/√(N:ℝ)*improvedZ N j I B a + feedback N (o+l)*a)

namespace Control
variable (T : Control G n V J)

theorem z_control (hw : Monotone w) (hg : activeUntil G 0 (o+j) w)
    (hj : o+j ≤ n) (hq : rowQuiet G n b w)
    (hn : 0 ≤ a) (ha : ∀ l < j, ∀ x ∈ ordinarySet (w (o+l)), |uRow (o+l) (w (o+l)) x| ≤ a)
    {R : Row N} (hr : R.active (w (o+j))) :
    |R.z (o+j) (w (o+j))| ≤ improvedZ N j (Auxiliary.error o (w o)) (T.allowance b) a := by
  have hh := (T.prefix hw hg hj hr hq).2
  have he := row_below R (show R.active (w o) from remain_active hw hr 0 (by omega)) o
  have ht : ∀ l ∈ range j, |R.secondLead (w (o+l)) (o+l)| ≤ (5/√(N:ℝ)) * (2*a) := by
    intro l hl
    have hh := mem_range.mp hl
    have hs := at_time hg l hh
    exact R.second_abs (T.budget _ (by omega) _ hs).nonempty hn (ha l hh)
      (T.size _ (by omega) _ hs R (remain_active hw hr l hh.le)).2
  have hb := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul,card_range] at hb
  unfold improvedZ
  linarith [T.allow_mono b hj,abs_nonneg (R.u o (w o))]

theorem improve (hw : Monotone w) (hg : activeUntil G 0 (o+j) w)
    (hj : o+j ≤ n) (hb : 0 ≤ b) (hq : rowQuiet G n b w)
    (hn : 0 ≤ a) (ha : ∀ l < j, ∀ x ∈ ordinarySet (w (o+l)), |uRow (o+l) (w (o+l)) x| ≤ a) :
    Auxiliary.error (o+j) (w (o+j)) ≤
      improved N o j (Auxiliary.error o (w o)) (T.allowance b) a := by
  have hi := error_nonneg o (w o)
  have ht := T.allow_pos hb
  unfold improved
  apply error_le
  · apply add_nonneg (by positivity)
    apply sum_nonneg
    intro l _
    have hf := feedback_nonneg N (o+l)
    unfold improvedZ
    positivity
  intro R hr
  apply T.row_control hw hg hj hr hq
  intro l hl
  have hs := at_time hg l hl
  have hr' := remain_active hw hr l hl.le
  have he := T.z_control hw (prefix_active hg hl.le) (by omega) hq hn
    (fun i h => ha i (h.trans hl)) hr'
  apply (combined_lead R hr' (T.budget _ (by omega) _ hs).nonempty
    (T.size _ (by omega) _ hs) hn (ha l hl)).trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply he.trans
  unfold improvedZ
  gcongr

end Control
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G : ℕ → Finset (ZMod N) → Prop}
  {w : Stream (ZMod N)} {n j o : ℕ} {V J b a : ℝ}

def logQuiet (G : ℕ → Finset (ZMod N) → Prop) (n : ℕ) (b : ℝ) (w : Stream (ZMod N)) :=
  quiet G univ (fun _ : Unit => logJump) n 0 b w

def logCap (N j : ℕ) (δ : ℝ) := 2*δ + (3*(j:ℝ)/N + 3/(2*N))

structure LogControl (T : Control G n V J) : Prop where
  jump : ∀ i, ∀ hi : i < n, ∀ s, ∀ hs : G i s,
    logCap N i (T.budget i hi s hs).δ ≤ T.jump i
  variance : ∀ i, ∀ hi : i < n, ∀ s, ∀ hs : G i s,
    T.jump i * logCap N i (T.budget i hi s hs).δ ≤ T.variance i
  cost : ∀ i, ∀ hi : i < n, ∀ s, ∀ hs : G i s,
    let R := T.budget i hi s hs
    logPrice s R.B R.V R.δ ≤ T.bias i

namespace LogControl
variable {T : Control G n V J} (L : LogControl T)

include L in
theorem noise :
    NoiseBudget G logJump n 0 V J := by
  have hv : (∑ i ∈ range n, T.variance (0+i)) ≤ V := by simpa using T.total
  refine ⟨T.positive,T.jump,T.variance,T.nonneg,hv,?_⟩
  intro i _ hi s hs
  rw [zero_add] at hi
  let R := T.budget i hi s hs
  have hh : ∀ y ∈ available s, |logJump i s (insert y s)| ≤ logCap N i R.δ := by
    intro y hy
    rw [logJump_eq]
    apply (abs_add_le _ _).trans
    exact add_le_add (log_remainder s R.rows.degree R.rows.half hy).2.2
      (abs_of_nonneg (by positivity)).le
  refine ⟨R.rows.degree.1,T.cap i hi,fun y hy => (hh y hy).trans (L.jump i hi s hs),?_⟩
  have h := step_mono (f := fun t => |logJump i s t|) (g := fun _ => logCap N i R.δ) R.rows.degree.1 hh
  rw [step_const] at h
  exact (mul_le_mul_of_nonneg_left h R.jump).trans (L.variance i hi s hs)

include L in
theorem probability (hb : 0 < b) :
    expect n ∅ (fun w => mark (¬logQuiet G n b w)) ≤
      2*exp (-(b^2)/(4*V+2*b*(2*J))) := by
  have h := noise_union (G := G) (f := fun _ : Unit => logJump)
    univ (fun _ _ => L.noise) n le_rfl ∅ hb
  simpa only [logQuiet,card_univ,Fintype.card_unit,Nat.cast_one,one_mul] using h

include L in
theorem growth (hg : activeUntil G 0 (o+j) w) (hj : o+j ≤ n) (hq : logQuiet G n b w)
    (hn : 0 ≤ a) (ha : ∀ l < j, ∀ x ∈ ordinarySet (w (o+l)), |uRow (o+l) (w (o+l)) x| ≤ a) :
    |logRow (o+j) (w (o+j))| ≤ |logRow o (w o)| + T.allowance b + j*(a/√(N:ℝ)) := by
  let F := fun i => logRow (o+i) (w (o+i))
  let m := fun l => lpMean (ordinarySet (w (o+l))) (uRow (o+l) (w (o+l)))
  let f := fun l => -(m l / √(N:ℝ))
  have hd : ∀ l < j, |step (w (o+l)) (logJump (o+l) (w (o+l))) - f l| ≤ T.bias (o+l) := by
    intro l hl
    have hs := at_time hg l hl
    let R := T.budget (o+l) (by omega) _ hs
    unfold f
    rw [sub_neg_eq_add]
    exact (R.rows.log_bound R.nonempty _).trans (L.cost _ (by omega) _ hs)
  have he := accumulated_error hq hj hg (fun _ => F 0) (fun i _ => f i)
    (fun i => T.bias (o+i)) () (mem_univ _) hd
  have hsum : (∑ l ∈ range j, logJump (o+l) (w (o+l)) (w (o+l+1))) = F j - F 0 :=
    sum_range_sub F j
  unfold accumulated at he
  rw [hsum,add_sub_cancel] at he
  have hf : ∀ l ∈ range j, |f l| ≤ a/√(N:ℝ) := by
    intro l hl
    have hs := at_time hg l (mem_range.mp hl)
    have hlt := mem_range.mp hl
    have hne := (T.budget (o+l) (by omega) _ hs).nonempty
    have ht := lpMean_le hne (by norm_num : (1:ℝ) ≤ 1) (uRow (o+l) (w (o+l)))
    unfold f
    rw [abs_neg,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    apply ht.trans
    apply le_trans (b := lpSize (ordinarySet (w (o+l))) 1 (fun _ => a))
    · apply lpSize_mono (by norm_num)
      intro x hx
      rw [abs_of_nonneg hn]
      exact ha l (mem_range.mp hl) x hx
    rw [lpSize_constant hne (by norm_num),abs_of_nonneg hn]
  have ht := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hf)
  rw [sum_const,nsmul_eq_mul,card_range] at ht
  have hh := (abs_add_le (F j - ∑ l ∈ range j, f l) _).trans (add_le_add he ht)
  rw [sub_add_cancel] at hh
  apply hh.trans
  rw [add_assoc (|F 0|) (2*b)]
  exact add_le_add (add_le_add le_rfl (T.allow_mono b hj)) le_rfl

end LogControl
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G : ℕ → Finset (ZMod N) → Prop}
  {w : Stream (ZMod N)} {n j o : ℕ} {V J b a I : ℝ}

def tight (i : ℕ) (s : Finset (ZMod N)) (I : ℝ) : Prop :=
  error i s ≤ I ∧ |logRow i s| ≤ I

def update (N o j : ℕ) (I B a : ℝ) :=
  max (improved N o j I B a) (I + B + j*(a/√(N:ℝ)))

def rowLimit (N o j : ℕ) (I B : ℝ) :=
  (I+2*B)*exp (∑ l ∈ range j, amplification N (o+l))

def extend (N o j : ℕ) (I B : ℝ) :=
  max (rowLimit N o j I B) (I + B + j*(rowLimit N o j I B/√(N:ℝ)))

theorem limit_mono (N o : ℕ) {l j : ℕ} (hl : l ≤ j) {I B : ℝ} (hi : 0 ≤ I) (hb : 0 ≤ B) :
    rowLimit N o l I B ≤ rowLimit N o j I B := by
  unfold rowLimit
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg (range_mono hl)
    (fun _ _ _ => amplification_nonneg _ _))

theorem extend_mono (N o : ℕ) {l j : ℕ} (hl : l ≤ j) {I B : ℝ} (hi : 0 ≤ I) (hb : 0 ≤ B) :
    extend N o l I B ≤ extend N o j I B := by
  have he := limit_mono N o hl hi hb
  have hp : 0 ≤ rowLimit N o j I B := by unfold rowLimit;positivity
  unfold extend
  apply max_le_max he
  apply add_le_add le_rfl
  exact mul_le_mul (Nat.cast_le.mpr hl) (div_le_div_of_nonneg_right he (sqrt_nonneg _))
    (by unfold rowLimit;positivity) (by positivity)

theorem tight.le (h : tight j (w j) a) (ha : a ≤ I) : tight j (w j) I :=
  ⟨h.1.trans ha,h.2.trans ha⟩

namespace LogControl
variable {T : Control G n V J} (L : LogControl T)

include L in
theorem old (hw : Monotone w) (hg : activeUntil G 0 (o+j) w)
    (hj : o+j ≤ n) (hb : 0 ≤ b) (hq : rowQuiet G n b w) (hlog : logQuiet G n b w)
    (hn : 0 ≤ a) (ha : ∀ l < j, ordinaryTight (o+l) (w (o+l)) a)
    (hi : tight o (w o) I) :
    tight (o+j) (w (o+j)) (update N o j I (T.allowance b) a) := by
  have hs : ∀ l < j, ∀ x ∈ ordinarySet (w (o+l)), |uRow (o+l) (w (o+l)) x| ≤ a :=
    fun l hl x hx => (le_add_of_nonneg_right (abs_nonneg _)).trans (ha l hl x hx)
  refine ⟨le_trans (T.improve hw hg hj hb hq hn hs) (le_trans ?_ (le_max_left _ _)),
    le_trans (L.growth hg hj hlog hn hs) (le_trans ?_ (le_max_right _ _))⟩
  · unfold improved improvedZ
    have h := hi.1
    gcongr
  have h := hi.2
  gcongr

include L in
theorem grow (hw : Monotone w) (hg : activeUntil G 0 (o+j) w)
    (hj : o+j ≤ n) (hb : 0 ≤ b) (hq : rowQuiet G n b w) (hlog : logQuiet G n b w)
    (hi : tight o (w o) I) :
    tight (o+j) (w (o+j)) (extend N o j I (T.allowance b)) := by
  have hi' := (error_nonneg _ _).trans hi.1
  have ha := T.allow_pos hb
  have hp : 0 ≤ rowLimit N o j I (T.allowance b) := by unfold rowLimit;positivity
  have hs : ∀ l ≤ j, error (o+l) (w (o+l)) ≤ rowLimit N o j I (T.allowance b) := by
    intro l hl
    apply (T.grow hw (prefix_active hg hl) (by omega) hb hq).trans
    apply le_trans _ (limit_mono N o hl hi' ha)
    exact mul_le_mul_of_nonneg_right (add_le_add hi.1 le_rfl) (exp_pos _).le
  have ho := L.growth hg hj hlog hp (fun l hl x hx =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans ((ordinary_below hx _).trans (hs l hl.le)))
  exact ⟨(hs j le_rfl).trans (le_max_left _ _),
    ho.trans ((add_le_add (add_le_add hi.2 le_rfl) le_rfl).trans (le_max_right _ _))⟩

end LogControl
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G : ℕ → Finset (ZMod N) → Prop}
  {w : Stream (ZMod N)} {n j o : ℕ} {V J b a I : ℝ}

def failedAt (G A : ℕ → Finset (ZMod N) → Prop) (n : ℕ) (w : Stream (ZMod N)) : Prop :=
  ∃ i ≤ n, activeUntil G 0 i w ∧ ¬ A i (w i)

omit [NeZero N] in
theorem safe_below (hg : safe G 0 n w) (hj : j ≤ n) : G j (w j) := by
  simpa using hg j hj

omit [NeZero N] in
theorem certify (A : ℕ → Finset (ZMod N) → Prop) (hA : ¬failedAt G A n w)
    (h : ∀ i ≤ n, activeUntil G 0 i w → A i (w i) → G i (w i)) : safe G 0 n w := by
  have he : ∀ i ≤ n, G i (w i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have ht : activeUntil G 0 i w := fun j hj => by simpa using ih j hj (hj.le.trans hi)
      exact h i hi ht (by by_contra hn;exact hA ⟨i,hi,ht,hn⟩)
  exact fun i hi => by simpa using he i hi

namespace LogControl
variable {T : Control G n V J} (L : LogControl T)

include L in
theorem continue_from (A : ℕ → Finset (ZMod N) → Prop)
    (hw : Monotone w) (hb : 0 ≤ b) (hq : rowQuiet G n b w) (hlog : logQuiet G n b w)
    (hA : ¬failedAt G A n w) (hi : tight o (w o) I)
    (hold : ∀ i < o, G i (w i))
    (close : ∀ i, o ≤ i → i ≤ n → ∀ s, A i s →
      tight i s (extend N o (n-o) I (T.allowance b)) → G i s) :
    safe G 0 n w := by
  apply certify A hA
  intro i hi' hg ha
  by_cases h : i < o
  · exact hold i h
  have ho : o ≤ i := le_of_not_gt h
  apply close i ho hi' _ ha
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ho
  exact (L.grow hw hg hi' hb hq hlog hi).le
    (extend_mono N o (by omega) ((error_nonneg _ _).trans hi.1) (T.allow_pos hb))

include L in
theorem restart (A : ℕ → Finset (ZMod N) → Prop)
    (hw : Monotone w) (hb : 0 ≤ b) (hq : rowQuiet G n b w) (hlog : logQuiet G n b w)
    (hA : ¬failedAt G A n w) (hi : tight o (w o) I)
    (hj : o+j ≤ n) (hold : ∀ i < o+j, G i (w i))
    (hn : 0 ≤ a) (ha : ∀ l < j, ordinaryTight (o+l) (w (o+l)) a)
    (close : ∀ i, o+j ≤ i → i ≤ n → ∀ s, A i s →
      tight i s (extend N (o+j) (n-(o+j)) (update N o j I (T.allowance b) a) (T.allowance b)) →
        G i s) :
    safe G 0 n w := by
  have hg : activeUntil G 0 (o+j) w := fun i h => by simpa using hold i h
  exact L.continue_from A hw hb hq hlog hA (L.old hw hg hj hb hq hlog hn ha hi) hold close

end LogControl
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

def loss (G : ℕ → Finset (ZMod N) → Prop) (n : ℕ) :=
  1 - restricted G (fun _ => 1) n 0 ∅

def prob (n : ℕ) (F : Stream (ZMod N) → Prop) :=
  expect n ∅ (fun w => mark (F w))

theorem prob_union {F A B : Stream (ZMod N) → Prop}
    (h : ∀ w, w 0 = ∅ → Monotone w → F w → A w ∨ B w) :
    prob n F ≤ prob n A + prob n B := by
  have he := expect_linear n (∅ : Finset (ZMod N)) (fun w => mark (A w)) (fun w => mark (B w)) 1
  simp only [one_mul] at he
  unfold prob
  rw [← he]
  apply expect_supported
  intro w hw hm
  have ht := h w hw (monotone_nat_of_le_succ hm)
  unfold mark
  split_ifs <;> norm_num
  tauto

theorem prob_loss (G : ℕ → Finset (ZMod N) → Prop) (hj : j ≤ n) :
    prob n (fun w => ¬safe G 0 j w) = loss G j := by
  have he : (fun w => mark (¬safe G 0 j w)) =
      (fun w => 1 + (-1:ℝ)*(if safe G 0 j w then 1 else 0)) := by
    funext w
    by_cases hp : safe G 0 j w <;> norm_num [mark,hp]
  unfold prob loss
  rw [he,expect_linear,Paths.expect_const,expect_restricted G 0 j n hj ∅ (fun _ => 1)]
  ring

def penalty (N : ℕ) (V J b : ℝ) :=
  (16*N+2)*exp (-(b^2)/(4*V+2*b*(2*J)))

namespace LogControl
variable {T : Control G n V J} (L : LogControl T)

include L in
theorem union (A : ℕ → Finset (ZMod N) → Prop) (hb : 0 < b) (F : Stream (ZMod N) → Prop)
    (h : ∀ w, w 0 = ∅ → Monotone w → rowQuiet G n b w → logQuiet G n b w →
      ¬failedAt G A n w → ¬F w → safe G 0 n w) :
    loss G n ≤ prob n F + (prob n (failedAt G A n) + penalty N V J b) := by
  let quietFail := fun w => ¬rowQuiet G n b w ∨ ¬logQuiet G n b w
  have hq : prob n quietFail ≤ penalty N V J b := by
    apply (prob_union (A := fun w => ¬rowQuiet G n b w)
      (B := fun w => ¬logQuiet G n b w) (fun _ _ _ h => h)).trans
    apply (add_le_add (T.simultaneous hb) (L.probability hb)).trans
    unfold penalty
    exact le_of_eq (by ring)
  let U := fun w => failedAt G A n w ∨ quietFail w
  have hu : prob n U ≤ prob n (failedAt G A n) + penalty N V J b :=
    (prob_union (A := failedAt G A n) (B := quietFail) (fun _ _ _ h => h)).trans
      (add_le_add le_rfl hq)
  rw [← prob_loss G (le_refl n)]
  apply le_trans _ (add_le_add le_rfl hu)
  apply prob_union
  intro w hw hm he
  by_contra! hn
  apply he
  unfold U quietFail at hn
  exact h w hw hm (by tauto) (by tauto) (by tauto) hn.1

end LogControl
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace LogControl
variable {T : Control G n V J} (L : LogControl T)

include L in
theorem initial_loss (A : ℕ → Finset (ZMod N) → Prop) (hb : 0 < b)
    (hi : tight 0 (∅ : Finset (ZMod N)) I)
    (close : ∀ i ≤ n, ∀ s, A i s → tight i s (extend N 0 n I (T.allowance b)) → G i s) :
    loss G n ≤ prob n (failedAt G A n) + penalty N V J b := by
  have he : prob n (fun _ : Stream (ZMod N) => False) = 0 := by simp [prob,mark,Paths.expect_const]
  rw [← zero_add (prob n _ + _),← he]
  apply L.union A hb
  intro w hw hm hq hlog ha _
  apply L.continue_from (o := 0) A hm hb.le hq hlog ha (by rw [hw];exact hi) (by omega)
  exact fun i _ h => close i h

include L in
theorem restart_loss (A : ℕ → Finset (ZMod N) → Prop) (hb : 0 < b)
    (hi : ∀ s, P o s → tight o s I)
    (hj : o+j ≤ n) (hold : ∀ i < o+j, ∀ s, P i s → G i s)
    (hn : 0 ≤ a) (ha : ∀ l < j, ∀ s, P (o+l) s → ordinaryTight (o+l) s a)
    (close : ∀ i, o+j ≤ i → i ≤ n → ∀ s, A i s →
      tight i s (extend N (o+j) (n-(o+j)) (update N o j I (T.allowance b) a) (T.allowance b)) →
        G i s) :
    loss G n ≤ loss P (o+j) + (prob n (failedAt G A n) + penalty N V J b) := by
  rw [← prob_loss P hj]
  apply L.union A hb
  intro w _ hm hq hlog hA hf
  have hp := not_not.mp hf
  exact L.restart A hm hb.le hq hlog hA (hi _ (safe_below hp (by omega))) hj
    (fun i hil => hold i hil _ (safe_below hp hil.le)) hn
    (fun l hl => ha l hl _ (safe_below hp (by omega))) close

end LogControl

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

def refineRows (G : ℕ → Finset (ZMod N) → Prop) (o : ℕ) (a : ℝ) :=
  fun i s => G i s ∧ (o ≤ i → ordinaryTight i s a)

theorem refined_loss (q : ℕ) (r err : ℕ → ℝ) {K : ℝ}
    (hi : ∀ s, G o s → tight o s I)
    (he : ∀ l ≤ j, limitError N q l I b K r err ≤ a) :
    loss (refineRows G o a) (o+j) ≤ loss G (o+j) +
      prob (o+j) (escapes G o j q I b K r err) := by
  rw [← prob_loss G (le_refl (o+j)),← prob_loss (refineRows G o a) (le_refl (o+j))]
  apply prob_union
  intro w _ _ hn
  by_cases hg : safe G 0 (o+j) w
  · right
    refine ⟨fun x hx => (ordinary_below hx o).trans (hi _ (safe_below hg (by omega))).1,?_⟩
    by_contra h
    apply hn
    intro l hl
    rw [zero_add]
    refine ⟨safe_below hg hl,?_⟩
    intro ho
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ho
    have ht : t ≤ j := by omega
    have ha : activeUntil G 0 (o+t) w :=
      fun i hi' => by simpa using safe_below hg (hi'.le.trans hl)
    have hgood : ordinaryTight (o+t) (w (o+t)) (limitError N q t I b K r err) := by
      by_contra hbad
      exact h ⟨t,ht,ha,hbad⟩
    exact fun x hx => (hgood x hx).trans (he t ht)
  exact Or.inl hg

theorem loss_mono (h : j ≤ n) : loss G j ≤ loss G n := by
  rw [← prob_loss G h,← prob_loss G (le_refl n)]
  apply expect_supported
  intro w _ _
  have hs : safe G 0 n w → safe G 0 j w := fun hg i hi => hg i (hi.trans h)
  unfold mark
  split_ifs <;> norm_num
  tauto

theorem loss_nonneg (G : ℕ → Finset (ZMod N) → Prop) (n : ℕ) : 0 ≤ loss G n := by
  rw [← prob_loss G (le_refl n),← Paths.expect_const n (∅ : Finset (ZMod N)) 0]
  apply expect_supported
  intro w _ _
  unfold mark
  split <;> norm_num

structure Refinement (G : ℕ → Finset (ZMod N) → Prop) (o j : ℕ) (I a p : ℝ) where
  q : ℕ
  d : ℕ → ℝ
  c : ℕ → ℝ
  δ : ℕ → ℝ
  h : ℕ → ℕ
  r : ℕ → ℝ
  ω : ℕ → ℝ
  e : ℕ → ℝ
  K : ℝ
  b : ℝ
  V : ℝ
  J : ℝ
  hb : 0 < b
  hi : 0 ≤ I
  hc : 0 ≤ K
  T : TimeBudget G (o+j) V J
  hw : ∀ l < j, 0 ≤ ω (o+l)
  hrows : ∀ i < j, ∀ s, G (o+i) s →
    ∃ R : DriftRows s (h (o+i)) q (d (o+i)) (c (o+i)) (δ (o+i)),
      0 ≤ r i ∧ 0 ≤ ω (o+i) ∧
      growth s R.corrected R.E ≤ r i ∧ growth s R.D R.E ≤ r i + K*ω (o+i)
  B : ∀ l ∈ interval o j, Moment G l (h l) (d l) (c l) (δ l)
  ht : ∀ l, ∀ hl : l ∈ interval o j, p + (B l hl).excess ≤ e l
  bound : ∀ l ≤ j, limitError N q l I b K r (fun i => T.bias (o+i)) ≤ a

namespace Refinement
variable {p : ℝ} (R : Refinement G o j I a p)

def price := 4*N*exp (-(R.b^2)/(4*R.V+2*R.b*(2*R.J))) + ∑ i ∈ interval o j, R.ω i * R.e i

theorem estimate (hp : loss G (o+j) ≤ p) (hi : ∀ s, G o s → tight o s I) :
    loss (refineRows G o a) (o+j) ≤ loss G (o+j) + R.price := by
  apply (refined_loss R.q R.r (fun i => R.T.bias (o+i)) hi R.bound).trans
  exact add_le_add le_rfl (ordinary_of_local_counts G o j R.q R.d R.c R.δ R.h R.r R.ω R.e
    R.hb R.hi R.hc R.T R.hw R.hrows R.B (fun l hl => (add_le_add (le_trans (loss_mono (by
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hl
      exact Nat.add_le_add_left (mem_range.mp hi').le o)) hp) le_rfl).trans (R.ht l hl)))

end Refinement

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

inductive Chain (N : ℕ) [NeZero N] : (ℕ → Finset (ZMod N) → Prop) → ℕ → ℝ → Prop
| initial {G : ℕ → Finset (ZMod N) → Prop} {n : ℕ} {V J b I : ℝ}
    (A : ℕ → Finset (ZMod N) → Prop)
    {T : Control G n V J} (L : LogControl T) (hb : 0 < b)
    (hi : tight 0 (∅ : Finset (ZMod N)) I)
    (close : ∀ i ≤ n, ∀ s, A i s → tight i s (extend N 0 n I (T.allowance b)) → G i s) :
    Chain N G n (prob n (failedAt G A n) + penalty N V J b)
| grow {P G : ℕ → Finset (ZMod N) → Prop} {n o j : ℕ} {p V J b I a : ℝ}
    (previous : Chain N P (o+j) p) (R : Refinement P o j I a p)
    (A : ℕ → Finset (ZMod N) → Prop)
    {T : Control G n V J} (L : LogControl T) (hb : 0 < b)
    (hi : ∀ s, P o s → tight o s I)
    (hj : o+j ≤ n) (hold : ∀ i < o+j, ∀ s, P i s → G i s) (hn : 0 ≤ a)
    (close : ∀ i, o+j ≤ i → i ≤ n → ∀ s, A i s →
      tight i s (extend N (o+j) (n-(o+j)) (update N o j I (T.allowance b) a) (T.allowance b)) →
        G i s) :
    Chain N G n (p + R.price + (prob n (failedAt G A n) + penalty N V J b))
| loosen {G : ℕ → Finset (ZMod N) → Prop} {n : ℕ} {p p' : ℝ}
    (h : Chain N G n p) (hle : p ≤ p') : Chain N G n p'

theorem Chain.bound {p : ℝ} (h : Chain N G n p) : loss G n ≤ p := by
  induction h with
  | initial A L hb hi close => exact L.initial_loss A hb hi close
  | grow previous R A L hb hi hj hold hn close ih =>
    have h := R.estimate ih hi
    apply le_trans _ (add_le_add (h.trans (add_le_add ih le_rfl)) le_rfl)
    exact L.restart_loss A hb (fun s hs => hi s hs.1) hj (fun i hl s hs => hold i hl s hs.1)
      hn (fun _ _ _ hs => hs.2 (by omega)) close
  | loosen _ hle ih => exact ih.trans hle

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter Paths
noncomputable section

theorem bennett_of_restarts
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ) (C : ∀ k, Finset (Residues k) → ℝ)
    (b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (hpar : ∀ᶠ k in Filter.atTop, 0 ≤ b k ∧ 0 < δ k)
    (z : ℕ → ℝ) (hz : Filter.Tendsto z Filter.atTop (nhds 0))
    (hmoment : ∀ᶠ k in Filter.atTop,
      ∃ B : Moment (trackingGuard r g k) (cutoff r k) (w k) (d k) (b k) (δ k),
        B.excess ≤ z k)
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in Filter.atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (price : ℕ → ℝ) (hprice : Filter.Tendsto price Filter.atTop (nhds 0))
    (hchain : ∀ᶠ k in Filter.atTop, Auxiliary.Chain (2*(k+1))
      (trackingGuard r g k) (cutoff r k) (price k))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      4 ≤ Real.log (1+d k) ∧
      ∃ (ρ Z : ℝ) (B : TraceHost t (d k) ρ Z (b k) (δ k) (w k)),
        d k / M k * Real.exp 2 * 2 ≤ 1 ∧ scalarGrid ρ (d k / M k) (M k) ≤ Z ∧
        (((ordinarySet t).card : ℝ)^B.p⁻¹+1) *
          (B.ε * Real.exp ((3*Real.exp (2+B.radius)*B.κ)*Z)) ≤ 1 ∧
        C k t = 2*Real.exp (2+B.radius) ∧
        ∃ a : ℕ, 8*(2*Real.exp (2+B.radius))^2*(B.E+B.D*beta (d k) (M k)) ≤ ((a:ℝ)+1)*d k ∧
          (1/2:ℝ)^(depth k) * (1+d k)^(a+2) ≤ 1/(16*d k))
    (hl : ∀ᶠ k in Filter.atTop, 0 < d k ∧
      restricted (trackingGuard r g k)
        (badRate (fun s => graphCharge (d k) (C k s) (M k) (depth k) s))
        (cutoff r k) 0 ∅ ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_moments r p d g depth M C b δ w hpar z hz hmoment hr hsmall hscale
    hsize ?_ hc hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprice ?_ ?_
  · exact Eventually.of_forall fun k => Auxiliary.loss_nonneg (trackingGuard r g k) (cutoff r k)
  filter_upwards [hchain] with k h
  exact h.bound

end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

theorem prob_sum {ι : Type} (U : Finset ι) (F : ι → Stream (ZMod N) → Prop)
    (E : Stream (ZMod N) → Prop) (h : ∀ w, E w → ∃ i ∈ U, F i w) :
    prob n E ≤ ∑ i ∈ U, prob n (F i) := by
  unfold prob
  rw [← Paths.expect_sum U n ∅ (fun i w => mark (F i w))]
  apply expect_supported
  intro w _ _
  have hp : ∀ i ∈ U, 0 ≤ mark (F i w) := fun i _ => by unfold mark;split <;> norm_num
  by_cases he : E w
  · obtain ⟨i,hi,hf⟩ := h w he
    simpa only [mark,he,hf,ite_true] using single_le_sum hp hi
  simpa only [mark,he,ite_false] using sum_nonneg hp

def before (G : ℕ → Finset (ZMod N) → Prop) (j : ℕ) := fun i s => i < j → G i s

theorem observed (G : ℕ → Finset (ZMod N) → Prop) (F : Finset (ZMod N) → Prop)
    (hj : j ≤ n) :
    prob n (fun w => activeUntil G 0 j w ∧ F (w j)) =
      restricted (before G j) (indicator F) j 0 ∅ := by
  rw [← expect_restricted (before G j) 0 j n hj ∅ (indicator F)]
  unfold prob
  congr 1
  funext w
  have he : safe (before G j) 0 j w ↔ activeUntil G 0 j w :=
    ⟨fun h i hi => h i hi.le (by simpa using hi),fun h i _ hi => h i (by simpa using hi)⟩
  unfold mark indicator
  rw [he]
  split_ifs <;> norm_num <;> tauto

theorem first_failure (G A : ℕ → Finset (ZMod N) → Prop) (n : ℕ) (p : ℕ → ℝ)
    (h : ∀ i ≤ n, restricted (before G i) (indicator fun s => ¬ A i s) i 0 ∅ ≤ p i) :
    prob n (failedAt G A n) ≤ ∑ i ∈ range (n+1), p i := by
  apply le_trans (prob_sum _ (fun i w => activeUntil G 0 i w ∧ ¬ A i (w i)) _ ?_)
  · apply sum_le_sum
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    exact (observed G (fun s => ¬A i s) hi').le.trans (h i hi')
  rintro w ⟨i,hi,hm⟩
  exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),hm⟩

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x : ZMod N}

theorem no_cross_selected (hx : x ∈ s) : crosses (link x) s = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
  obtain ⟨_,_,_,_,_,_,hc⟩ := mem_filter.mp hl
  have h := (mem_available.mp hb).2
  have ha' : p.1 ∈ insert p.2 s := mem_insert_of_mem ha
  have hb' := mem_insert_self p.2 s
  have hx' := mem_insert_of_mem (b := p.2) hx
  rcases hc with hc|hc|hc
  · exact h _ ha' _ hb' (hc.symm ▸ hx')
  · exact h _ ha' _ hx' (hc.symm ▸ hb')
  exact h _ hb' _ hx' (hc.symm ▸ ha')

theorem minus_selected (hx : -x ∈ s) :
    crosses (link x) s ⊆ crosses (reflection x) s := by
  intro p hp
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
  obtain ⟨_,_,_,_,_,_,hc⟩ := mem_filter.mp hl
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hl,?_⟩,ha,hb⟩
  have h := (mem_available.mp hb).2
  have ha' : p.1 ∈ insert p.2 s := mem_insert_of_mem ha
  have hb' := mem_insert_self p.2 s
  have hx' := mem_insert_of_mem (b := p.2) hx
  rcases hc with hc|hc|hc
  · exact hc
  · exact False.elim (h _ hb' _ hx' (by rw [← hc,add_neg_cancel_right]; exact mem_insert_of_mem ha))
  exact False.elim (h _ ha' _ hx' (by rw [← hc,add_neg_cancel_right]; exact hb'))

theorem full_link_bound (hx : x ≠ 0) (hs : tight j s 1) :
    d2 (link x) s / (available s).card ≤ Row.r N j := by
  by_cases h : x ∈ s
  · rw [d2_count,no_cross_selected h,card_empty,Nat.cast_zero,zero_div]
    unfold Row.r
    positivity
  have ht : ∀ R : Row N, R.active s → crosses (link x) s ⊆ crosses R.edges s →
      d2 (link x) s / (available s).card ≤ Row.r N j := by
    intro R hr he
    have h1 : 1 ≤ R.weight := by unfold Row.weight;cases R.kind <;> norm_num
    have hu := (le_add_of_nonneg_right (abs_nonneg _)).trans ((row_below R hr j).trans hs.1)
    apply le_trans _ (R.first_scale hu)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_trans _ (le_mul_of_one_le_left (R.D_pos s) h1)
    rw [R.D_count,d2_count]
    exact_mod_cast card_le_card he
  by_cases he : x = -x
  · exact ht ⟨.involution,x,hx,by simp [he.symm]⟩ ⟨h,Or.inr (by simpa [← he] using h)⟩ Subset.rfl
  by_cases hn : -x ∈ s
  · exact ht ⟨.reflection,x,hx,by simp [he]⟩ ⟨h,Or.inl rfl⟩ (minus_selected hn)
  exact ht ⟨.ordinary,x,hx,by simp [he]⟩ ⟨h,Or.inr hn⟩ Subset.rfl

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

def repPrice (N n B : ℕ) := 2*N*exp (-(B:ℝ)+exp 2*(n*Row.r N n))

theorem rep_at (B : ℕ) (hj : j ≤ n)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s 1) :
    restricted (before G j) (indicator fun s => ¬RepCap s B) j 0 ∅ ≤ repPrice N n B := by
  let E := fun (x : ZMod N) (w : Stream (ZMod N)) => activeUntil G 0 j w ∧
    (B ≤ (representations (fun y => x-y) (w j) : ℝ) ∨
      B ≤ (representations (fun y => y+x) (w j) : ℝ))
  let U := (univ : Finset (ZMod N)).erase 0
  let W := exp (-(B:ℝ)+exp 2*(n*Row.r N n))
  rw [← observed G _ hj]
  apply le_trans (prob_sum U E _ ?_)
  · apply le_trans (b := ∑ _ ∈ U, 2*W)
    · apply sum_le_sum
      intro x hx
      have hn := (mem_erase.mp hx).1
      have hh : ∀ i < j, ∀ s, before G j i s → available s ≠ ∅ ∧
          d2 (link x) s / (available s).card ≤ Row.r N n := by
        intro i hi s hs
        obtain ⟨he,ht⟩ := hg i (by omega) s (hs hi)
        refine ⟨he,(full_link_bound hn ht).trans ?_⟩
        unfold Row.r
        gcongr
        omega
      have ht : ∀ φ : ZMod N → ZMod N, φ = (fun y => x-y) ∨ φ = (fun y => y+x) →
          prob n (fun w => activeUntil G 0 j w ∧ B ≤ (representations φ (w j):ℝ)) ≤ W := by
        intro φ hφ
        rw [observed G (fun s => B ≤ (representations φ s:ℝ)) hj]
        apply (link_representation_tail x (before G j) (Row.r N n) B j hh φ hφ).trans
        unfold W Row.r
        gcongr
      rw [two_mul]
      apply le_trans _ (add_le_add (ht _ (Or.inl rfl)) (ht _ (Or.inr rfl)))
      exact prob_union (fun _ _ _ h => and_or_left.mp h)
    rw [sum_const,nsmul_eq_mul]
    have hU : U.card ≤ N := by simpa [ZMod.card] using card_le_univ U
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hU) (by unfold W;positivity))
    unfold repPrice W
    exact le_of_eq (by ring)
  rintro w ⟨ha,hx⟩
  by_contra hn
  apply hx
  constructor
  · intro x h
    by_contra! hh
    exact hn ⟨x,mem_erase.mpr ⟨h,mem_univ _⟩,ha,Or.inl (Nat.cast_le.mpr hh.le)⟩
  intro x h
  by_contra! hh
  exact hn ⟨x,mem_erase.mpr ⟨h,mem_univ _⟩,ha,Or.inr (Nat.cast_le.mpr hh.le)⟩

theorem rep_failure (B : ℕ)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s 1) :
    prob n (failedAt G (fun _ s => RepCap s B) n) ≤ (n+1:ℕ)*repPrice N n B := by
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    first_failure G (fun _ s => RepCap s B) n (fun _ => repPrice N n B) (fun _ h => rep_at B h hg)

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {ι : Type} [DecidableEq ι]
namespace Witness
variable (X Y : ι → Finset (ZMod N)) (U : Finset ι)

def labels (i : ι) := X i ∪ Y i

def hits (s : Finset (ZMod N)) := U.filter fun i => X i ⊆ s ∧ Y i ⊆ available s

def conflict (i : ι) :=
  if i ∈ U then U.filter (fun j => ∃ x ∈ labels X Y i, x ∈ labels X Y j ∨ -x ∈ labels X Y j)
  else {i}

structure Regular (d : ℕ) (c : ℝ) : Prop where
  size : ∀ i ∈ U, (labels X Y i).card ≤ 3
  full : ∀ i ∈ U, (labels X Y i).Nonempty
  chosen : ∀ i ∈ U, (X i).card = d
  weight : ∀ i ∈ U, coeff (labels X Y i) ∅ = c
  fiber : ∀ x, (U.filter (fun i => x ∈ labels X Y i)).card ≤ 9

variable {X Y U} {d : ℕ} {c : ℝ}

omit [NeZero N] in
theorem conflict_symm (i j : ι) (h : j ∈ conflict X Y U i) : i ∈ conflict X Y U j := by
  unfold conflict at *
  split at h
  next hi =>
    obtain ⟨hj,x,hx,h⟩ := mem_filter.mp h
    simp only [hj,ite_true]
    refine mem_filter.mpr ⟨hi,?_⟩
    rcases h with ha|ha
    · exact ⟨x,ha,Or.inl hx⟩
    exact ⟨-x,ha,Or.inr (by simpa using hx)⟩
  have he := mem_singleton.mp h
  subst j
  simp_all

namespace Regular
variable (H : Regular X Y U d c)

include H in
omit [NeZero N] in
theorem refl (i : ι) : i ∈ conflict X Y U i := by
  unfold conflict
  split
  next hi =>
    obtain ⟨x,hx⟩ := H.full i hi
    exact mem_filter.mpr ⟨hi,x,hx,Or.inl hx⟩
  exact mem_singleton_self _

include H in
omit [NeZero N] in
theorem degree (i : ι) : (conflict X Y U i).card ≤ 54 := by
  unfold conflict
  split
  next hi =>
    let W := fun x => U.filter (fun j => x ∈ labels X Y j)
    let S := labels X Y i
    have hs : U.filter (fun j => ∃ x ∈ S, x ∈ labels X Y j ∨ -x ∈ labels X Y j) ⊆
        S.biUnion (fun x => W x ∪ W (-x)) := by
      intro j hj
      obtain ⟨h,x,hx,he⟩ := mem_filter.mp hj
      exact mem_biUnion.mpr ⟨x,hx,mem_union.mpr (he.imp (fun hx => mem_filter.mpr ⟨h,hx⟩)
        (fun hx => mem_filter.mpr ⟨h,hx⟩))⟩
    apply (card_le_card hs).trans
    apply card_biUnion_le.trans
    have he : ∀ x ∈ S, (W x ∪ W (-x)).card ≤ 18 :=
      fun x _ => (card_union_le _ _).trans (Nat.add_le_add (H.fiber x) (H.fiber (-x)))
    apply (sum_le_sum he).trans
    simp only [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right 18 (H.size i hi)
  simp

end Regular
end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {ι : Type} [DecidableEq ι]
namespace Witness
variable (X Y : ι → Finset (ZMod N)) (U : Finset ι)

omit [NeZero N] [DecidableEq ι] in
theorem label_union (b : Finset ι) : b.biUnion (labels X Y) = b.biUnion X ∪ b.biUnion Y := by
  ext x
  simp only [mem_biUnion,mem_union,labels]
  grind

namespace Regular
variable {X Y U} {d : ℕ} {c : ℝ} (H : Regular X Y U d c)
include H in
omit [NeZero N] in
theorem packed {b : Finset ι} (hb : b ⊆ U) (hp : Packed (conflict X Y U) b) :
    (b.biUnion X).card = b.card*d ∧ (b.biUnion (labels X Y)).card ≤ b.card*3 ∧
    coeff (b.biUnion (labels X Y)) ∅ = (b.card:ℝ)*c := by
  induction b using Finset.induction_on with
  | empty => simp [coeff]
  | @insert i b hi ih =>
    have ha := hb (mem_insert_self i b)
    have hs : b ⊆ U := (subset_insert _ _).trans hb
    have ht : Packed (conflict X Y U) b :=
      fun x hx y hy => hp _ (mem_insert_of_mem hx) _ (mem_insert_of_mem hy)
    obtain ⟨h1,h2,h3⟩ := ih hs ht
    have hsep : ∀ x ∈ labels X Y i, ∀ y ∈ b.biUnion (labels X Y), x ≠ y ∧ -x ≠ y := by
      intro x hx y hy
      obtain ⟨k,hk,hyk⟩ := mem_biUnion.mp hy
      have hh : k ∉ conflict X Y U i := by
        intro hn
        have he := hp i (mem_insert_self _ _) k (mem_insert_of_mem hk) hn
        exact hi (he.symm ▸ hk)
      simp only [conflict,ha,ite_true] at hh
      exact ⟨fun he => hh (mem_filter.mpr ⟨hs hk,x,hx,Or.inl (he.symm ▸ hyk)⟩),
        fun he => hh (mem_filter.mpr ⟨hs hk,x,hx,Or.inr (he.symm ▸ hyk)⟩)⟩
    have hd : Disjoint (X i) (b.biUnion X) := by
      apply disjoint_left.mpr
      intro x hx hy
      have hh : x ∈ b.biUnion (labels X Y) := by rw [label_union];exact mem_union_left _ hy
      exact (hsep _ (mem_union_left _ hx) x hh).1 rfl
    rw [biUnion_insert,biUnion_insert,card_insert_of_notMem hi,card_union_of_disjoint hd,
      H.chosen i ha,h1,coeff_union _ _ _ hsep,H.weight i ha,h3]
    refine ⟨by ring,(card_union_le _ _).trans ?_,by push_cast;ring⟩
    have := H.size i ha
    omega

end Regular
end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {ι : Type} [DecidableEq ι]
namespace Witness
variable (X Y : ι → Finset (ZMod N)) (U : Finset ι)

def joint (j h d : ℕ) (c τ ν ε : ℝ) :=
  (j:ℝ)^(h*d) * exp (ε + (h*d:ℕ)*ν + (3*((h*d:ℕ):ℝ)-h*c)*τ) *
    (1+(j:ℝ)*exp (ν+2*τ))^(h*3)

namespace Regular
variable {X Y U} {d h k : ℕ} {c L δ Δ : ℝ} {τ err : ℕ → ℝ}
    (H : Regular X Y U d c) (O : OrbitGuard G τ err L δ Δ k j)

include H O in
theorem joint_bound (hc : 6*h ≤ k) (b : Finset ι) (hb : b ⊆ U)
    (he : b.card = h) (hp : Packed (conflict X Y U) b) :
    restricted G (indicator fun t => b ⊆ hits X Y U t) j 0 ∅ ≤
      joint j h d c (τ j) (-L+δ+3*k*Δ) (∑ i ∈ range j, err i) := by
  obtain ⟨h1,h2,h3⟩ := H.packed hb hp
  rw [label_union,he] at h2 h3
  rw [he] at h1
  have hu : 2*(b.biUnion X ∪ b.biUnion Y).card ≤ k := by omega
  apply le_trans _ ((O.probability _ _ hu).trans ?_)
  · apply restricted_mono
    intro t
    have ht : b ⊆ hits X Y U t → b.biUnion X ⊆ t ∧ b.biUnion Y ⊆ available t := by
      intro hs
      constructor
      · intro x hx
        obtain ⟨i,hi,ha⟩ := mem_biUnion.mp hx
        exact (mem_filter.mp (hs hi)).2.1 ha
      intro x hx
      obtain ⟨i,hi,ha⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp (hs hi)).2.2 ha
    unfold indicator
    split_ifs <;> norm_num
    tauto
  have hw : orbitCoeff (b.biUnion X) (b.biUnion Y) ∅ = h*c := by
    simpa [orbitCoeff,pending,coeff] using h3
  unfold table joint
  rw [h1,hw]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
  exact (card_le_card sdiff_subset).trans (card_image_le.trans h2)

include H O in
theorem tail (hc : 6*h ≤ k) (m : ℕ) :
    ((m+1-h : ℕ) : ℝ)^h *
      restricted G (indicator fun t => 54*m ≤ (hits X Y U t).card) j 0 ∅ ≤
      (U.card:ℝ)^h * joint j h d c (τ j) (-L+δ+3*k*Δ) (∑ i ∈ range j, err i) :=
  matching_power_tail G ∅ j 0 U (hits X Y U) (fun _ => filter_subset _ _)
    (conflict X Y U) 54 H.refl conflict_symm H.degree h m (by decide) _
    (by unfold joint;positivity) (H.joint_bound O hc)

end Regular
end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {x y : ZMod N}

omit [NeZero N] in
theorem antipodal (hx : x ≠ -x) :
    coeff ({-x,x} : Finset (ZMod N)) ∅ = 4 := by
  unfold coeff
  rw [sum_insert (by simpa using Ne.symm hx),sum_singleton]
  norm_num [orbitWeight]

omit [NeZero N] in
theorem single (hx : x ≠ -x) : coeff ({x} : Finset (ZMod N)) ∅ = 3 := by
  simp [coeff,orbitWeight,Ne.symm hx]

omit [NeZero N] in
theorem mixed (hx : x ≠ -x) (hy : y ≠ -y) (h1 : y ≠ x) (h2 : y ≠ -x) :
    coeff ({-x,x} ∪ {y} : Finset (ZMod N)) ∅ = 7 := by
  rw [coeff_union,antipodal hx,single hy]
  · norm_num
  intro z hz w hw
  obtain rfl := mem_singleton.mp hw
  rcases mem_insert.mp hz with rfl|hh
  · rw [neg_neg];exact ⟨Ne.symm h2,Ne.symm h1⟩
  have := mem_singleton.mp hh
  subst z
  exact ⟨Ne.symm h1,Ne.symm h2⟩

def singles (N : ℕ) [NeZero N] := univ.filter (fun x : ZMod N => x ≠ -x)

theorem Y_regular (N : ℕ) [NeZero N] :
    Regular (fun x => {-x}) (fun x => {x}) (singles N) 1 4 := by
  constructor
  · intro i _
    simp only [labels,singleton_union]
    exact (card_insert_le _ _).trans (by simp)
  · intro i _
    exact ⟨i,mem_union_right _ (mem_singleton_self _)⟩
  · intro i _
    simp
  · intro i hi
    simpa [labels] using antipodal (mem_filter.mp hi).2
  intro x
  apply le_trans (b := ({-x,x} : Finset (ZMod N)).card)
  · apply card_le_card
    intro i hi
    have h := (mem_filter.mp hi).2
    simp only [labels,mem_union,mem_singleton] at h
    rcases h with h|h
    · simp [h]
    simp [h]
  exact (card_insert_le _ _).trans (by simp)

theorem Y_count (s : Finset (ZMod N)) :
    (available s \ ordinarySet s).card ≤
      (hits (fun x => {-x}) (fun x => {x}) (singles N) s).card + 2 := by
  apply le_trans _ (Nat.add_le_add_left (fixed_card N) _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
  by_cases he : x = -x
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  have hn : -x ∈ s := by
    by_contra hn
    exact hb (mem_filter.mpr ⟨ha,he,hn⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,
    singleton_subset_iff.mpr hn,singleton_subset_iff.mpr ha⟩)

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
def translates (x : ZMod N) := univ.filter (fun y =>
  (y-x) ≠ -(y-x) ∧ y ≠ -y ∧ y ≠ y-x ∧ y ≠ -(y-x))

theorem V_regular (x : ZMod N) :
    Regular (fun y => {-(y-x),y-x}) (fun y => {y}) (translates x) 2 7 := by
  constructor
  · intro i _
    apply (card_union_le _ _).trans
    exact Nat.add_le_add ((card_insert_le _ _).trans (by simp : ({i-x}:Finset _).card+1 ≤ 2))
      (by simp : ({i}:Finset _).card ≤ 1)
  · intro i _
    exact ⟨i,mem_union_right _ (mem_singleton_self _)⟩
  · intro i hi
    have h := (mem_filter.mp hi).2.1
    rw [card_insert_of_notMem (by simpa using Ne.symm h),card_singleton]
  · intro i hi
    obtain ⟨_,h,h',h1,h2⟩ := mem_filter.mp hi
    exact mixed h h' h1 h2
  intro z
  apply le_trans (b := ({x-z,z+x,z} : Finset (ZMod N)).card)
  · apply card_le_card
    intro i hi
    have h := (mem_filter.mp hi).2
    simp only [labels,mem_union,mem_insert,mem_singleton] at h ⊢
    rcases h with (h|h)|h
    · left;rw [h];abel
    · right;left;rw [h];abel
    exact Or.inr (Or.inr h.symm)
  apply (card_insert_le _ _).trans
  have := card_insert_le (z+x) ({z}:Finset _)
  rw [card_singleton] at this
  omega

theorem V_count (x : ZMod N) (s : Finset (ZMod N)) :
    (plusRow s x ∩ minusRow s x).card ≤
      (hits (fun y => {-(y-x),y-x}) (fun y => {y}) (translates x) s).card + 4 := by
  let W := (fixed N).image (fun z => z+x)
  have hw : W.card ≤ 2 := card_image_le.trans (fixed_card N)
  have he : (fixed N ∪ W).card ≤ 4 := (card_union_le _ _).trans
    (Nat.add_le_add (fixed_card N) hw)
  apply le_trans _ (Nat.add_le_add_left he _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y hy
  obtain ⟨ha,hb⟩ := mem_inter.mp hy
  obtain ⟨hq,hv⟩ := mem_filter.mp ha
  have hn : -(y-x) ∈ s := by rw [neg_sub];exact (mem_filter.mp hb).2
  by_cases h : y-x = -(y-x)
  · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨y-x,
      mem_filter.mpr ⟨mem_univ _,h⟩,sub_add_cancel _ _⟩))
  by_cases h' : y = -y
  · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h'⟩))
  have h1 : y ≠ y-x := by intro he;exact (mem_available.mp hq).1 (he.symm ▸ hv)
  have h2 : y ≠ -(y-x) := by intro he;exact (mem_available.mp hq).1 (he.symm ▸ hn)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h,h',h1,h2⟩,
    insert_subset hn (singleton_subset_iff.mpr hv),singleton_subset_iff.mpr hq⟩)

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
def pairs (x : ZMod N) :=
  (link x).filter (fun p => p.1 ≠ -p.1 ∧ p.2 ≠ -p.2 ∧ p.2 ≠ p.1 ∧ p.2 ≠ -p.1)

theorem K_regular (x : ZMod N) :
    Regular (fun p => {-p.1}) (fun p => {p.1,p.2}) (pairs x) 1 7 := by
  constructor
  · intro i _
    apply (card_union_le _ _).trans
    simp only [card_singleton]
    have h := card_insert_le i.1 ({i.2} : Finset _)
    rw [card_singleton] at h
    omega
  · intro i _
    exact ⟨i.1,mem_union_right _ (mem_insert_self _ _)⟩
  · intro i _
    simp
  · intro i hi
    obtain ⟨_,h,h',h1,h2⟩ := mem_filter.mp hi
    simpa [labels,insert_comm] using mixed h h' h1 h2
  intro z
  let F := fun y => (link x).filter (fun p => p.1=y)
  let S := fun y => (link x).filter (fun p => p.2=y)
  apply le_trans (b := (F (-z) ∪ (F z ∪ S z)).card)
  · apply card_le_card
    intro i hi
    obtain ⟨hp,he⟩ := mem_filter.mp hi
    have hl := (mem_filter.mp hp).1
    simp only [labels,mem_union,mem_singleton,mem_insert] at he
    rcases he with h|h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,by rw [h,neg_neg]⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hl,h.symm⟩))
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hl,h.symm⟩))
  exact (card_union_le _ _).trans (Nat.add_le_add (link_fiber _ _)
    ((card_union_le _ _).trans (Nat.add_le_add (link_fiber _ _) (link_snd _ _))))

theorem K_count (x : ZMod N) (s : Finset (ZMod N)) :
    (oppositePairs x s).card ≤
      (hits (fun p => {-p.1}) (fun p => {p.1,p.2}) (pairs x) s).card + 12 := by
  let F := fun y => (link x).filter (fun p => p.1=y)
  let S := fun y => (link x).filter (fun p => p.2=y)
  have hw : ∀ T : ZMod N → Finset (ZMod N × ZMod N), (∀ y, (T y).card ≤ 3) →
      ((fixed N).biUnion T).card ≤ 6 := by
    intro T ht
    apply card_biUnion_le.trans
    apply (sum_le_sum (s := fixed N) (fun y _ => ht y)).trans
    simp only [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right 3 (fixed_card N)
  have he := (card_union_le _ _).trans
    (Nat.add_le_add (hw F (link_fiber x)) (hw S (link_snd x)))
  apply le_trans _ (Nat.add_le_add_left he _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro p hp
  obtain ⟨hi,hn⟩ := mem_filter.mp hp
  obtain ⟨hl,hy,hz⟩ := mem_filter.mp hi
  by_cases h : p.1 = -p.1
  · exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨p.1,
      mem_filter.mpr ⟨mem_univ _,h⟩,mem_filter.mpr ⟨hl,rfl⟩⟩))
  by_cases h' : p.2 = -p.2
  · exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨p.2,
      mem_filter.mpr ⟨mem_univ _,h'⟩,mem_filter.mpr ⟨hl,rfl⟩⟩))
  have h1 := Ne.symm (mem_filter.mp hl).2.1
  have h2 : p.2 ≠ -p.1 := by intro h2;exact (mem_available.mp hz).1 (by rw [h2];exact hn)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,h,h',h1,h2⟩,
    singleton_subset_iff.mpr hn,insert_subset hy (singleton_subset_iff.mpr hz)⟩)

theorem K_size (x : ZMod N) : (pairs x).card ≤ N*3 := by
  have hs : pairs x ⊆ univ.biUnion (fun y => (link x).filter (fun p => p.1=y)) := by
    intro p hp
    exact mem_biUnion.mpr ⟨p.1,mem_univ _,mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩⟩
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  simpa [ZMod.card] using (sum_le_sum (s := univ) (fun y _ => link_fiber x y))
end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness

def affine (v : ZMod N) (r : Bool) (y : ZMod N) :=
  if r then -(y+y+v) else y+y+v

def good (v : ZMod N) (r : Bool) :=
  univ.filter (fun y => affine v r y ≠ -affine v r y ∧ y ≠ -y ∧
    y ≠ affine v r y ∧ y ≠ -affine v r y)

theorem affine_fiber (v : ZMod N) (r : Bool) (z : ZMod N) :
    (univ.filter (fun y => affine v r y = z)).card ≤ 2 := by
  apply le_trans _ (congruence_count 2 (by decide) ((if r then -z else z)-v))
  apply card_le_card
  intro y hy
  have he := (mem_filter.mp hy).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [← he]
  cases r <;> simp [affine,two_mul]

theorem W_regular (v : ZMod N) (r : Bool) :
    Regular (fun y => {affine v r y}) (fun y => {y}) (good v r) 1 6 := by
  constructor
  · intro i _
    exact (card_union_le _ _).trans (by simp)
  · intro i _
    exact ⟨i,mem_union_right _ (mem_singleton_self _)⟩
  · intro i _
    simp
  · intro i hi
    obtain ⟨_,h,h',h1,h2⟩ := mem_filter.mp hi
    unfold labels
    rw [coeff_union,single h,single h']
    · norm_num
    intro x hx y hy
    rw [mem_singleton.mp hx,mem_singleton.mp hy]
    exact ⟨Ne.symm h1,Ne.symm h2⟩
  intro z
  apply le_trans (b := (insert z (univ.filter fun y => affine v r y = z)).card)
  · apply card_le_card
    intro i hi
    have he := (mem_filter.mp hi).2
    simp only [labels,mem_union,mem_singleton] at he
    rcases he with h|h
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
    exact mem_insert.mpr (Or.inl h.symm)
  exact (card_insert_le _ _).trans ((Nat.add_le_add_right (affine_fiber v r z) 1).trans (by decide))

def found (v : ZMod N) (r : Bool) (s : Finset (ZMod N)) :=
  (available s).filter (fun y => affine v r y ∈ s)

theorem W_count (v : ZMod N) (r : Bool) (s : Finset (ZMod N)) :
    (found v r s).card ≤
      (hits (fun y => {affine v r y}) (fun y => {y}) (good v r) s).card + 10 := by
  let D := (fixed N).biUnion (fun z => univ.filter (fun y => affine v r y = z))
  let C := univ.filter (fun y => (3:ZMod N)*y = -v)
  have hd : D.card ≤ 4 := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (s := fixed N) (fun z _ => affine_fiber v r z)).trans
    simp only [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right 2 (fixed_card N)
  have hc : C.card ≤ 3 := by simpa [C] using congruence_count 3 (by decide) (-v)
  have hu : (D ∪ (fixed N ∪ insert (-v) C)).card ≤ 10 := (card_union_le _ _).trans
    (Nat.add_le_add hd ((card_union_le _ _).trans (Nat.add_le_add (fixed_card N)
      ((card_insert_le _ _).trans (Nat.add_le_add_right hc 1)))))
  apply le_trans _ (Nat.add_le_add_left hu _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y hy
  obtain ⟨ha,hb⟩ := mem_filter.mp hy
  by_cases he : affine v r y = -affine v r y
  · exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨affine v r y,
      mem_filter.mpr ⟨mem_univ _,he⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩))
  by_cases h : y = -y
  · exact mem_union_right _ (mem_union_right _ (mem_union_left _
      (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have hn : y ≠ affine v r y := fun eq => (mem_available.mp ha).1 (by rw [eq];exact hb)
  by_cases hh : y = -affine v r y
  · apply mem_union_right
    apply mem_union_right
    apply mem_union_right
    cases r
    · apply mem_insert_of_mem
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simp only [affine,Bool.false_eq_true,ite_false] at hh
      calc
        (3:ZMod N)*y = (y+y)+y := by ring
        _ = (y+y)+ -(y+y+v) := congrArg (fun z => y+y+z) hh
        _ = -v := by abel
    simp only [affine,ite_true,neg_neg] at hh
    apply mem_insert.mpr
    left
    have : (y+y+v) - y = 0 := sub_eq_zero.mpr hh.symm
    exact sub_eq_zero.mp (by rw [← this];abel)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he,h,hn,hh⟩,
    singleton_subset_iff.mpr hb,singleton_subset_iff.mpr ha⟩)
end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
structure Counts (G : ℕ → Finset (ZMod N) → Prop) (j : ℕ) where
  τ : ℕ → ℝ
  err : ℕ → ℝ
  δ : ℝ
  Δ : ℝ
  k : ℕ
  h : ℕ
  Y : ℕ
  W : ℕ
  V : ℕ
  K : ℕ
  guard : OrbitGuard G τ err (log N) δ Δ k j
  cap : 6*h ≤ k
  orderY : h ≤ Y
  orderW : h ≤ W
  orderV : h ≤ V
  orderK : h ≤ K

namespace Counts
variable (T : Counts G j)

def price (m d : ℕ) (c : ℝ) :=
  ((N*3:ℕ):ℝ)^T.h * joint j T.h d c (T.τ j) (-log N+T.δ+3*T.k*T.Δ)
    (∑ i ∈ range j, T.err i) / ((m+1-T.h : ℕ):ℝ)^T.h

theorem before_guard : OrbitGuard (before G j) T.τ T.err (log N) T.δ T.Δ T.k j :=
  ⟨T.guard.initial,T.guard.mono,fun i hi s hs => T.guard.positive i hi s (hs hi),
    T.guard.increments,T.guard.error,fun i hi s hs => T.guard.size i hi s (hs hi),
    fun i hi s hs => T.guard.danger i hi s (hs hi)⟩

def event (G : ℕ → Finset (ZMod N) → Prop) (j : ℕ) (F : Finset (ZMod N) → Prop) :=
  fun w => activeUntil G 0 j w ∧ F (w j)

theorem tail {ι : Type} [DecidableEq ι] {X Y : ι → Finset (ZMod N)} {U : Finset ι}
    {d m e : ℕ} {c : ℝ} (hj : j ≤ n) (hm : T.h ≤ m)
    (H : Regular X Y U d c) (hu : U.card ≤ N*3) (f : Finset (ZMod N) → ℕ)
    (hf : ∀ s, f s ≤ (hits X Y U s).card + e) :
    prob n (event G j fun s => ¬ f s ≤ 54*m+e) ≤ T.price m d c := by
  unfold event
  rw [observed G (fun s => ¬ f s ≤ 54*m+e) hj]
  have ht := H.tail T.before_guard T.cap m
  have hp : 0 < m+1-T.h := by omega
  unfold price
  rw [le_div_iff₀ (by positivity),mul_comm]
  apply le_trans _ (ht.trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply restricted_mono
    intro s
    have := hf s
    unfold indicator
    split_ifs <;> norm_num
    omega
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr hu) _) (by unfold joint;positivity)

theorem small {S : Finset (ZMod N)} : S.card ≤ N*3 := by
  have h : S.card ≤ N := by simpa [ZMod.card] using card_le_univ S
  omega

theorem exceptional (hj : j ≤ n) :
    prob n (event G j fun s => ¬ (available s \ ordinarySet s).card ≤ 54*T.Y+2) ≤
      T.price T.Y 1 4 :=
  T.tail hj T.orderY (Y_regular N) small _ Y_count

theorem translated (hj : j ≤ n) (x : ZMod N) :
    prob n (event G j fun s => ¬ (plusRow s x ∩ minusRow s x).card ≤ 54*T.V+4) ≤
      T.price T.V 2 7 :=
  T.tail hj T.orderV (V_regular x) small _ (V_count x)

theorem linked (hj : j ≤ n) (x : ZMod N) :
    prob n (event G j fun s => ¬ (oppositePairs x s).card ≤ 54*T.K+12) ≤
      T.price T.K 1 7 :=
  T.tail hj T.orderK (K_regular x) (K_size x) _ (K_count x)

theorem doubled (hj : j ≤ n) (x : ZMod N) (r : Bool) :
    prob n (event G j fun s => ¬ (found x r s).card ≤ 54*T.W+10) ≤
      T.price T.W 1 6 :=
  T.tail hj T.orderW (W_regular x r) small _ (W_count x r)

end Counts
end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
namespace Counts
variable (T : Counts G j)

def roots (x : ZMod N) (s : Finset (ZMod N)) :=
  (plusRow s x ∩ minusRow s x).card ≤ 54*T.V+4 ∧
  (oppositePairs x s).card ≤ 54*T.K+12 ∧
  (found x true s).card ≤ 54*T.W+10 ∧
  (found x false s).card ≤ 54*T.W+10

def bounds (s : Finset (ZMod N)) :=
  (available s \ ordinarySet s).card ≤ 54*T.Y+2 ∧ ∀ x, T.roots x s

def total :=
  T.price T.Y 1 4 + N*(T.price T.V 2 7 + (T.price T.K 1 7 +
    (T.price T.W 1 6 + T.price T.W 1 6)))

theorem combine {F H : Finset (ZMod N) → Prop} {p q : ℝ}
    (hf : prob n (event G j fun s => ¬ F s) ≤ p)
    (hh : prob n (event G j fun s => ¬ H s) ≤ q) :
    prob n (event G j fun s => ¬(F s ∧ H s)) ≤ p+q := by
  apply le_trans _ (add_le_add hf hh)
  apply prob_union
  intro w _ _
  unfold event
  tauto

theorem all_roots (hj : j ≤ n) :
    prob n (event G j fun s => ¬ T.bounds s) ≤ T.total := by
  apply combine (T.exceptional hj)
  apply le_trans (prob_sum univ (fun x => event G j (fun s => ¬ T.roots x s)) _ ?_)
  · have ht := sum_le_sum (s := univ) (fun x _ =>
      combine (T.translated hj x) (combine (T.linked hj x)
        (combine (T.doubled hj x true) (T.doubled hj x false))))
    simpa only [sum_const,nsmul_eq_mul,card_univ,ZMod.card,roots] using ht
  rintro w ⟨ha,hf⟩
  obtain ⟨x,hx⟩ := not_forall.mp hf
  exact ⟨x,mem_univ _,ha,hx⟩

theorem doubled_mask {s : Finset (ZMod N)} (hs : T.bounds s) (x : ZMod N) :
    (witnessMask x s).card ≤ 3*(54*T.W+10) := by
  have ht : witnessMask x s ⊆ found x false s ∪ (found (-x) false s ∪ found (-x) true s) := by
    intro y hy
    obtain ⟨ha,hb⟩ := mem_filter.mp hy
    rcases hb with h|h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ha,by simpa [affine,sub_eq_add_neg] using h⟩))
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ha,by
      simp only [affine,ite_true]
      rw [show -(y+y+ -x) = x-(y+y) by abel]
      exact h⟩))
  apply (card_le_card ht).trans
  have he := (card_union_le _ _).trans (Nat.add_le_add (hs.2 x).2.2.2
    ((card_union_le _ _).trans (Nat.add_le_add (hs.2 (-x)).2.2.2 (hs.2 (-x)).2.2.1)))
  exact he.trans (by omega)

end Counts

def auxiliary (B : ℕ) (T : ∀ i, i ≤ n → Counts G i) (i : ℕ) (s : Finset (ZMod N)) :=
  RepCap s B ∧ ∀ hi : i ≤ n, (T i hi).bounds s

def price (B : ℕ) (T : ∀ i, i ≤ n → Counts G i) :=
  ∑ i ∈ range (n+1), (repPrice N n B + if hi : i ≤ n then (T i hi).total else 0)

theorem auxiliary_failure (B : ℕ) (T : ∀ i, i ≤ n → Counts G i)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s 1) :
    prob n (failedAt G (auxiliary B T) n) ≤ price B T := by
  apply first_failure
  intro i hi
  simp only [hi,dite_true]
  rw [← observed G _ hi]
  have hr := rep_at B hi hg
  rw [← observed G _ hi] at hr
  simpa only [auxiliary,hi,forall_true_left,Counts.event] using!
    (Counts.combine (F := fun s => RepCap s B) hr ((T i hi).all_roots hi))

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness

def reached (i : ℕ) (s : Finset (ZMod N)) := Legal s ∧ s.card = i

theorem supported (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅)
    (hj : j ≤ n) (m i : ℕ) (hm : i+m=j) (s : Finset (ZMod N)) (hs : reached i s) :
    restricted (before G j) (indicator fun t => ¬reached j t) m i s = 0 := by
  induction m generalizing s i with
  | zero =>
    have hi : i = j := by omega
    subst i
    simp [restricted,indicator,hs]
  | succ m ih =>
    rw [restricted]
    split
    next ht =>
      have he := hg i (by omega) s (ht (by omega))
      have hh : ∀ x ∈ available s,
          restricted (before G j) (indicator fun t => ¬reached j t) m (i+1) (insert x s) = 0 := by
        intro x hx
        have h := mem_available.mp hx
        exact ih (i+1) (by omega) _ ⟨h.2,by rw [card_insert_of_notMem h.1,hs.2]⟩
      simp [step,he,sum_eq_zero hh]
    rfl

def conditions (B : ℕ) (T : ∀ i, i ≤ n → Counts G i) (i : ℕ) (s : Finset (ZMod N)) :=
  reached i s ∧ auxiliary B T i s

theorem first (B : ℕ) (T : ∀ i, i ≤ n → Counts G i)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s 1) :
    prob n (failedAt G (conditions B T) n) ≤ price B T := by
  have hz : prob n (failedAt G reached n) ≤ 0 := by
    have h := first_failure G reached n (fun _ => 0) (fun i hi =>
      (supported (fun l hl s hs => (hg l hl s hs).1) hi i 0 (by omega) ∅
        (by simp [reached,Legal])).le)
    simpa using h
  apply le_trans _ ((add_le_add hz (auxiliary_failure B T hg)).trans (by rw [zero_add]))
  apply prob_union
  rintro w _ _ ⟨i,hi,ha,h⟩
  by_cases he : reached i (w i)
  · exact Or.inr ⟨i,hi,ha,fun hx => h ⟨he,hx⟩⟩
  exact Or.inl ⟨i,hi,ha,he⟩

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {T : Control G n V J} (L : LogControl T)
    (B : ℕ) (W : ∀ i, i ≤ n → Counts G i)

include L in
theorem initial (hb : 0 < b)
    (hi : tight 0 (∅ : Finset (ZMod N)) I)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s 1)
    (close : ∀ i ≤ n, ∀ s, conditions B W i s →
      tight i s (extend N 0 n I (T.allowance b)) → G i s) :
    Chain N G n (price B W + penalty N V J b) :=
  (Chain.initial _ L hb hi close).loosen (add_le_add (first B W hg) le_rfl)

include L in
theorem restart {p : ℝ} (previous : Chain N P (o+j) p) (R : Refinement P o j I a p)
    (hb : 0 < b) (hi : ∀ s, P o s → tight o s I)
    (hj : o+j ≤ n) (hold : ∀ i < o+j, ∀ s, P i s → G i s) (hn : 0 ≤ a)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s 1)
    (close : ∀ i, o+j ≤ i → i ≤ n → ∀ s, conditions B W i s →
      tight i s (extend N (o+j) (n-(o+j)) (update N o j I (T.allowance b) a) (T.allowance b)) →
        G i s) :
    Chain N G n (p + R.price + (price B W + penalty N V J b)) :=
  (Chain.grow previous R _ L hb hi hj hold hn close).loosen
    (add_le_add le_rfl (add_le_add (first B W hg) le_rfl))

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

def time (N i : ℕ) := (i:ℝ)^2/(2*N)
def increment (N i : ℕ) := time N (i+1) - time N i
def lag (N : ℕ) (a : ℝ) := a/√(N:ℝ)+3/(2*N)

theorem time_mono (N : ℕ) : Monotone (time N) := by
  intro i j h
  unfold time
  gcongr

theorem incr_exact (N i : ℕ) :
    increment N i = (i:ℝ)/N+1/(2*N) := by
  unfold increment time
  push_cast
  ring

theorem incr_upper (h : j < n) : increment N j ≤ (n:ℝ)/N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have he : ((j:ℝ)+1) ≤ n := by exact_mod_cast h
  rw [incr_exact]
  apply le_trans _ (div_le_div_of_nonneg_right he (by positivity))
  rw [add_div]
  apply add_le_add le_rfl
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [(Nat.cast_nonneg (α:=ℝ) N)])

variable {s : Finset (ZMod N)}

theorem tight.size (h : tight j s a) : legalSize j s ∨ 1 < a := by
  by_cases he : 1 < a
  · exact Or.inr he
  left
  intro R hr
  have hi := (row_below R hr j).trans (h.1.trans (le_of_not_gt he))
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hi,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hi⟩

theorem tight.log_bound (h : tight j s a) :
    log N - 3*time N j - a ≤ log ((available s).card:ℝ) := by
  have hh := (abs_le.mp h.2).1
  unfold logRow at hh
  unfold time
  rw [mul_div_assoc] at hh
  linarith

theorem tight.lower (h : tight j s a) (hq : available s ≠ ∅)
    (R : Row N) (hr : R.active s) :
    3*((available s).card*increment N j) - (available s).card*lag N a ≤ R.weight*R.D s := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hq' : 0 < ((available s).card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hq)
  have hu := (abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans
    ((row_below R hr j).trans h.1))).1
  unfold Row.u ratio at hu
  rw [pow_one] at hu
  have ht := mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ ((available s).card:ℝ)/√(N:ℝ))
  rw [incr_exact]
  unfold lag
  field_simp at ht ⊢
  rw [Real.sq_sqrt hn.le] at ht
  have hf := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg N)
  rw [neg_mul,mul_assoc (a*_),(Real.mul_self_sqrt hn.le)] at hf
  linarith

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

def minimum (N n : ℕ) (a : ℝ) := exp (log N - 3*time N n - a)

def overlapCost (k B : ℕ) (V : ℝ) :=
  k*(V+4*((B:ℝ)+2))+(k:ℝ)^2*(16*((B:ℝ)+2)+8)/2

def orbitError (N n k B : ℕ) (a V : ℝ) :=
  2*k*lag N a + overlapCost k B V / minimum N n a

variable {s : Finset (ZMod N)} {B : ℕ}

theorem tight.arithmetic (h : tight j s a) (hq : available s ≠ ∅)
    (hv : 0 ≤ V) (hV : ∀ x ∈ available s, ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) :
    ArithmeticRows s ((available s).card*increment N j) ((available s).card*lag N a) V := by
  have ha := (error_nonneg _ _).trans h.1
  apply arithmetic_of_links _ _ _ _ (by unfold lag;positivity) hv hV
  · intro x hx he
    exact h.lower hq ⟨.involution,x,available_ne_zero hx,by simp [← he]⟩
      ⟨(mem_available.mp hx).1,Or.inr (by rw [← he];exact (mem_available.mp hx).1)⟩
  · intro x hx he
    exact h.lower hq ⟨.reflection,x,available_ne_zero hx,by simp [he]⟩
      ⟨(mem_available.mp hx).1,Or.inl rfl⟩
  intro x hx he hn
  exact h.lower hq ⟨.difference,x,available_ne_zero hx,by simp [he]⟩
    ⟨(mem_available.mp hx).1,Or.inr hn⟩

theorem tight.minimum_le (h : tight j s a) (hq : available s ≠ ∅) (hj : j ≤ n) :
    minimum N n a ≤ (available s).card := by
  have hp : 0 < ((available s).card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hq)
  rw [← exp_log hp]
  apply exp_le_exp.mpr
  exact le_trans (by linarith [time_mono N hj]) h.log_bound

structure Status (G : ℕ → Finset (ZMod N) → Prop) (n B : ℕ) (a V : ℝ) : Prop where
  nonneg : 0 ≤ a
  overlap : 0 ≤ V
  rows : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s a ∧ RepCap s B ∧
    ∀ x ∈ available s, ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V

theorem Status.guard (H : Status G n B a V) (hj : j ≤ n) (k : ℕ) :
    OrbitGuard G (time N) (fun _ => orbitError N n k B a V) (log N) a ((n:ℝ)/N) k j := by
  have hv := H.overlap
  have ha := H.nonneg
  refine orbitGuard_of_rows G _ _ _ _ _ _ _ (by simp [time]) (time_mono N)
    (fun i hi => incr_upper (hi.trans_le hj)) ?_ ?_
  · intro i _
    unfold orbitError overlapCost lag minimum
    positivity
  intro i hi s hs
  obtain ⟨hq,ht,hb,hr⟩ := H.rows i (hi.trans_le hj) s hs
  refine ⟨hq,ht.log_bound,B,_,V,hb,ht.arithmetic hq hv hr,?_⟩
  have hmin := ht.minimum_le hq (hi.le.trans hj)
  have he := mul_le_mul_of_nonneg_right hmin
    (by unfold overlapCost minimum;positivity : 0 ≤ overlapCost k B V/minimum N n a)
  rw [mul_div_cancel₀ _ (by unfold minimum;positivity)] at he
  unfold orbitError
  unfold overlapCost at he ⊢
  linarith only [he]

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness.Counts
variable (T : Counts G j)

def ν := -log N + T.δ + 3*T.k*T.Δ

def ratio (m d : ℕ) (c : ℝ) :=
  ((N*3:ℕ):ℝ) * (j:ℝ)^d * exp (d*T.ν + (3*d-c)*T.τ j) *
    (1+(j:ℝ)*exp (T.ν+2*T.τ j))^3 / (m+1-T.h:ℕ)

theorem price_eq (m d : ℕ) (c : ℝ) :
    T.price m d c = exp (∑ i ∈ range j, T.err i) * T.ratio m d c ^ T.h := by
  unfold price joint ratio ν
  rw [div_pow,← mul_div_assoc]
  simp only [mul_pow,← exp_nat_mul,← pow_mul]
  rw [Nat.mul_comm d T.h,Nat.mul_comm 3 T.h]
  push_cast
  rw [show (∑ i ∈ range j, T.err i) +
      (T.h:ℝ)*d*(-log N+T.δ+3*T.k*T.Δ)+(3*((T.h:ℝ)*d)-T.h*c)*T.τ j =
      (∑ i ∈ range j, T.err i) + (T.h:ℝ)*(d*(-log N+T.δ+3*T.k*T.Δ)+(3*d-c)*T.τ j)
      by ring,exp_add]
  ring

theorem decay {m d : ℕ} {c R : ℝ}
    (he : (∑ i ∈ range j, T.err i) ≤ T.h*R/10000)
    (hr : T.ratio m d c ≤ exp (-R/2000))
    (hh : 100000*log N ≤ T.h*R) :
    T.price m d c ≤ exp (-40*log N) := by
  rw [T.price_eq]
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold ratio;positivity) hr T.h) (exp_pos _).le)
  rw [← exp_nat_mul,← exp_add]
  apply exp_le_exp.mpr
  linarith

structure Decay (R : ℝ) : Prop where
  errors : (∑ i ∈ range j, T.err i) ≤ T.h*R/10000
  order : 100000*log N ≤ T.h*R
  y : T.ratio T.Y 1 4 ≤ exp (-R/2000)
  w : T.ratio T.W 1 6 ≤ exp (-R/2000)
  v : T.ratio T.V 2 7 ≤ exp (-R/2000)
  k : T.ratio T.K 1 7 ≤ exp (-R/2000)

theorem total_bound {R : ℝ} (H : T.Decay R) : T.total ≤ (1+4*N)*exp (-40*log N) := by
  have hy := T.decay H.errors H.y H.order
  have hw := T.decay H.errors H.w H.order
  have hv := T.decay H.errors H.v H.order
  have hk := T.decay H.errors H.k H.order
  apply (add_le_add hy (mul_le_mul_of_nonneg_left
    (add_le_add hv (add_le_add hk (add_le_add hw hw))) (Nat.cast_nonneg N))).trans
  exact le_of_eq (by ring)

end Witness.Counts

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {R : ℝ} {B : ℕ} {T : ∀ i, i ≤ n → Counts G i}

theorem price_bound (hN : 14 ≤ N) (hn : n ≤ N)
    (hb : exp 2*(n*Row.r N n)+40*log N ≤ B) (ht : ∀ i hi, (T i hi).Decay R) :
    price B T ≤ exp (-37*log N) := by
  have hn' : 14 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have hr : repPrice N n B ≤ 2*N*exp (-40*log N) := by
    unfold repPrice
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact exp_le_exp.mpr (by linarith)
  have hm : ∀ i ∈ range (n+1), (repPrice N n B +
      if hi : i ≤ n then (T i hi).total else 0) ≤ (1+6*N)*exp (-40*log N) := by
    intro i hi
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [h,dite_true]
    exact (add_le_add hr ((T i h).total_bound (ht i h))).trans (le_of_eq (by ring))
  apply (sum_le_sum hm).trans
  rw [sum_const,nsmul_eq_mul,card_range,← mul_assoc]
  have hh : ((n+1:ℕ):ℝ)*(1+6*N) ≤ (N:ℝ)^3 := by
    apply le_trans (b := (2*(N:ℝ))*(7*N))
    · apply mul_le_mul _ _ (by positivity) (by positivity)
      · push_cast
        linarith [(Nat.cast_le.mpr hn : (n:ℝ) ≤ N)]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (N:ℝ))]
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ exp (-40*log N))).trans
  rw [show (N:ℝ)^3 = exp (3*log N) by simpa only [exp_log hp,Nat.cast_ofNat] using (exp_nat_mul (log N) 3).symm,← exp_add]
  exact le_of_eq (by ring_nf)

theorem first_bound (hN : 14 ≤ N) (hn : n ≤ N)
    (hb : exp 2*(n*Row.r N n)+40*log N ≤ B) (ht : ∀ i hi, (T i hi).Decay R)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s 1) :
    prob n (failedAt G (conditions B T) n) ≤ exp (-37*log N) :=
  (first _ _ hg).trans (price_bound hN hn hb ht)

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
def scale (N j d : ℕ) (c τ : ℝ) :=
  (N:ℝ) * (j:ℝ)^d * exp (-(d:ℝ)*log N + (3*d-c)*τ)

namespace Counts
variable (T : Counts G j) {R : ℝ}

theorem ratio_le {d m : ℕ} {c : ℝ} (hR : 100000 ≤ R)
    (hd : d ≤ 2) (hm : T.h ≤ m) (hν : T.δ + 3*T.k*T.Δ ≤ 2)
    (hx : (j:ℝ)*exp (T.ν+2*T.τ j) ≤ 1)
    (hs : exp (R/1500)*scale N j d c (T.τ j) ≤ ((m+1-T.h:ℕ):ℝ)) :
    T.ratio m d c ≤ exp (-R/2000) := by
  have hc : 0 < m+1-T.h := by omega
  have hd' : (d:ℝ) ≤ 2 := by exact_mod_cast hd
  have ht : (d:ℝ)*(T.δ+3*T.k*T.Δ) ≤ 4 :=
    (mul_le_mul_of_nonneg_left hν (Nat.cast_nonneg d)).trans (by linarith)
  have hu : exp (d*T.ν+(3*d-c)*T.τ j) ≤
      exp (-(d:ℝ)*log N + (3*d-c)*T.τ j) * exp 4 := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    unfold ν
    linarith
  have hv : (1+(j:ℝ)*exp (T.ν+2*T.τ j))^3 ≤ 8 := by
    apply (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hx) 3).trans
    norm_num
  have ha : 24*exp 4 ≤ exp (-R/2000)*exp (R/1500) := by
    have h : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    have h5 := pow_le_pow_left₀ (by norm_num) h 5
    rw [← exp_nat_mul] at h5
    norm_num at h5
    rw [← exp_add]
    apply le_trans (b := exp 5*exp 4)
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  unfold ratio
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hv (by positivity)
    (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [← mul_assoc (exp (-R/2000))]
  apply le_trans _ (mul_le_mul_of_nonneg_right ha (by unfold scale;positivity :
    0 ≤ scale N j d c (T.τ j)))
  unfold scale
  push_cast
  exact le_of_eq (by ring)

end Counts
end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {h d : ℕ} {c R : ℝ}

def target (N j h d : ℕ) (c R : ℝ) :=
  h + ⌈exp (R/1500)*scale N j d c (time N j)⌉₊

omit [NeZero N] in
theorem target_order : h ≤ target N j h d c R := Nat.le_add_right _ _

omit [NeZero N] in
theorem target_lower :
    exp (R/1500)*scale N j d c (time N j) ≤ ((target N j h d c R + 1 - h:ℕ):ℝ) := by
  apply (Nat.le_ceil _).trans
  apply Nat.cast_le.mpr
  unfold target
  omega

omit [NeZero N] in
theorem target_upper :
    (target N j h d c R:ℝ) ≤ (h:ℝ)+exp (R/1500)*scale N j d c (time N j)+1 := by
  unfold target
  push_cast
  rw [add_assoc]
  exact add_le_add le_rfl (Nat.ceil_lt_add_one (by unfold scale;positivity)).le

theorem scale_one (j : ℕ) (c τ : ℝ) :
    scale N j 1 c τ = (j:ℝ)*exp ((3-c)*τ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  unfold scale
  rw [exp_add,neg_mul,exp_neg]
  norm_num [exp_log hn]
  field_simp

theorem scale_pair (j : ℕ) :
    scale N j 2 7 (time N j) = 2*time N j*exp (-time N j) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  unfold scale
  rw [exp_add,neg_mul,exp_neg,exp_nat_mul,exp_log hn]
  norm_num
  unfold time
  field_simp

theorem scale_pair_le (j : ℕ) : scale N j 2 7 (time N j) ≤ 2 := by
  rw [scale_pair,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp (time N j)]

def overlap (h : ℕ) (R : ℝ) := 54*((h:ℝ)+2*exp (R/1500)+1)+4

theorem overlap_bound (j : ℕ) :
    ((54*target N j h 2 7 R + 4:ℕ):ℝ) ≤ overlap h R := by
  unfold overlap
  push_cast
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply target_upper.trans
  rw [mul_comm 2]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (scale_pair_le j) (exp_pos _).le)) le_rfl

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {h B : ℕ} {R : ℝ}

def caps (B h : ℕ) (R : ℝ) (j : ℕ) (s : Finset (ZMod N)) :=
  reached j s ∧ RepCap s B ∧
    (available s \ ordinarySet s).card ≤ 54*target N j h 1 4 R+2 ∧
    ∀ x, (plusRow s x ∩ minusRow s x).card ≤ 54*target N j h 2 7 R+4 ∧
      (oppositePairs x s).card ≤ 54*target N j h 1 7 R+12 ∧
      (found x true s).card ≤ 54*target N j h 1 6 R+10 ∧
      (found x false s).card ≤ 54*target N j h 1 6 R+10

theorem status (ha : 0 ≤ a)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s a ∧ caps B h R i s) :
    Status G n B a (overlap h R) := by
  refine ⟨ha,by unfold overlap;positivity,?_⟩
  intro i hi s hs
  obtain ⟨hq,ht,_,hb,_,hr⟩ := hg i hi s hs
  exact ⟨hq,ht,hb,fun x _ => (Nat.cast_le.mpr (hr x).1).trans (overlap_bound i)⟩

def schedule (H : Status G n B a (overlap h R)) (j : ℕ) (hj : j ≤ n) : Counts G j where
  τ := time N
  err := fun _ => orbitError N n (6*h) B a (overlap h R)
  δ := a
  Δ := (n:ℝ)/N
  k := 6*h
  h := h
  Y := target N j h 1 4 R
  W := target N j h 1 6 R
  V := target N j h 2 7 R
  K := target N j h 1 7 R
  guard := H.guard hj _
  cap := le_rfl
  orderY := target_order
  orderW := target_order
  orderV := target_order
  orderK := target_order

structure Scales (N n B h : ℕ) (a R : ℝ) : Prop where
  large : 14 ≤ N
  horizon : n ≤ N
  loose : 0 ≤ a
  small : a ≤ 1
  growth : 100000 ≤ R
  rep : exp 2*(n*Row.r N n)+40*log N ≤ B
  order : 100000*log N ≤ h*R
  jump : a + 3*((6*h:ℕ):ℝ)*((n:ℝ)/N) ≤ 2
  rare : (n:ℝ)*exp (-log N+2+2*time N n) ≤ 1
  errors : (n:ℝ)*orbitError N n (6*h) B a (overlap h R) ≤ h*R/10000

theorem Scales.decay (S : Scales N n B h a R)
    (H : Status G n B a (overlap h R)) (j : ℕ) (hj : j ≤ n) :
    (schedule H j hj).Decay R := by
  let T := schedule H j hj
  have hν : T.δ+3*T.k*T.Δ ≤ 2 := S.jump
  have hr : (j:ℝ)*exp (T.ν+2*T.τ j) ≤ 1 := by
    apply le_trans _ S.rare
    apply mul_le_mul (Nat.cast_le.mpr hj) _ (by positivity) (by positivity)
    apply exp_le_exp.mpr
    have hm : T.τ j ≤ time N n := time_mono N hj
    unfold Counts.ν
    linarith
  refine ⟨?_,S.order,T.ratio_le S.growth (by decide) T.orderY hν hr target_lower,
    T.ratio_le S.growth (by decide) T.orderW hν hr target_lower,
    T.ratio_le S.growth (by decide) T.orderV hν hr target_lower,
    T.ratio_le S.growth (by decide) T.orderK hν hr target_lower⟩
  simp only [schedule,sum_const,card_range,nsmul_eq_mul]
  have ha := S.loose
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj)
    (by unfold orbitError lag minimum overlapCost overlap;positivity)).trans S.errors

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {h B : ℕ} {R : ℝ}

theorem Scales.failure (S : Scales N n B h a R)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s a ∧ caps B h R i s) :
    prob n (failedAt G (caps B h R) n) ≤ exp (-37*log N) := by
  let H := status S.loose hg
  have ht := first_bound S.large S.horizon S.rep (S.decay H) (fun i hi s hs => by
    obtain ⟨hq,he,_⟩ := hg i hi s hs
    exact ⟨hq,he.1.trans S.small,he.2.trans S.small⟩)
  apply le_trans _ ht
  apply expect_supported
  intro w _ _
  have hh : failedAt G (caps B h R) n w → failedAt G (conditions B (schedule H)) n w := by
    rintro ⟨i,hi,ha,hf⟩
    refine ⟨i,hi,ha,?_⟩
    rintro ⟨he,hb,hh⟩
    exact hf ⟨he,hb,hh hi⟩
  unfold mark
  split_ifs <;> norm_num
  tauto

def guard (B h o : ℕ) (R I a : ℝ) (i : ℕ) (s : Finset (ZMod N)) :=
  caps B h R i s ∧ tight i s a ∧ (i ≤ o → tight i s I)

theorem open_set {i : ℕ} {s : Finset (ZMod N)} (hi : i ≤ n)
    (hq : a < log N-3*time N n) (ht : tight i s a) : available s ≠ ∅ := by
  intro he
  have hl := ht.log_bound
  rw [he,card_empty,Nat.cast_zero,log_zero] at hl
  linarith [time_mono N hi]

theorem Scales.guarded (S : Scales N n B h a R)
    (hq : a < log N-3*time N n) (o : ℕ) (I : ℝ) :
    prob n (failedAt (guard (N := N) B h o R I a) (caps B h R) n) ≤ exp (-37*log N) := by
  apply S.failure
  exact fun i hi s hs => ⟨open_set hi.le hq hs.2.1,hs.2.1,hs.1⟩

theorem tight_mono {i : ℕ} {s : Finset (ZMod N)} (ht : tight i s I) (ha : I ≤ a) :
    tight i s a := ⟨ht.1.trans ha,ht.2.trans ha⟩

variable {u z : ℝ}

theorem start (S : Scales N n B h I R) (hq : I < log N-3*time N n)
    {T : Control (guard (N := N) B h o R I I) n V J} (L : LogControl T) (hb : 0 < b)
    (hi : tight 0 (∅ : Finset (ZMod N)) z)
    (he : extend N 0 n z (T.allowance b) ≤ I) :
    Chain N (guard (N := N) B h o R I I) n (exp (-37*log N)+penalty N V J b) := by
  apply Chain.loosen _ (add_le_add (S.guarded hq o I) le_rfl)
  apply Chain.initial _ L hb hi
  exact fun _ _ _ hc ht => ⟨hc,tight_mono ht he,fun _ => tight_mono ht he⟩

theorem advance {p y : ℝ} (S : Scales N n B h a R) (hq : a < log N-3*time N n)
    (previous : Chain N (guard (N := N) B h o R I u) (o+j) p)
    (F : Refinement (guard (N := N) B h o R I u) o j I y p)
    {T : Control (guard (N := N) B h o R I a) n V J} (L : LogControl T) (hb : 0 < b)
    (hj : o+j ≤ n) (hj' : 0 < j) (ha : u ≤ a) (hn : 0 ≤ y)
    (he : extend N (o+j) (n-(o+j)) (update N o j I (T.allowance b) y) (T.allowance b) ≤ a) :
    Chain N (guard (N := N) B h o R I a) n
      (p + F.price + (exp (-37*log N)+penalty N V J b)) := by
  apply Chain.loosen _ (add_le_add le_rfl (add_le_add (S.guarded hq o I) le_rfl))
  apply Chain.grow previous F _ L hb (fun _ hs => hs.2.2 le_rfl) hj _ hn
  · exact fun i hi _ _ hc ht => ⟨hc,tight_mono ht he,by omega⟩
  exact fun _ _ _ hs => ⟨hs.1,tight_mono hs.2.1 ha,hs.2.2⟩

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Initial
variable {x y z v : ZMod N}

theorem available_zero (x : ZMod N) : x ∈ available (∅ : Finset (ZMod N)) ↔ x ≠ 0 := by
  simp [Legal]

theorem open_card (N : ℕ) [NeZero N] : (available (∅ : Finset (ZMod N))).card = N-1 := by
  have h : available (∅ : Finset (ZMod N)) = univ.erase 0 := by
    ext x
    rw [available_zero];simp
  rw [h,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]

def bad (v : ZMod N) :=
  ({0,v,-v,v+v} : Finset (ZMod N)) ∪
    ({0,v,v+v} : Finset (ZMod N)).biUnion (fun z => univ.filter (fun x => x+x=z))

theorem bad_card (v : ZMod N) : (bad v).card ≤ 10 := by
  have h3 : ({0,v,v+v} : Finset (ZMod N)).card ≤ 3 := by
    have h := card_insert_le v ({v+v}:Finset _)
    rw [card_singleton] at h
    exact (card_insert_le _ _).trans (Nat.add_le_add_right h 1)
  have h4 : ({0,v,-v,v+v} : Finset (ZMod N)).card ≤ 4 := by
    rw [insert_comm v,insert_comm]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right h3 1)
  apply (card_union_le _ _).trans
  refine Nat.add_le_add h4 (show _ ≤ 6 from ?_)
  apply card_biUnion_le.trans
  have h : ∀ z ∈ ({0,v,v+v} : Finset (ZMod N)),
      (univ.filter (fun x => x+x=z)).card ≤ 2 :=
    fun z _ => by simpa [two_mul] using congruence_count (N := N) 2 (by decide) z
  apply (sum_le_sum h).trans
  simp only [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right 2 h3

structure Generic (v x : ZMod N) : Prop where
  nx : x ≠ 0
  nv : x ≠ v
  refl : v-x ≠ 0 ∧ v-x ≠ v ∧ x ≠ v-x
  plus : x+v ≠ 0 ∧ x+v ≠ v ∧ x ≠ x+v
  minus : x-v ≠ 0 ∧ x-v ≠ v ∧ x ≠ x-v
  different : v-x ≠ x+v ∧ v-x ≠ x-v

theorem generic (hv : v ≠ 0) (hx : x ∉ bad v) : Generic v x := by
  have he : x ∉ ({0,v,-v,v+v}:Finset _) := fun h => hx (mem_union_left _ h)
  have hh : x+x ∉ ({0,v,v+v}:Finset _) := fun h =>
    hx (mem_union_right _ (mem_biUnion.mpr ⟨x+x,h,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩))
  simp only [mem_insert,mem_singleton,not_or] at he hh
  obtain ⟨h1,h2,h3,h4⟩ := he
  obtain ⟨h5,h6,h7⟩ := hh
  refine ⟨h1,h2,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩
  all_goals intro he
  · exact h2 (by linear_combination -he)
  · exact h1 (by linear_combination -he)
  · exact h6 (by linear_combination he)
  · exact h3 (by linear_combination he)
  · exact h1 (by linear_combination he)
  · exact hv (by linear_combination -he)
  · exact h2 (by linear_combination he)
  · exact h4 (by linear_combination he)
  · exact hv (by linear_combination he)
  · exact h5 (by linear_combination -he)
  · exact h7 (by linear_combination -he)
end Initial

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Initial
variable (R : Row N) (x : ZMod N)

def choices := match R.kind with
  | .ordinary => ({R.root-x,x+R.root,x-R.root} : Finset (ZMod N))
  | .difference => {x+R.root,x-R.root}
  | .reflection => {R.root-x}
  | .involution => {R.root-x,x+R.root}

def fiber := R.edges.filter fun p => p.1=x

theorem fiber_le :
    fiber R x ⊆ (choices R x).image (fun y => (x,y)) := by
  rintro ⟨u,v⟩ hp
  obtain ⟨he,hx⟩ := mem_filter.mp hp
  change u=x at hx
  subst u
  have hh : x+v=R.root ∨ x+R.root=v ∨ v+R.root=x := (mem_filter.mp (R.subset he)).2.2.2.2.2.2
  have hr : x+v=R.root → v=R.root-x := fun h => by rw [← h];abel
  have ht : v+R.root=x → v=x-R.root := fun h => by rw [← h];abel
  refine mem_image.mpr ⟨v,?_,rfl⟩
  unfold choices
  unfold Row.edges at he
  cases hk : R.kind <;> rw [hk] at he <;> simp only [mem_insert,mem_singleton]
  · grind
  · have h : x+R.root=v ∨ v+R.root=x := (mem_filter.mp he).2
    grind
  · exact hr (mem_filter.mp he).2
  have hs : x-R.root=x+R.root := by
    rw [sub_eq_add_neg,← R.typeAt.mp hk]
  grind

theorem fiber_eq (hx : Generic R.root x) :
    fiber R x = (choices R x).image (fun y => (x,y)) := by
  apply Subset.antisymm (fiber_le _ _)
  have hf : (x,R.root-x) ∈ link R.root := mem_filter.mpr
    ⟨mem_univ _,hx.refl.2.2,hx.nx,hx.refl.1,hx.nv,hx.refl.2.1,Or.inl (by simp)⟩
  have hp : (x,x+R.root) ∈ link R.root := mem_filter.mpr
    ⟨mem_univ _,hx.plus.2.2,hx.nx,hx.plus.1,hx.nv,hx.plus.2.1,Or.inr (Or.inl rfl)⟩
  have hm : (x,x-R.root) ∈ link R.root := mem_filter.mpr
    ⟨mem_univ _,hx.minus.2.2,hx.nx,hx.minus.1,hx.nv,hx.minus.2.1,Or.inr (Or.inr (by simp))⟩
  intro p h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  refine mem_filter.mpr ⟨?_,rfl⟩
  unfold choices at hy
  unfold Row.edges
  cases hk : R.kind <;> rw [hk] at hy <;> simp only [mem_insert,mem_singleton] at hy
  · rcases hy with rfl|rfl|rfl <;> assumption
  · rcases hy with rfl|rfl
    · exact mem_filter.mpr ⟨hp,Or.inl rfl⟩
    exact mem_filter.mpr ⟨hm,Or.inr (by simp)⟩
  · subst y
    exact mem_filter.mpr ⟨hf,by simp⟩
  rcases hy with rfl|rfl <;> assumption

end Initial

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Initial
variable (R : Row N) (x : ZMod N)

theorem upper : R.weight * (fiber R x).card ≤ 3 := by
  have hh := (card_le_card (fiber_le R x)).trans card_image_le
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) R.positive.le)
  have hc (u v : ZMod N) : ({u,v} : Finset _).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  unfold Row.weight choices
  cases R.kind
  · have h := (card_insert_le (R.root-x) ({x+R.root,x-R.root}:Finset _)).trans
      (Nat.add_le_add_right (hc _ _) 1)
    simp only [one_mul]
    exact_mod_cast h
  · have h : (({x+R.root,x-R.root}:Finset _).card:ℝ) ≤ 2 := by exact_mod_cast hc _ _
    linarith
  · norm_num
  have h : (({R.root-x,x+R.root}:Finset _).card:ℝ) ≤ 2 := by exact_mod_cast hc _ _
  linarith

theorem exact_weight (hx : Generic R.root x) : R.weight * (fiber R x).card = 3 := by
  have hi : Function.Injective (fun y : ZMod N => (x,y)) := fun _ _ he => (Prod.mk.inj he).2
  rw [fiber_eq R x hx,card_image_of_injective _ hi]
  have ht : R.kind ≠ .involution → x+R.root ≠ x-R.root := by
    intro hn he
    apply hn
    apply R.typeAt.mpr
    rw [sub_eq_add_neg] at he
    exact add_left_cancel he
  have hd : R.root-x ∉ ({x+R.root,x-R.root} : Finset _) := by
    simp [hx.different.1,hx.different.2]
  unfold Row.weight choices
  cases hk : R.kind
  · have he := ht (by rw [hk];decide)
    norm_num [card_insert_of_notMem hd,he]
  · have he := ht (by rw [hk];decide)
    norm_num [he]
  · norm_num
  norm_num [hx.different.1]

theorem inner_zero : R.pairs ∅ = R.edges := by
  apply filter_true_of_mem
  intro p hp
  have h := (mem_filter.mp (R.subset hp)).2
  exact ⟨(available_zero _).mpr h.2.1,(available_zero _).mpr h.2.2.1⟩

theorem row_sum : R.weight * R.H ∅ = ∑ x, R.weight*(fiber R x).card := by
  rw [R.H_count,inner_zero,← mul_sum,← Nat.cast_sum]
  unfold fiber
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem upper_sum : R.weight * R.H ∅ ≤ 3*N := by
  rw [row_sum]
  simpa [ZMod.card,mul_comm] using sum_le_sum (s := univ) (fun x _ => upper R x)

theorem lower_sum : 3*((N:ℝ)-10) ≤ R.weight * R.H ∅ := by
  let A := (univ : Finset (ZMod N)) \ bad R.root
  have he : N ≤ A.card + 10 := by
    have hh := bad_card R.root
    unfold A
    rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
    omega
  have ha : (N:ℝ) ≤ A.card + 10 := by exact_mod_cast he
  rw [row_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun _ _ _ => mul_nonneg R.positive.le (Nat.cast_nonneg _)))
  rw [sum_congr rfl (fun x hx => exact_weight R x (generic R.nonzero (mem_sdiff.mp hx).2)),
    sum_const,nsmul_eq_mul]
  linarith

end Initial

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Initial
variable (R : Row N)

theorem first : R.u 0 ∅ = 0 := by
  unfold Row.u ratio
  rw [R.D_count]
  simp [crosses]

theorem available_real (N : ℕ) [NeZero N] :
    ((available (∅ : Finset (ZMod N))).card:ℝ) = N-1 := by
  rw [open_card,Nat.cast_sub (NeZero.pos N),Nat.cast_one]

theorem deviation {q W : ℝ} (hq : 2 ≤ q)
    (hl : 3*(q-10) ≤ W) (hu : W ≤ 3*q) :
    |(q/2)*W/(q-1)^2 - 3/2| ≤ 60/q := by
  have hp : 0 < q := by linarith
  have ht : 0 < q-1 := by linarith
  rw [abs_le]
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg q),
      mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q-1 by linarith)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg q),
    mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q-1 by linarith)]

theorem last (hn : 2 ≤ N) : |R.z 0 ∅| ≤ 60/(N:ℝ) := by
  unfold Row.z ratio
  rw [available_real]
  convert deviation (by exact_mod_cast hn) (lower_sum R) (upper_sum R) using 2
  ring

theorem logarithm (hn : 2 ≤ N) :
    |logRow 0 (∅ : Finset (ZMod N))| ≤ 60/(N:ℝ) := by
  have h : 2 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  have ht : 0 < (N:ℝ)-1 := by linarith
  simp only [logRow,available_real,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,zero_div,add_zero]
  rw [abs_of_nonpos (sub_nonpos.mpr (log_le_log ht (by linarith))),neg_sub,← log_div hp.ne' ht.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans
  field_simp
  linarith

theorem empty (hn : 2 ≤ N) : tight 0 (∅ : Finset (ZMod N)) (60/(N:ℝ)) := by
  refine ⟨error_le (by positivity) ?_,logarithm hn⟩
  intro R _
  rw [first,abs_zero,zero_add]
  exact last R hn

end Initial

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ : ℝ}

theorem neighbors_bound (hx : x ∈ available s) :
    1 + ((neighbors s x).card : ℝ) ≤ d2 (link x) s + 4 := by
  let D := (available s).filter (fun y => x+x=y ∨ y+y=x)
  have hs : neighbors s x ⊆ (crosses (link x) s).image Prod.snd ∪ D := by
    intro y hy
    obtain ⟨ha,hn,hc⟩ := mem_filter.mp hy
    rcases (link_conflict hx ha (Ne.symm hn)).mp hc with ⟨z,hz,hl⟩|hd
    · exact mem_union_left _ (mem_image.mpr ⟨(z,y),mem_filter.mpr ⟨hl,hz,ha⟩,rfl⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ha,hd⟩)
  have he := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (doubling_degree s x)))
  rw [d2_count]
  exact_mod_cast (show 1+(neighbors s x).card ≤ (crosses (link x) s).card+4 by omega)

theorem degree (ht : tight j s 1) (hq : available s ≠ ∅)
    (hd : Row.r N j + 4/((available s).card:ℝ) ≤ δ) : DegreeCap δ s := by
  refine ⟨hq,?_⟩
  intro y hy
  have hp : 0 < ((available s).card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hq)
  apply (neighbors_bound hy).trans
  rw [← div_le_iff₀ hp,add_div]
  exact (add_le_add (full_link_bound (available_ne_zero hy) ht) le_rfl).trans hd

theorem overlap_at (hs : caps B h R j s) (x : ZMod N) :
    ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ overlap h R :=
  (Nat.cast_le.mpr (hs.2.2.2 x).1).trans (overlap_bound j)

theorem nonempty (hs : caps B h R j s)
    (hq : ((54*target N j h 1 4 R+2:ℕ):ℝ) < (available s).card) :
    (ordinarySet s).Nonempty := by
  by_contra hn
  have he := hs.2.2.1
  rw [not_nonempty_iff_eq_empty.mp hn,sdiff_empty] at he
  exact not_lt.mpr (Nat.cast_le.mpr he) hq

theorem local_bounds (hs : caps B h R j s) (ht : tight j s a) (hj : j ≤ n)
    (ha : a ≤ 1) (hq : a < log N-3*time N n)
    (he : ((54*target N j h 1 4 R+2:ℕ):ℝ) < minimum N n a)
    (hd : Row.r N j + 4/minimum N n a ≤ δ) (hh : δ ≤ 1/2) :
    (ordinarySet s).Nonempty ∧ Paths.LocalRows s B (overlap h R) δ ∧ legalSize j s := by
  have ho := open_set hj hq ht
  have hm := ht.minimum_le ho hj
  refine ⟨nonempty hs (he.trans_le hm),⟨hs.2.1,degree (tight_mono ht ha) ho ?_,hh,
    fun x _ => overlap_at hs x⟩,ht.size.resolve_right (not_lt.mpr ha)⟩
  apply le_trans _ hd
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by unfold minimum;positivity) hm)

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {s : Finset (ZMod N)} {x : ZMod N}

def maximum (N i : ℕ) (a : ℝ) := exp (log N - 3*time N i + a)

theorem available_bounds (ht : tight j s a) (hq : available s ≠ ∅) :
    minimum N j a ≤ (available s).card ∧ ((available s).card:ℝ) ≤ maximum N j a := by
  refine ⟨ht.minimum_le hq le_rfl,?_⟩
  have hp : 0 < ((available s).card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hq)
  rw [← exp_log hp]
  apply exp_le_exp.mpr
  have hl := (abs_le.mp ht.2).2
  unfold logRow at hl
  rw [mul_div_assoc] at hl
  unfold time
  linarith

theorem ordinary_counts (ht : tight j s a) (hx : x ∈ ordinarySet s) :
    let q := ((available s).card:ℝ)
    |d2 (link x) s - 3*(j:ℝ)*q/N| ≤ a*(q/√(N:ℝ)) ∧
    |twiceD3 (link x) s/2 - 3*q^2/(2*N)| ≤ a*(q^2/N) := by
  intro q
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hp : 0 < q := by unfold q;exact_mod_cast card_pos.mpr ⟨x,(mem_filter.mp hx).1⟩
  have hi := (ordinary_below hx j).trans ht.1
  have hu : |uRow j s x| ≤ a := (le_add_of_nonneg_right (abs_nonneg _)).trans hi
  have hz : |zRow j s x| ≤ a := (le_add_of_nonneg_left (abs_nonneg _)).trans hi
  have he : d2 (link x) s - 3*(j:ℝ)*q/N = uRow j s x * (q/√(N:ℝ)) := by
    change _ = (√(N:ℝ)*d2 (link x) s/q - 3*(j:ℝ)/√(N:ℝ)) * _
    field_simp
    rw [Real.sq_sqrt hn.le]
    ring
  have hf : twiceD3 (link x) s/2 - 3*q^2/(2*N) = zRow j s x * (q^2/N) := by
    change _ = ((N:ℝ)*(twiceD3 (link x) s/2)/q^2-3/2)*_
    field_simp
  rw [he,hf,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ q/√(N:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ q^2/N)]
  exact ⟨mul_le_mul_of_nonneg_right hu (by positivity),mul_le_mul_of_nonneg_right hz (by positivity)⟩

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R d ρ : ℝ}

def lowD (N j : ℕ) (a : ℝ) := 3*j*minimum N j a/N - a*(maximum N j a/√(N:ℝ))
def highD (N j : ℕ) (a : ℝ) := 3*j*maximum N j a/N + a*(maximum N j a/√(N:ℝ))
def lowH (N j : ℕ) (a : ℝ) := 3*(minimum N j a)^2/(2*N) - a*((maximum N j a)^2/N)
def highH (N j : ℕ) (a : ℝ) := 3*(maximum N j a)^2/(2*N) + a*((maximum N j a)^2/N)

theorem limits (ht : tight j s a) (hx : x ∈ ordinarySet s) :
    lowD N j a ≤ d2 (link x) s ∧ d2 (link x) s ≤ highD N j a ∧
    lowH N j a ≤ twiceD3 (link x) s / 2 ∧ twiceD3 (link x) s / 2 ≤ highH N j a := by
  obtain ⟨hl,hu⟩ := available_bounds ht (nonempty_iff_ne_empty.mp ⟨x,(mem_filter.mp hx).1⟩)
  obtain ⟨h1,h2⟩ := ordinary_counts ht hx
  have ha := (error_nonneg _ _).trans ht.1
  have h3 : 0 ≤ minimum N j a := (exp_pos _).le
  rw [abs_le] at h1 h2
  unfold lowD highD lowH highH
  refine ⟨?_,?_,?_,?_⟩
  · apply le_trans _ (show 3*j*((available s).card:ℝ)/N -
        a*((available s).card/√(N:ℝ)) ≤ d2 (link x) s by linarith)
    gcongr
  · apply le_trans (show d2 (link x) s ≤ 3*j*((available s).card:ℝ)/N +
        a*((available s).card/√(N:ℝ)) by linarith)
    gcongr
  · apply le_trans _ (show 3*((available s).card:ℝ)^2/(2*N) -
        a*(((available s).card:ℝ)^2/N) ≤ twiceD3 (link x) s/2 by linarith)
    gcongr
  apply le_trans (show twiceD3 (link x) s/2 ≤ 3*((available s).card:ℝ)^2/(2*N) +
    a*(((available s).card:ℝ)^2/N) by linarith)
  gcongr

def gapD (N j : ℕ) (a d : ℝ) := max (d-lowD N j a) (highD N j a-d)
def gapH (N j : ℕ) (a d ρ : ℝ) := max (d^2*ρ-lowH N j a) (highH N j a-d^2*ρ)

def correction (B h : ℕ) (R : ℝ) := overlap h R + 7*((B:ℝ)+2)+3

theorem degree_bounds (hs : caps B h R j s) (ht : tight j s a) (hx : x ∈ ordinarySet s) :
    lowD N j a - correction B h R ≤ graphDegree s x ∧ graphDegree s x ≤ highD N j a := by
  obtain ⟨hl,hu,_⟩ := limits ht hx
  have he := hs.2.1.graph_error hx (overlap_at hs x)
  unfold correction
  exact ⟨by linarith [(abs_le.mp he).1],(graph_upper hx).trans hu⟩

theorem terminal_degrees (hs : caps B h R j s) (ht : tight j s a) {η E D : ℝ}
    (hd : 0 < d) (hg : gapD N j a d + correction B h R ≤ d*η)
    (hm : gapH N j a d ρ + (54*target N j h 1 7 R+12:ℕ) + 6 ≤ d^2*η)
    (hE : d*(1+η) ≤ E) (hD : 2*d^2*(ρ+η) ≤ D)
    (v : ZMod N) (hv : v ∈ ordinarySet s) :
    graphDegree s v ≤ E ∧ 2*tripleDegree s v ≤ D ∧
      |graphDegree s v/d - 1| ≤ η ∧ |tripleDegree s v/d^2 - ρ| ≤ η := by
  obtain ⟨hl,hu,hl',hu'⟩ := limits ht hv
  apply host_degrees hs.2.1 hd _ hm hE hD v hv (overlap_at hs v) (Nat.cast_le.mpr (hs.2.2.2 v).2.1)
    (a := gapD N j a d)
  · rw [abs_le,gapD]
    exact ⟨by linarith [le_max_left (d-lowD N j a) (highD N j a-d)],
      (sub_le_sub hu le_rfl).trans (le_max_right _ _)⟩
  · rw [abs_le,gapH]
    exact ⟨by linarith [le_max_left (d^2*ρ-lowH N j a) (highH N j a-d^2*ρ)],
      (sub_le_sub hu' le_rfl).trans (le_max_right _ _)⟩
  unfold correction at hg
  linarith

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {s : Finset (ZMod N)} {B h k q : ℕ} {R d ρ Z δ : ℝ}

structure Box (N j B h : ℕ) (a R d b L : ℝ) : Prop where
  alive : a < log N - 3*time N j
  room : ((54*target N j h 1 4 R+2:ℕ):ℝ) < minimum N j a
  positive : 0 < d
  lower : 0 ≤ b
  upper : 0 ≤ L
  left : b*d ≤ lowD N j a - correction B h R
  right : highD N j a ≤ L*d

structure Levels (N q : ℕ) (L δ : ℝ) where
  levels : ℕ
  ξ : ℝ
  scale : 0 ≤ ξ
  small : (4*L)^q * δ^2 ≤ ξ^(q+2)
  volume : 3*(N:ℝ)^(((q+2:ℕ):ℝ)⁻¹) ≤ 2^levels * ξ

namespace Box
variable {L : ℝ} (C : Box N j B h a R d b L)

include C in
theorem live (hs : caps B h R j s) (ht : tight j s a) :
    (ordinarySet s).Nonempty :=
  nonempty hs (C.room.trans_le (ht.minimum_le (open_set le_rfl C.alive ht) le_rfl))

include C in
theorem degree (hs : caps B h R j s) (ht : tight j s a) (x : ZMod N) (hx : x ∈ ordinarySet s) :
    b ≤ graphDegree s x/d ∧ graphDegree s x/d ≤ L :=
  let hp := degree_bounds hs ht hx
  ⟨(le_div_iff₀ C.positive).mpr (C.left.trans hp.1),
   (div_le_iff₀ C.positive).mpr (hp.2.trans C.right)⟩

theorem volume (D : Levels N q L δ) (s : Finset (ZMod N)) :
    3*((ordinarySet s).card:ℝ)^(((q+2:ℕ):ℝ)⁻¹) ≤ 2^D.levels * D.ξ := by
  apply le_trans _ D.volume
  have he : (ordinarySet s).card ≤ N := by simpa [ZMod.card] using card_le_univ (ordinarySet s)
  gcongr

def drift (C : Box N j B h a R d b L) (hs : caps B h R j s) (ht : tight j s a) (D : Levels N q L δ) (hk : 0 < k)
    (hp : 0 < highD N j a) (he : 0 < 2*highH N j a) :
    DriftRows s k q d b δ where
  nonempty := C.live hs ht
  B := B
  rep := hs.2.1
  V := overlap h R
  positive := by unfold overlap;positivity
  overlap := fun x _ => overlap_at hs x
  E := 2*highH N j a
  ep := he
  pair := fun _ hx => by linarith [(limits ht hx).2.2.2]
  D := highD N j a
  dp := hp
  row := fun _ hx => (limits ht hx).2.1
  degree := C.positive
  lower := C.lower
  L := L
  upper := C.upper
  rows := C.degree hs ht
  half := hk
  levels := D.levels
  ξ := D.ξ
  scale := D.scale
  small := D.small
  max_input := volume D s

end Box

structure EndScale (N j B h k : ℕ) (a R d ρ Z b δ : ℝ) where
  L : ℝ
  box : Box N j B h a R d b L
  q : ℕ
  levels : Levels N q L δ
  η : ℝ
  E : ℝ
  D : ℝ
  γ : ℝ
  α : ℝ
  ε : ℝ
  rate : 0 ≤ γ
  noise : 0 ≤ ε
  mix : 0 ≤ ρ
  horizon : 0 ≤ Z
  slope : ρ*(2*Z+1) ≤ 1
  sparse : (Z+1)/d ≤ 1/4
  cap : 0 < D
  error : 0 ≤ α
  absorb : 2*α ≤ (3*γ+3*((Z+1)/d^2)*D)*ε
  taylor : E*(12*((Z+1)/d)^2)+(D/2)*(20*((Z+1)/d)^3) ≤ α
  bias : η*(Z+1) + η*(Z+1)^2 ≤ α
  graph : gapD N j a d + correction B h R ≤ d*η
  triple : gapH N j a d ρ + (54*target N j h 1 7 R+12:ℕ) + 6 ≤ d^2*η
  boundE : d*(1+η) ≤ E
  boundD : 2*d^2*(ρ+η) ≤ D
  steps : 0 < k
  mixing : (2*L+levels.levels)*levels.ξ ≤ γ

def EndScale.host (F : EndScale N j B h k a R d ρ Z b δ)
    (hs : caps B h R j s) (ht : tight j s a) : TraceHost s d ρ Z b δ k :=
  ⟨F.box.live hs ht,F.q,F.η,F.E,F.D,F.γ,F.α,F.ε,F.rate,F.noise,F.box.positive,
  F.mix,F.horizon,F.slope,F.sparse,F.cap,F.error,F.absorb,F.taylor,F.bias,
  terminal_degrees hs ht F.box.positive F.graph F.triple F.boundE F.boundD,
  F.box.lower,F.L,F.box.upper,F.box.degree hs ht,F.steps,F.levels.levels,F.levels.ξ,
  F.levels.scale,F.levels.small,Box.volume F.levels s,F.mixing⟩

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {B h k q : ℕ} {R d L δ : ℝ}

def maxGrowth (N j : ℕ) (a D E : ℝ) :=
  2 / √(N:ℝ) + (1/minimum N j a)*(2*D) + (√(N:ℝ)/(minimum N j a)^2)*(2*E)

theorem growth_max {s : Finset (ZMod N)} (ht : tight j s a) (hq : available s ≠ ∅)
    {D E : ℝ} (hd : 0 ≤ D) (he : 0 ≤ E) : growth s D E ≤ maxGrowth N j a D E := by
  have hl := ht.minimum_le hq le_rfl
  have hm : 0 < minimum N j a := exp_pos _
  unfold growth maxGrowth
  gcongr

theorem guarded_status (ha : 0 ≤ a) (hq : a < log N-3*time N n) :
    Status (guard (N := N) B h o R I a) n B a (overlap h R) :=
  status ha (fun _ hi _ hs => ⟨open_set hi.le hq hs.2.1,hs.2.1,hs.1⟩)

structure TraceScale (N n j B h k : ℕ) (a R d b δ L : ℝ) where
  box : Box N j B h a R d b L
  half : 0 < k
  positive : 0 < δ
  β : ℝ
  g : ℝ
  scale : 0 ≤ β
  gap : 0 < g
  slack : β+g ≤ 1/2
  length : 4+4*g ≤ ((2*k:ℕ):ℝ)*g
  start : 0 < j
  exponent : 3*time N j = β*log N
  low : -log N/2 ≤ log j+(-log N+a+3*((4*(2*k):ℕ):ℝ)*((n:ℝ)/N))
  high : (j:ℝ)*exp ((-log N+a+3*((4*(2*k):ℕ):ℝ)*((n:ℝ)/N))+2*time N j) ≤ 1

namespace TraceScale
variable (F : TraceScale N n j B h k a R d b δ L)

def build (F : TraceScale N n j B h k a R d b δ L) (H : Status (guard (N := N) B h o R I a) n B a (overlap h R)) (hj : j ≤ n) :
    Moment (guard (N := N) B h o R I a) j k d b δ where
  τ := time N
  err := fun _ => orbitError N n (4*(2*k)) B a (overlap h R)
  η := a
  jump := (n:ℝ)/N
  h := 4*(2*k)
  b := F.β
  g := F.g
  guard := H.guard hj _
  positive := F.box.positive
  lower := F.box.lower
  threshold := F.positive
  degree := fun _ hs => ⟨F.box.live hs.1 hs.2.1,
    fun i hi => (F.box.degree hs.1 hs.2.1 i hi).1⟩
  half := F.half
  capacity := le_rfl
  scale := F.scale
  gap := F.gap
  slack := F.slack
  length := F.length
  time := F.start
  exponent := F.exponent
  low := F.low
  high := F.high

def total :=
  momentCost N (2*k) j (time N j) (-log N+a+3*((4*(2*k):ℕ):ℝ)*((n:ℝ)/N))
    (j*orbitError N n (4*(2*k)) B a (overlap h R)) F.g

def price (p : ℝ) := (F.total / d^(2*k) - b^(2*k)*(1-p)) / δ^(2*k)

theorem excess_bound (H : Status (guard (N := N) B h o R I a) n B a (overlap h R))
    (hj : j ≤ n) {p : ℝ} (hp : Chain N (guard B h o R I a) n p) :
    (F.build H hj).excess ≤ F.price p := by
  have he : (F.build H hj).cost = F.total := by
    simp only [build,Moment.cost,total,sum_const,card_range,nsmul_eq_mul]
  have hπ := (loss_mono hj).trans hp.bound
  unfold loss at hπ
  unfold Moment.excess price
  rw [he]
  have hd := F.positive
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (by linarith)
    (pow_nonneg F.box.lower _))

end TraceScale
end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {B h : ℕ} {R p y : ℝ}

def boundary (B h : ℕ) (R d L : ℝ) (l : ℕ) (ξ : ℝ) :=
  d*((2*L+l)*ξ) + overlap h R + 7*((B:ℝ)+2)+3

structure RestartScale (N o j B h : ℕ) (R I a p y : ℝ) (err : ℕ → ℝ) where
  q : ℕ
  d : ℕ → ℝ
  c : ℕ → ℝ
  δ : ℕ → ℝ
  k : ℕ → ℕ
  r : ℕ → ℝ
  ω : ℕ → ℝ
  e : ℕ → ℝ
  L : ℕ → ℝ
  K : ℝ
  b : ℝ
  hb : 0 < b
  hi : 0 ≤ I
  hc : 0 ≤ K
  nonneg : 0 ≤ a
  openAt : a < log N-3*time N (o+j)
  hw : ∀ l < j, 0 ≤ ω (o+l)
  hr : ∀ l < j, 0 ≤ r l
  positive : ∀ l < j, 0 < highD N (o+l) a ∧ 0 < 2*highH N (o+l) a
  F : ∀ i ∈ interval o j, TraceScale N (o+j) i B h (k i) a R (d i) (c i) (δ i) (L i)
  D : ∀ i ∈ interval o j, Levels N q (L i) (δ i)
  fast : ∀ l, ∀ hl : l < j,
    let A := D (o+l) (mem_image.mpr ⟨l,mem_range.mpr hl,rfl⟩)
    maxGrowth N (o+l) a (boundary B h R (d (o+l)) (L (o+l)) A.levels A.ξ)
      (2*highH N (o+l) a) ≤ r l
  slow : ∀ l < j, maxGrowth N (o+l) a (highD N (o+l) a)
    (2*highH N (o+l) a) ≤ r l + K*ω (o+l)
  ht : ∀ l, ∀ hl : l ∈ interval o j, p + (F l hl).price p ≤ e l
  bound : ∀ l ≤ j, limitError N q l I b K r (fun i => err (o+i)) ≤ y

theorem below {i : ℕ} (hl : i ∈ interval o j) : i ≤ o+j := by
  obtain ⟨l,hm,rfl⟩ := mem_image.mp hl
  exact Nat.add_le_add_left (mem_range.mp hm).le o

def RestartScale.build (P : Chain N (guard B h o R I a) (o+j) p)
    (T : TimeBudget (guard (N := N) B h o R I a) (o+j) V J)
    (S : RestartScale N o j B h R I a p y T.bias) :
    Refinement (guard (N := N) B h o R I a) o j I y p where
  q := S.q
  d := S.d
  c := S.c
  δ := S.δ
  h := S.k
  r := S.r
  ω := S.ω
  e := S.e
  K := S.K
  b := S.b
  V := V
  J := J
  hb := S.hb
  hi := S.hi
  hc := S.hc
  T := T
  hw := S.hw
  hrows := by
    intro i hi s hs
    have hm : o+i ∈ interval o j := mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
    let F := S.F (o+i) hm
    let D := S.D (o+i) hm
    let C := F.box.drift hs.1 hs.2.1 D F.half (S.positive i hi).1 (S.positive i hi).2
    have ho := open_set (below hm) S.openAt hs.2.1
    refine ⟨C,S.hr i hi,S.hw i hi,?_,?_⟩
    · exact (growth_max hs.2.1 ho C.corrected_nonneg C.ep.le).trans (S.fast i hi)
    exact (growth_max hs.2.1 ho C.dp.le C.ep.le).trans (S.slow i hi)
  B := fun l hl => (S.F l hl).build (guarded_status S.nonneg S.openAt) (below hl)
  ht := fun l hl => (add_le_add le_rfl ((S.F l hl).excess_bound
    (guarded_status S.nonneg S.openAt) (below hl) P)).trans (S.ht l hl)
  bound := S.bound

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness

structure Config where
  B : ℕ
  h : ℕ
  o : ℕ
  R : ℝ
  I : ℝ
  a : ℝ

def Config.guarded (U : Config) (N : ℕ) [NeZero N] : ℕ → Finset (ZMod N) → Prop :=
  guard U.B U.h U.o U.R U.I U.a

def EndScale.rad {N j B h k : ℕ} {R d ρ Z δ : ℝ} (F : EndScale N j B h k a R d ρ Z b δ) :=
  F.E*(2/d) + 4*((Z+1)/d^2)*(F.D/2) + 2*F.α

def EndScale.rateSum {N j B h k : ℕ} {R d ρ Z δ : ℝ}
    (F : EndScale N j B h k a R d ρ Z b δ) :=
  3*F.γ+3*((Z+1)/d^2)*F.D

structure FinalScale (N j k M depth : ℕ) (U : Config) (p d b δ C price z : ℝ) where
  ρ : ℝ
  Z : ℝ
  F : EndScale N j U.B U.h k U.a U.R d ρ Z b δ
  A : TraceScale N j j U.B U.h k U.a U.R d b δ F.L
  nonneg : 0 ≤ U.a
  size : maximum N j U.a ≤ 2*N*p
  horizon : 4 ≤ log (1+d)
  trace : A.price price ≤ z
  small : d/M * exp 2 * 2 ≤ 1
  grid : scalarGrid ρ (d/M) M ≤ Z
  radius : ((N:ℝ)^(((F.q+2:ℕ):ℝ)⁻¹)+1)*(F.ε * exp ((3*exp (2+F.rad)*F.rateSum)*Z)) ≤ 1
  cost : C = 2*exp (2+F.rad)
  power : ℕ
  width : 8*(2*exp (2+F.rad))^2*(F.E+F.D*beta d M) ≤ ((power:ℝ)+1)*d
  trunc : (1/2:ℝ)^depth * (1+d)^(power+2) ≤ 1/(16*d)

namespace FinalScale
variable {k M depth : ℕ} {U : Config} {p d δ C price z : ℝ}
    (S : FinalScale N j k M depth U p d b δ C price z)

include S in
theorem charge (hp : Chain N (U.guarded N) j price) :
    ∃ B : Moment (U.guarded N) j k d b δ, B.excess ≤ z := by
  have H := guarded_status (B := U.B) (h := U.h) (R := U.R) (I := U.I) (o := U.o)
    S.nonneg S.F.box.alive
  exact ⟨S.A.build H le_rfl,(S.A.excess_bound H le_rfl hp).trans S.trace⟩

include S in
theorem terminal (s : Finset (ZMod N)) (hs : U.guarded N j s) :
    Legal s ∧ ((available s).card : ℝ) ≤ 2*N*p ∧ 4 ≤ log (1+d) ∧
    ∃ (ρ Z : ℝ) (B : TraceHost s d ρ Z b δ k),
      d / M * exp 2 * 2 ≤ 1 ∧ scalarGrid ρ (d / M) M ≤ Z ∧
      (((ordinarySet s).card : ℝ)^B.p⁻¹+1) *
        (B.ε * exp ((3*exp (2+B.radius)*B.κ)*Z)) ≤ 1 ∧
      C = 2*exp (2+B.radius) ∧
      ∃ a : ℕ, 8*(2*exp (2+B.radius))^2*(B.E+B.D*beta d M) ≤ ((a:ℝ)+1)*d ∧
        (1/2:ℝ)^depth * (1+d)^(a+2) ≤ 1/(16*d) := by
  have ht := hs.2.1
  have hq := open_set le_rfl S.F.box.alive ht
  refine ⟨hs.1.1.1,(available_bounds ht hq).2.trans S.size,S.horizon,S.ρ,S.Z,
    S.F.host hs.1 ht,S.small,S.grid,?_,S.cost,S.power,S.width,S.trunc⟩
  apply le_trans _ S.radius
  change (((ordinarySet s).card : ℝ)^(((S.F.q+2:ℕ):ℝ)⁻¹)+1) *
    (S.F.ε * exp ((3*exp (2+S.F.rad)*S.F.rateSum)*S.Z)) ≤ _
  have he : (ordinarySet s).card ≤ N := by simpa [ZMod.card] using card_le_univ (ordinarySet s)
  have hn := S.F.noise
  gcongr

end FinalScale
end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter Paths Auxiliary.Witness
noncomputable section

theorem bennett_of_scales
    (r p d : ℕ → ℝ) (U : ℕ → Config)
    (depth M : ℕ → ℕ) (C b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (z : ℕ → ℝ) (hz : Tendsto z atTop (nhds 0))
    (price : ℕ → ℝ) (hprice : Tendsto price atTop (nhds 0))
    (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (hsmall : Tendsto (fun k => r k / Real.log (parameter k)) atTop (nhds 0))
    (hscale : ∀ᶠ k in atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hchain : ∀ᶠ k in atTop, Auxiliary.Chain (2*(k+1))
      ((U k).guarded (2*(k+1))) (cutoff r k) (price k))
    (hfinal : ∀ᶠ k in atTop, Nonempty (FinalScale (2*(k+1)) (cutoff r k)
      (w k) (M k) (depth k) (U k) (p k) (d k) (b k) (δ k) (C k) (price k) (z k)))
    (hl : ∀ᶠ k in atTop,
      restricted ((U k).guarded (2*(k+1)))
        (badRate (fun s => graphCharge (d k) (C k) (M k) (depth k) s))
        (cutoff r k) 0 ∅ ≤ 1/(16*d k)) :
    Bennett := by
  let g := fun k => (U k).guarded (2*(k+1))
  have he : ∀ k, trackingGuard r g k = g k := by
    intro k
    funext i s
    exact propext ⟨fun h => h.1,fun h => ⟨h,fun _ => h.1.1.2⟩⟩
  refine bennett_of_restarts r p d g depth M (fun k _ => C k) b δ w ?_ z hz ?_
    hr hsmall hscale hsize price hprice ?_ ?_ ?_
  · filter_upwards [hfinal] with k hk
    obtain ⟨S⟩ := hk
    exact ⟨S.F.box.lower,S.A.positive⟩
  · filter_upwards [hchain,hfinal] with k hp hk
    obtain ⟨S⟩ := hk
    rw [he]
    exact S.charge hp
  · filter_upwards [hchain] with k hk
    rw [he]
    exact hk
  · filter_upwards [hfinal] with k hk
    obtain ⟨S⟩ := hk
    rw [he]
    intro s hs
    have hu : 4*parameter k*p k = 2*((2*(k+1):ℕ):ℝ)*p k := by
      unfold parameter
      push_cast
      ring
    rw [hu]
    exact S.terminal s hs
  filter_upwards [hfinal,hl] with k hk ht
  obtain ⟨S⟩ := hk
  rw [he]
  exact ⟨S.F.box.positive,ht⟩

end
end Response.SumFree
