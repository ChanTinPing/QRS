module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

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
      exact_mod_cast card_ne_zero.mpr (ne_empty_iff_nonempty.mp h)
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
    obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp hn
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
    exact_mod_cast card_ne_zero.mpr (ne_empty_iff_nonempty.mp h)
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
    exact_mod_cast card_ne_zero.mpr (ne_empty_iff_nonempty.mp hq)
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
  have hq : available s ≠ ∅ := ne_empty_iff_nonempty.mpr ⟨x,hx⟩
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
  obtain ⟨a,ha⟩ := ne_empty_iff_nonempty.mp h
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
    exact_mod_cast card_ne_zero.mpr (ne_empty_iff_nonempty.mp hq)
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
    obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp ha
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
    exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp h.1)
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
    exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp h.1)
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
    exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp h.1)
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
      exact_mod_cast card_ne_zero.mpr (ne_empty_iff_nonempty.mp he)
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
      have hq : (d.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (ne_empty_iff_nonempty.mp he)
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
    exact_mod_cast card_ne_zero.mpr (ne_empty_iff_nonempty.mp he)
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
  rw [mul_pow,← exp_natCast_mul,mul_one,mul_div_assoc] at he
  have hj : a^k / (k.factorial : ℝ) ≤ exp (exp 1*a-(k:ℝ)) := by
    rw [exp_sub, le_div_iff₀ (exp_pos _),mul_comm]
    exact he
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hj hp.le).trans ?_
  have hpow : (1+d)^m = exp (m * log (1+d)) := by rw [exp_natCast_mul,exp_log hp]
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
