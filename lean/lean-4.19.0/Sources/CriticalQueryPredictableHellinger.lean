module

public import CriticalQuery
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

/-!
# Conditional Hellinger bound under a predictable pathwise cap

For each fine history the source and reference specify an emission kernel.
They may attach the same conditional update of hidden state after emission.
The exact affinity chain identity permits summing along all paths under a
deterministic local remaining budget. This is the finite stopping tool in
the integer offspring/old-endpoint-bin comparison; it makes no host estimates.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β]

def aff (p q : FiniteLaw α) : ℝ :=
  ∑ x, √(p.mass x) * √(q.mass x)

def hsq (p q : FiniteLaw α) : ℝ :=
  ∑ x, (√(p.mass x) - √(q.mass x)) ^ 2

theorem aff_le_one (p q : FiniteLaw α) : aff p q ≤ 1 := by
  simpa only [aff,p.total,q.total,Real.sqrt_one,mul_one] using
    Real.sum_sqrt_mul_sqrt_le (univ : Finset α) p.nonneg q.nonneg

theorem hsq_aff (p q : FiniteLaw α) : hsq p q = 2 - 2 * aff p q := by
  unfold hsq aff
  have he : ∀ x, (√(p.mass x) - √(q.mass x)) ^ 2 =
      p.mass x + q.mass x - 2 * (√(p.mass x) * √(q.mass x)) := by
    intro x
    rw [sub_sq, Real.sq_sqrt (p.nonneg x), Real.sq_sqrt (q.nonneg x)]
    ring
  simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, p.total, q.total]
  ring

def join (p : FiniteLaw α) (K : α → FiniteLaw β) : FiniteLaw (α × β) where
  mass z := p.mass z.1 * (K z.1).mass z.2
  nonneg z := mul_nonneg (p.nonneg _) ((K _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, fun x => (K x).total, mul_one, p.total]

theorem aff_join (p q : FiniteLaw α) (K L : α → FiniteLaw β) :
    aff (join p K) (join q L) =
      ∑ x, (√(p.mass x) * √(q.mass x)) * aff (K x) (L x) := by
  rw [aff, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [aff, mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [join, Real.sqrt_mul (p.nonneg x), Real.sqrt_mul (q.nonneg x)]
  ring

theorem hsq_join (p q : FiniteLaw α) (K L : α → FiniteLaw β) :
    hsq (join p K) (join q L) =
      hsq p q + ∑ x, (√(p.mass x) * √(q.mass x)) * hsq (K x) (L x) := by
  simp only [hsq_aff, aff_join]
  unfold aff
  have he : ∀ x, √(p.mass x) * √(q.mass x) *
      (2 - 2 * ∑ y, √((K x).mass y) * √((L x).mass y)) =
      2 * (√(p.mass x) * √(q.mass x)) -
        2 * ((√(p.mass x) * √(q.mass x)) *
          (∑ y, √((K x).mass y) * √((L x).mass y))) := by
    intro x
    ring
  simp only [he, sum_sub_distrib, ← mul_sum]
  ring

/-- The potentially different emissions cost exactly the same Hellinger
distance after both sides use the same latent-update kernel. -/
theorem hsq_common_update (p q : FiniteLaw α) (K : α → FiniteLaw β) :
    hsq (join p K) (join q K) = hsq p q := by
  rw [hsq_join]
  simp [hsq]

def nilLaw : FiniteLaw PUnit where
  mass _ := 1
  nonneg _ := zero_le_one
  total := by simp

universe u

def Path (Ω : Type u) : ℕ → Type u
  | 0 => PUnit
  | n+1 => Ω × Path Ω n

instance pathFintype : (n : ℕ) → Fintype (Path α n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 => by
    letI : Fintype (Path α n) := pathFintype n
    exact inferInstanceAs (Fintype (α × Path α n))

/-- Prefix h is written in reverse order; each kernel may depend on all of it. -/
def pathLaw (K : List α → FiniteLaw α) (h : List α) :
    (n : ℕ) → FiniteLaw (Path α n)
  | 0 => nilLaw
  | n+1 => join (K h) (fun x => pathLaw K (x :: h) n)

/-- A predictable cutoff compares the cost of the upcoming emission to the
remaining budget before reading it. Cost zero on all future states after a
permanent switch satisfies this interface. No rare-event expectation is used. -/
def PathBudget (K L : List α → FiniteLaw α) (b : List α → ℝ) :
    List α → ℕ → Prop
  | h, 0 => 0 ≤ b h
  | h, n+1 => 0 ≤ b h - hsq (K h) (L h) ∧
      ∀ x, b (x :: h) ≤ b h - hsq (K h) (L h) ∧ PathBudget K L b (x :: h) n

theorem hsq_pathLaw_le (K L : List α → FiniteLaw α) (b : List α → ℝ)
    (h : List α) (n : ℕ) (hb : PathBudget K L b h n) :
    hsq (pathLaw K h n) (pathLaw L h n) ≤ b h := by
  induction n generalizing h with
  | zero =>
    change 0 ≤ b h at hb
    simpa [pathLaw,hsq] using hb
  | succ n ih =>
    change hsq (join (K h) (fun x => pathLaw K (x :: h) n))
      (join (L h) (fun x => pathLaw L (x :: h) n)) ≤ b h
    rw [hsq_join]
    have hStep : ∀ x, b (x::h) ≤ b h - hsq (K h) (L h) ∧
        PathBudget K L b (x::h) n := hb.2
    have hcost : 0 ≤ b h - hsq (K h) (L h) := hb.1
    calc
      _ ≤ hsq (K h) (L h) +
          ∑ x, (√((K h).mass x) * √((L h).mass x)) * (b h - hsq (K h) (L h)) := by
        apply add_le_add_right
        apply sum_le_sum
        intro x _
        exact mul_le_mul_of_nonneg_left
          ((ih (x::h) (hStep x).2).trans (hStep x).1) (by positivity)
      _ = hsq (K h) (L h) + aff (K h) (L h) * (b h - hsq (K h) (L h)) := by
        rw [aff,sum_mul]
      _ ≤ b h := by
        linarith [mul_le_mul_of_nonneg_right (aff_le_one (K h) (L h)) hcost]


theorem eventTVBound_hsq (p q : FiniteLaw α) :
    EventTVBound p.mass q.mass (√(hsq p q)) := by
  classical
  let d := fun x => p.mass x - q.mass x
  have hd : ∑ x, d x = 0 := by simp only [d,sum_sub_distrib,p.total,q.total,sub_self]
  have hl (x : α) :
      |d x| = |√(p.mass x) - √(q.mass x)| * (√(p.mass x) + √(q.mass x)) := by
    have h : d x = (√(p.mass x) - √(q.mass x)) *
        (√(p.mass x) + √(q.mass x)) := by
      dsimp [d]
      nlinarith [Real.sq_sqrt (p.nonneg x), Real.sq_sqrt (q.nonneg x)]
    rw [h, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √(p.mass x) + √(q.mass x))]
  have hplus : (∑ x, (√(p.mass x) + √(q.mass x)) ^ 2) ≤ 4 := by
    have h' (x : α) : (√(p.mass x) + √(q.mass x)) ^ 2 ≤ 2 * (p.mass x + q.mass x) := by
      nlinarith [sq_nonneg (√(p.mass x) - √(q.mass x)),
        Real.sq_sqrt (p.nonneg x), Real.sq_sqrt (q.nonneg x)]
    have h := sum_le_sum (s := (univ : Finset α)) (fun x _ => h' x)
    simpa only [← mul_sum,sum_add_distrib,p.total,q.total,show (2:ℝ)*(1+1)=4 by norm_num] using h
  have hplus2 : √(∑ x, (√(p.mass x) + √(q.mass x)) ^ 2) ≤ 2 := by
    calc
      _ ≤ √(4:ℝ) := Real.sqrt_le_sqrt hplus
      _ = 2 := by norm_num
  have hh : (∑ x, |d x|) ≤ √(hsq p q) * 2 := by
    simp only [hl,hsq]
    calc
      _ ≤ √(∑ x, |√(p.mass x) - √(q.mass x)| ^ 2) *
          √(∑ x, (√(p.mass x) + √(q.mass x)) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ _ := by
        simp only [sq_abs]
        exact mul_le_mul_of_nonneg_left hplus2 (Real.sqrt_nonneg _)
  intro t
  rw [← sum_sub_distrib]
  change |∑ x ∈ t, d x| ≤ _
  have hsplit := sum_add_sum_compl t d
  rw [hd] at hsplit
  have hn : (∑ x ∈ tᶜ, d x) = -(∑ x ∈ t, d x) := by linarith
  have ha : |∑ x ∈ t, d x| + |∑ x ∈ tᶜ, d x| ≤ ∑ x, |d x| := by
    rw [← sum_add_sum_compl t (fun x => |d x|)]
    exact add_le_add (abs_sum_le_sum_abs d t) (abs_sum_le_sum_abs d tᶜ)
  rw [hn,abs_neg] at ha
  linarith

theorem pathLaw_eventTV_of_budget (K L : List α → FiniteLaw α) (b : List α → ℝ)
    (h : List α) (n : ℕ) (hb : PathBudget K L b h n) :
    EventTVBound (pathLaw K h n).mass (pathLaw L h n).mass (√(b h)) := by
  intro s
  exact (eventTVBound_hsq (pathLaw K h n) (pathLaw L h n) s).trans
    (Real.sqrt_le_sqrt (hsq_pathLaw_le K L b h n hb))


theorem hsq_self (p : FiniteLaw α) : hsq p p = 0 := by simp [hsq]

def spend (e : Option ℝ) (b : ℝ) : Option ℝ :=
  e.bind fun a => if b ≤ a then some (a-b) else none

/-- Track the remaining budget from the full reverse-order fine history. A
failed spend enters an absorbing state regardless of later emissions. -/
def remain (K L : List α → FiniteLaw α) (e : ℝ) : List α → Option ℝ
  | [] => some e
  | _::h => spend (remain K L e h) (hsq (K h) (L h))

/-- Switch before reading any emission that would exhaust the budget. -/
def capped (K L : List α → FiniteLaw α) (e : ℝ) (h : List α) : FiniteLaw α :=
  if (spend (remain K L e h) (hsq (K h) (L h))).isSome then K h else L h

theorem remain_nonneg (K L : List α → FiniteLaw α) {e : ℝ} (he : 0 ≤ e)
    (h : List α) : 0 ≤ (remain K L e h).getD 0 := by
  cases h with
  | nil => exact he
  | cons x h =>
    simp only [remain]
    cases hr : remain K L e h with
    | none => simp [spend]
    | some a =>
      by_cases ha : hsq (K h) (L h) ≤ a <;> simp [spend, ha]

theorem capped_PathBudget (K L : List α → FiniteLaw α) {e : ℝ} (he : 0 ≤ e)
    (h : List α) (n : ℕ) :
    PathBudget (capped K L e) L (fun z => (remain K L e z).getD 0) h n := by
  induction n generalizing h with
  | zero => exact remain_nonneg K L he h
  | succ n ih =>
    have hr0 := remain_nonneg K L he h
    refine ⟨?_, fun x => ⟨?_, ih (x::h)⟩⟩
    · cases hr : remain K L e h with
      | none => simp [capped,hr,spend,hsq_self]
      | some a =>
        by_cases ha : hsq (K h) (L h) ≤ a
        · simp [capped,hr,spend,ha]
        · simpa [capped,hr,spend,ha,hsq_self] using hr0
    · cases hr : remain K L e h with
      | none => simp [capped,remain,hr,spend,hsq_self]
      | some a =>
        by_cases ha : hsq (K h) (L h) ≤ a
        · simp [capped,remain,hr,spend,ha]
        · simpa [capped,remain,hr,spend,ha,hsq_self] using hr0

def finalHistory : (n : ℕ) → List α → Path α n → List α
  | 0,h,_ => h
  | n+1,h,x => finalHistory n (x.1::h) x.2

theorem remain_none_absorbs (K L : List α → FiniteLaw α) (e : ℝ)
    (n : ℕ) (h : List α) (w : Path α n) (hb : remain K L e h = none) :
    remain K L e (finalHistory n h w) = none := by
  induction n generalizing h with
  | zero => exact hb
  | succ n ih =>
    exact ih (w.1::h) w.2 (by simp [remain,hb,spend])

/-- On every path that passed all the predictable checks, the capped and
actual unmodified source assign literally the same probability. -/
theorem capped_same_on_pass (K L : List α → FiniteLaw α) (e : ℝ)
    (n : ℕ) (h : List α) (w : Path α n)
    (hg : (remain K L e (finalHistory n h w)).isSome) :
    (pathLaw K h n).mass w = (pathLaw (capped K L e) h n).mass w := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have hb : (spend (remain K L e h) (hsq (K h) (L h))).isSome := by
      cases hm : spend (remain K L e h) (hsq (K h) (L h)) with
      | none =>
        have hnone : remain K L e (w.1::h) = none := hm
        have hfalse := remain_none_absorbs K L e n (w.1::h) w.2 hnone
        change (remain K L e (finalHistory n (w.1::h) w.2)).isSome = true at hg
        rw [hfalse] at hg
        simp at hg
      | some a => rfl
    change (K h).mass w.1 * (pathLaw K (w.1::h) n).mass w.2 =
      (capped K L e h).mass w.1 * (pathLaw (capped K L e) (w.1::h) n).mass w.2
    rw [ih (w.1::h) w.2 hg, capped, ite_eq_left hb]

def failMass (p : FiniteLaw α) (good : α → Prop) : ℝ := by
  classical
  exact ∑ x ∈ univ.filter (fun x => ¬good x), p.mass x

theorem eventTVBound_same_on (p q : FiniteLaw α) (good : α → Prop)
    (he : ∀ x, good x → p.mass x = q.mass x) :
    EventTVBound p.mass q.mass (failMass p good) := by
  classical
  unfold failMass
  have heq (s : Finset α) : (∑ x ∈ s.filter good, p.mass x) = ∑ x ∈ s.filter good, q.mass x :=
    sum_congr rfl fun x hx => he x (mem_filter.mp hx).2
  have hbg : (∑ x ∈ univ.filter (fun x => ¬good x), p.mass x) =
      (∑ x ∈ univ.filter (fun x => ¬good x), q.mass x) := by
    have hp := sum_filter_add_sum_filter_not (s := (univ : Finset α)) good p.mass
    have hq := sum_filter_add_sum_filter_not (s := (univ : Finset α)) good q.mass
    rw [p.total,heq] at hp
    rw [q.total] at hq
    linarith
  intro s
  rw [← sum_filter_add_sum_filter_not (s := s) good p.mass,
    ← sum_filter_add_sum_filter_not (s := s) good q.mass, heq s]
  have hposp : 0 ≤ ∑ x ∈ s.filter (fun x => ¬good x), p.mass x :=
    sum_nonneg fun x _ => p.nonneg x
  have hposq : 0 ≤ ∑ x ∈ s.filter (fun x => ¬good x), q.mass x :=
    sum_nonneg fun x _ => q.nonneg x
  have hsub : s.filter (fun x => ¬good x) ⊆ (univ : Finset α).filter (fun x => ¬good x) :=
    filter_subset_filter _ (subset_univ s)
  have hp := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => p.nonneg x)
  have hq := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => q.nonneg x)
  rw [← hbg] at hq
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- End-to-end stopped comparison: pay the actual source failure probability
and sqrt of the certified pathwise cost. Valid for hidden fine states and,
by eventTVBound_pushMass, any output projection. -/
theorem eventTVBound_of_predictable_stop (K L : List α → FiniteLaw α) {e : ℝ} (he : 0 ≤ e)
    (n : ℕ) :
    EventTVBound (pathLaw K [] n).mass (pathLaw L [] n).mass
      (failMass (pathLaw K [] n) (fun w => (remain K L e (finalHistory n [] w)).isSome) + √e) := by
  let p := pathLaw K [] n
  let q := pathLaw (capped K L e) [] n
  have hc := eventTVBound_same_on p q _ (capped_same_on_pass K L e n [])
  have hd := pathLaw_eventTV_of_budget (capped K L e) L
    (fun h => (remain K L e h).getD 0) [] n (capped_PathBudget K L he [] n)
  have hd' : EventTVBound q.mass (pathLaw L [] n).mass (√e) := hd
  exact eventTVBound_triangle hc hd'

#print axioms eventTVBound_of_predictable_stop

#print axioms pathLaw_eventTV_of_budget

#print axioms hsq_join
#print axioms hsq_common_update
#print axioms hsq_pathLaw_le
end
end JSP960.CriticalQuery.Predictable

