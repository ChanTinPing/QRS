module

public import Response.ER.Transform
@[expose] public section

/-! A first Bonferroni bound from the first two factorial moments of the
missing set. We can bound the message without dividing by a random product. -/
noncomputable section
open Finset
namespace Response.ER
variable {k : ℕ}

def singles (s : State k) : ℝ := s.card
def doubles (s : State k) : ℝ := (s.card:ℝ) * ((s.card:ℝ) - 1)

theorem erase_payoff (s : State k) (f : ℝ → ℝ) :
    (∑ c : Fin k, f ((s.erase c).card:ℝ)) =
      (k:ℝ) * f s.card - s.card * (f s.card - f ((s.card:ℝ)-1)) := by
  have e (c : Fin k) : f ((s.erase c).card:ℝ) =
      f s.card - (if c ∈ s then (f s.card - f ((s.card:ℝ)-1)) else 0) := by
    by_cases h : c ∈ s
    · rw [card_erase_of_mem h,Nat.cast_sub (card_pos.mpr ⟨c,h⟩),Nat.cast_one,
        ite_eq_left h,sub_sub_cancel]
    · rw [erase_eq_of_notMem h,ite_eq_right h,sub_zero]
  simp only [e,sum_sub_distrib,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin]
  ring

theorem step_singles (hk : 2 ≤ k) (u : ℝ) :
    step u (@singles k) = fun s => (1-(1-u)/k) * singles s := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  funext s
  have h := erase_payoff s id
  simp only [id] at h
  unfold step singles
  rw [h]
  field_simp
  ring

theorem step_doubles (hk : 2 ≤ k) (u : ℝ) :
    step u (@doubles k) = fun s => (1-2*(1-u)/k) * doubles s := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  funext s
  have h := erase_payoff s (fun x => x * (x-1))
  unfold step doubles
  rw [h]
  field_simp
  ring

theorem eval_singles (hk : 2 ≤ k) (us : List ℝ) :
    eval us (@singles k) = k * avoiding k 1 us := by
  induction us with
  | nil => simp [eval,singles,avoiding]
  | cons u us ih =>
    rw [eval,step_singles hk,eval_scale,ih]
    simp [avoiding]
    ring

theorem eval_doubles (hk : 2 ≤ k) (us : List ℝ) :
    eval us (@doubles k) = k * ((k:ℝ)-1) * avoiding k 2 us := by
  induction us with
  | nil => simp [eval,doubles,avoiding]
  | cons u us ih =>
    rw [eval,step_doubles hk,eval_scale,ih]
    simp [avoiding]
    ring

theorem bonferroni (hk : 2 ≤ k) (us : List ℝ) (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) :
    k * avoiding k 1 us - k * ((k:ℝ)-1) * avoiding k 2 us / 2 ≤ Z k us ∧
    2 * Y k us ≤ k * ((k:ℝ)-1) * avoiding k 2 us := by
  rw [← eval_singles hk,← eval_doubles hk]
  constructor
  · have h := linear us 1 (-(1/2)) (@singles k) doubles
    simp only [one_mul] at h
    rw [show eval us (@singles k) - eval us (@doubles k) / 2 =
      eval us (@singles k) + -(1/2) * eval us (@doubles k) by ring,← h]
    apply eval_mono us hu
    intro s
    unfold singles doubles live
    split
    · rename_i he; simp [he]
    · rename_i hn
      by_cases ho : s.card = 1
      · simp [ho]
      have ht : 2 ≤ (s.card:ℝ) := by exact_mod_cast (show 2 ≤ s.card by omega)
      nlinarith
  · unfold Y
    rw [← eval_scale]
    apply eval_mono us hu
    intro s
    unfold many doubles
    split
    · rename_i he
      have ht : 2 ≤ (s.card:ℝ) := by exact_mod_cast he
      nlinarith
    · rename_i hn
      rcases (show s.card = 0 ∨ s.card = 1 by omega) with he|he <;> simp [he]

theorem avoiding_bounds (hk : 2 ≤ k) (us : List ℝ) (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) :
    0 < avoiding k 1 us ∧ 0 ≤ avoiding k 2 us ∧ avoiding k 2 us ≤ (avoiding k 1 us)^2 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  induction us with
  | nil => simp [avoiding]
  | cons u us ih =>
    obtain ⟨h1,h2⟩ := hu u (by simp)
    obtain ⟨a,b,c⟩ := ih (fun x hx => hu _ (List.mem_cons_of_mem _ hx))
    have h : (1-u)/k ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
    have eq (r : ℕ) : avoiding k r (u::us) = (1 - r*(1-u)/(k:ℝ)) * avoiding k r us := by
      simp [avoiding]
    rw [eq,eq,Nat.cast_one,one_mul,Nat.cast_ofNat,mul_pow]
    rw [mul_div_assoc]
    exact ⟨mul_pos (by linarith) a, mul_nonneg (by linarith) b,
      mul_le_mul (by nlinarith [sq_nonneg ((1-u)/k)]) c b (sq_nonneg _)⟩

theorem beta_upper (hk : 2 ≤ k) (us : List ℝ) (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) :
    beta k us ≤ ((k:ℝ)-1) * avoiding k 1 us := by
  obtain ⟨ha,_,hab⟩ := avoiding_bounds hk us hu
  obtain ⟨hz,hy⟩ := bonferroni hk us hu
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  let r := ((k:ℝ)-1) * avoiding k 1 us
  by_cases hr : 1 ≤ r
  · exact (beta_mem hk _ hu).2.trans hr
  have hb : 0 ≤ r := mul_nonneg (by linarith) ha.le
  have hs : 0 < k * avoiding k 1 us := mul_pos hp ha
  have hd : k * ((k:ℝ)-1) * avoiding k 2 us ≤ r * (k * avoiding k 1 us) := by
    unfold r
    nlinarith only [mul_le_mul_of_nonneg_left hab (show 0 ≤ k * ((k:ℝ)-1) by
      exact mul_nonneg hp.le (by linarith))]
  have hz' : k * avoiding k 1 us / 2 ≤ Z k us := by
    nlinarith only [hz,hd,mul_le_of_le_one_left hs.le (lt_of_not_ge hr).le]
  have z : 0 < Z k us := lt_of_lt_of_le (by positivity) hz'
  exact (div_le_iff₀ z).mpr (by
    change Y k us ≤ r * Z k us
    nlinarith only [hy,hd,mul_le_mul_of_nonneg_left hz' hb])
end Response.ER
