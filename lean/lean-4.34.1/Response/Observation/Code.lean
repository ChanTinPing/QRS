module

public import Response.ER.Empirical
@[expose] public section
open Finset Response.ER Real
noncomputable section
namespace Response.Observation
open ER.Probe (avg)
variable {Y : Type} [Fintype Y]
variable (p : Probe.Law Y) (d : Y → Y → ℝ)

def soft (y : Y) := avg p (fun z => exp (-d y z))
def length (y : Y) := -log (soft p d y)

theorem soft_pos (y : Y) : 0 < soft p d y := by
  by_contra! h
  have hz (z : Y) : p.w z = 0 := by
    have h0 : p.w z * exp (-d y z) ≤ 0 :=
      le_trans (single_le_sum (f := fun w => p.w w * exp (-d y w))
        (fun w _ => mul_nonneg (p.nonneg w) (exp_pos _).le) (mem_univ z)) h
    exact le_antisymm (nonpos_of_mul_nonpos_left h0 (exp_pos _)) (p.nonneg z)
  have he := p.total
  simp [hz] at he

theorem length_le (h : ∀ x y z, d y z ≤ d x z + d y x) (y x : Y) :
    length p d y ≤ length p d x + d y x := by
  have he : soft p d x ≤ exp (d y x) * soft p d y := by
    unfold soft
    rw [← Probe.scale]
    apply Probe.mono
    intro z
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith [h x y z])
  have hl := log_le_log (soft_pos p d x) he
  rw [log_mul (exp_pos _).ne' (soft_pos p d y).ne',log_exp] at hl
  unfold length
  linarith

theorem on_target (h0 : ∀ x, d x x = 0) :
    avg p (length p d) ≤ Profile.entropy p := by
  simp only [avg,length,Profile.entropy,mul_neg,sum_neg_distrib,neg_le_neg_iff]
  apply sum_le_sum
  intro y _
  rcases (p.nonneg y).eq_or_lt with hz|hp
  · simp [← hz]
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply log_le_log hp
  have he : p.w y * exp (-d y y) ≤ soft p d y :=
    single_le_sum (f := fun z => p.w z * exp (-d y z))
      (fun z _ => mul_nonneg (p.nonneg z) (exp_pos _).le) (mem_univ y)
  simpa [h0] using he

theorem on_other (q : Probe.Law Y) {M : ℝ} (hM : 0 < M)
    (hm : ∀ z, ∑ y, exp (-d y z) ≤ M) :
    Profile.entropy q ≤ avg q (length p d) + log M := by
  have hb : (∑ y, soft p d y) ≤ M := by
    simp only [soft,avg]
    rw [sum_comm]
    simp only [← mul_sum]
    exact (Probe.mono p hm).trans_eq (Probe.avg_const p M)
  have he (y : Y) : q.w y * (-log (q.w y)) ≤
      q.w y * length p d y + q.w y * log M + (soft p d y/M - q.w y) := by
    have hs := soft_pos p d y
    rcases (q.nonneg y).eq_or_lt with hz|hq
    · simp [← hz,(div_pos hs hM).le]
    have hh := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (div_pos hs hM) hq)) hq.le
    rw [log_div (div_pos hs hM).ne' hq.ne',log_div hs.ne' hM.ne',mul_sub (q.w y) (_/_),
      mul_div_cancel₀ _ hq.ne'] at hh
    unfold length
    linarith
  have ht := sum_le_sum (s := univ) (fun y _ => he y)
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← sum_div,← sum_mul,q.total,one_mul] at ht
  simp only [mul_neg,sum_neg_distrib] at ht
  unfold Profile.entropy avg
  linarith [(div_le_one hM).mpr hb]
end Response.Observation
