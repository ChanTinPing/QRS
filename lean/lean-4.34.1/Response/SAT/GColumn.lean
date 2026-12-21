module

public import Response.SAT.GBin
@[expose] public section
open MeasureTheory Finset
noncomputable section
namespace Response.SAT.Disk.Geo
open ER (Law)
variable {ρ : Law} {t : ℝ} {i n : ℕ}

theorem finite_column (hr : Live ρ) (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ℕ) (s : Finset ℕ) :
    ∑ n ∈ s, L ρ n i * U ρ n t ≤ mean i t ρ := by
  let f (n : ℕ) (p : Input) := atom n i p.1.val * trial n t p.2.val
  have hf (n : ℕ) : Integrable (f n) (independent ρ ρ) := by
    apply compact_int
    unfold f atom trial
    fun_prop
  have he (n : ℕ) : L ρ n i * U ρ n t = ∫ p, f n p ∂independent ρ ρ :=
    (integral_prod_mul (fun a : Hit => atom n i a.val) (fun b : Hit => trial n t b.val)).symm
  simp only [he]
  rw [← integral_finsetSum s (fun n _ => hf n)]
  apply integral_mono_ae (integrable_finsetSum _ (fun n _ => hf n)) (row_int hr ht i)
  have hl : ∀ᵐ p ∂independent ρ ρ, 0 < p.1.val := Measure.quasiMeasurePreserving_fst.ae hr
  have hu : ∀ᵐ p ∂independent ρ ρ, 0 < p.2.val := Measure.quasiMeasurePreserving_snd.ae hr
  filter_upwards [hl,hu] with p ha hb
  have hg := column ⟨ha,p.1.property.2⟩ ⟨hb,p.2.property.2⟩ ht i
  rw [← hg.tsum_eq]
  exact hg.summable.sum_le_tsum s (fun n _ => mul_nonneg (atom_nn p.1.property _ _) (trial_nn p.2.property ht _))

theorem exchange (l : List Atom) (s : Finset ℕ) (f : ℕ → Atom → ℝ) :
    ∑ i ∈ s, avg l 10000 (f i) = avg l 10000 (fun x => ∑ i ∈ s, f i x) := by
  induction l with
  | nil => simp [avg]
  | cons a l ih =>
    simp only [avg,List.map_cons,List.sum_cons] at *
    rw [sum_add_distrib,ih,← mul_sum]

def act (ρ : Law) (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), L ρ n i * f i

theorem act_weight (ρ : Law) (n : ℕ) :
    act ρ weight n = avg probes 10000 (fun z => U ρ n (pt 100 z)) := by
  unfold act weight
  simp_rw [avg_pull]
  rw [exchange]
  simp only [L_bin]

theorem mixed_column (hr : Live ρ) (i : ℕ) (s : Finset ℕ) :
    ∑ n ∈ s, L ρ n i * act ρ weight n ≤ image ρ i := by
  simp_rw [act_weight,avg_pull]
  rw [exchange]
  exact avg_mono (fun _ hz => finite_column hr (pt_mem hz) i s)

theorem weight_pos (i : ℕ) : 0 < weight i := lt_of_lt_of_le (by norm_num) (weight_min i)

theorem act_nn (ρ : Law) (n : ℕ) : 0 ≤ act ρ weight n :=
  sum_nonneg fun i _ => mul_nonneg (L_nn _ _ _) (weight_pos i).le

theorem schwarz (ρ : Law) (f : ℕ → ℝ) (n : ℕ) :
    act ρ f n ^ 2 ≤ act ρ weight n * act ρ (fun i => f i ^ 2 / weight i) n := by
  let A := act ρ weight n
  let B := act ρ f n
  let C := act ρ (fun i => f i^2/weight i) n
  have hh (r : ℝ) : 0 ≤ A*r^2-2*B*r+C := by
    unfold A B C act
    simp only [mul_sum,sum_mul,← sum_sub_distrib,← sum_add_distrib]
    apply sum_nonneg
    intro i _
    have hw := weight_pos i
    convert mul_nonneg (L_nn ρ n i) (div_nonneg (sq_nonneg (weight i*r-f i)) hw.le) using 1
    field_simp
    ring
  have hp : 0 ≤ A := act_nn ρ n
  change B^2 ≤ A*C
  rcases hp.eq_or_lt with he|hp
  · rw [← he,zero_mul]
    by_cases h : B = 0
    · simp [h]
    have hg := hh ((C+1)/(2*B))
    rw [← he,zero_mul,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h : 2*B ≠ 0)] at hg
    linarith
  have hg := hh (B/A)
  field_simp at hg
  nlinarith
end Response.SAT.Disk.Geo
