module

public import ERHistoryUpdate
@[expose] public section

/-! Uniform moment control and contraction for a sufficiently large
cutoff, retaining the exact loss of the Poisson normalizer. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Real Finset Response.ER Macro
open scoped Classical

variable {k l : ℕ} {d r C : ℝ} {P Q : ER.Law} (hd : 0 < d)

include hd in
theorem partial_contract (hk : 3 ≤ k)
    (hg : Gap P Q C) (hc : 0 ≤ C) (hp : wild P ≤ r) (hq : wild Q ≤ r)
    {f : UnitInterval → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : Continuous f) (hl : LipTest f L) :
    |∑ j ∈ range (l+1), poissonMass d j *
      (outputTest (k:=k) (by omega) (fun _ : Fin j => P) f -
       outputTest (k:=k) (by omega) (fun _ : Fin j => Q) f)| ≤
      L * (contraction k d r * C) := by
  have hk' : 2 ≤ k := by omega
  have h0 (A : ER.Law) :
      outputTest hk' (fun _ : Fin 0 => A) f = f ⟨1,zero_le_one,le_rfl⟩ := by
    have hh (u : Fin 0 → UnitInterval) : message hk' u = ⟨1,zero_le_one,le_rfl⟩ := by
      ext; simp [message, inputs,beta_nil hk']
    simp [outputTest,hh]
  rw [sum_range_succ',h0,h0,sub_self,mul_zero,add_zero]
  let R := 1-(1-r)/(k:ℝ)
  let a := d * variationFactor k L C
  have hb := (poisson_pgf d R).mul_left a
  have he : L * (contraction k d r * C) = a * exp (d * (R-1)) := by
    rw [show d*(R-1) = -d*(1-r)/k by unfold R; ring]
    unfold a variationFactor contraction
    ring
  have cost (n : ℕ) :
      |poissonMass d (n+1) *
        (outputTest hk' (fun _ : Fin (n+1) => P) f -
         outputTest hk' (fun _ : Fin (n+1) => Q) f)| ≤ a * (poissonMass d n * R^n) := by
    rw [abs_mul,abs_of_nonneg (mass_nonneg hd.le _)]
    refine (mul_le_mul_of_nonneg_left (replace_all hk hf hL hl hg hc hp hq n)
      (mass_nonneg hd.le _)).trans ?_
    rw [← mul_assoc,poisson_shift]
    unfold a R
    exact le_of_eq (by ring)
  rw [he,← hb.tsum_eq]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => cost n).trans
    (hb.summable.sum_le_tsum _ (fun n _ => (abs_nonneg _).trans (cost n))))

theorem clipped_gap (hk : 3 ≤ k)
    (hg : Gap P Q C) (hc : 0 ≤ C) (hp : wild P ≤ r) (hq : wild Q ≤ r) :
    Gap (clipped (by omega : 2 ≤ k) hd l P) (clipped (by omega : 2 ≤ k) hd l Q)
      (contraction k d r / normalizer d l * C) := by
  intro f L hL hf hl
  have hk' : 2 ≤ k := by omega
  rw [clipped_sum hk' hd l P hf,clipped_sum hk' hd l Q hf,← sub_div,abs_div,
    abs_of_pos (normalizer_pos hd l),← sum_sub_distrib]
  simp only [← mul_sub]
  refine (div_le_div_of_nonneg_right
    (partial_contract (l:=l) hd hk hg hc hp hq hL hf hl) (normalizer_pos hd l).le).trans_eq ?_
  ring

theorem clipped_small (hk : 10000 ≤ k) (hl : 128 ≤ log k)
    (hw : d ∈ Set.Icc (ER.left k) (ER.right k)) (cut : 4/5 ≤ normalizer d l)
    (hp : wild P ≤ 2/((k:ℝ)-1)) :
    wild (clipped (by omega : 2 ≤ k) hd l P) ≤ 1/((k:ℝ)-1) := by
  have hx : (10000:ℝ) ≤ k := by exact_mod_cast hk
  have hm : 0 < (k:ℝ)-1 := by linarith
  have hk' : 2 ≤ k := by omega
  have hs : 0 ≤ 1-wild P := sub_nonneg.mpr (hp.trans (by rw [div_le_iff₀ hm]; linarith))
  have ha : expectedMissing k d P ≤ expectedMissing k (ER.left k) P := by
    unfold expectedMissing
    gcongr
    exact hw.1
  have hb : 0 ≤ expectedMissing k d P := by unfold expectedMissing; positivity
  have m : wild (transform hk' hd.le P) ≤ 4/(5*(k:ℝ)) := by
    refine (refined_mean hk' hd.le P).trans ?_
    refine le_trans ?_ (small_error (s:=wild P) (d:=ER.left k) hx hl rfl hp)
    change _ ≤ expectedMissing k (ER.left k) P/2 + expectedMissing k (ER.left k) P^2/2
    gcongr
  have h := mean_transform hk' hd.le P
    (show Continuous (fun t : UnitInterval => t.val) from continuous_subtypeVal)
  rw [wild,clipped_sum hk' hd l P continuous_subtypeVal,div_le_iff₀ (normalizer_pos hd l)]
  refine (h.summable.sum_le_tsum _ (fun j _ => mul_nonneg (mass_nonneg hd.le j)
    (integral_nonneg (fun u => (message hk' u).property.1)))).trans ?_
  rw [h.tsum_eq]
  refine m.trans (le_trans ?_ (mul_le_mul_of_nonneg_left cut (by positivity)))
  have : 0 < (k:ℝ) := by linarith
  field_simp
  linarith

#print axioms clipped_small
#print axioms clipped_gap
end Response.ERLower.WordKernel
