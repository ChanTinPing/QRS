module

public import Response.ER.Dual
@[expose] public section
open MeasureTheory Real Finset
noncomputable section
namespace Response.ER
variable {k j : ℕ} {L C r : ℝ} {P Q : Law} {f : UnitInterval → ℝ}

theorem background_product (k : ℕ) (R : ArrayLaw j) :
    (∫ u, avoiding k 1 (inputs u) ∂joint R) = ∏ i, missOne k (R i) := by
  have e (P : Law) : (∫ u, 1 - (1-(u:ℝ))/k ∂P.toMeasure) = missOne k P := by
    have hf : Integrable (fun u : UnitInterval => (u:ℝ)) P.toMeasure :=
      continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi : Integrable (fun u : UnitInterval => (1-u.val)/(k:ℝ)) P.toMeasure :=
      ((integrable_const (1:ℝ)).sub hf).div_const _
    rw [integral_sub (integrable_const (1:ℝ)) hi, integral_div, integral_sub (integrable_const (1:ℝ)) hf]
    simp [missOne,wild]
  simp only [avoiding,inputs,List.map_ofFn,List.prod_ofFn,Function.comp_apply,
    Nat.cast_one,one_mul,joint,ProbabilityMeasure.toMeasure_pi]
  rw [integral_fin_nat_prod_eq_prod (fun _ (u : UnitInterval) => 1 - (1-u.val)/(k:ℝ))]
  simp_rw [e]

theorem background_le (hk : 2 ≤ k) (R : ArrayLaw j) (hr : ∀ i, wild (R i) ≤ r) :
    (∫ u, avoiding k 1 (inputs u) ∂joint R) ≤ (1-(1-r)/k)^j := by
  rw [background_product]
  have h (i : Fin j) : 0 ≤ wild (R i) := integral_nonneg fun u => u.property.1
  calc
    _ ≤ ∏ _i : Fin j, (1-(1-r)/k) := by
      apply prod_le_prod₀
      · intro i _
        exact (base_pos hk).le.trans (sub_le_sub_left
          (div_le_div_of_nonneg_right (sub_le_self _ (h i)) (Nat.cast_nonneg _)) _)
      · intro i _
        exact sub_le_sub_left (div_le_div_of_nonneg_right
          (sub_le_sub_left (hr i) _) (Nat.cast_nonneg _)) _
    _ = _ := by simp

def variationFactor (k : ℕ) (L C : ℝ) := L * (6/(k:ℝ)) * ((k:ℝ)-1) * C

theorem one_input (hk : 3 ≤ k) (hf : Continuous f) (hL : 0 ≤ L) (hl : LipTest f L)
    (hg : Gap P Q C) (u : Fin j → UnitInterval) :
    |(∫ v, f (withLetter (by omega : 2 ≤ k) u v) ∂P.toMeasure) -
       ∫ v, f (withLetter (by omega : 2 ≤ k) u v) ∂Q.toMeasure| ≤
       variationFactor k L C * avoiding k 1 (inputs u) := by
  have hk' : 2 ≤ k := by omega
  have hh : (2:ℝ) ≤ k := by exact_mod_cast hk'
  let M := (6/(k:ℝ)) * (((k:ℝ)-1) * avoiding k 1 (inputs u))
  have hm : 0 ≤ M := mul_nonneg (by positivity) (mul_nonneg (by linarith)
    (avoiding_bounds hk' _ (inputs_mem u)).1.le)
  have he : variationFactor k L C * avoiding k 1 (inputs u) = L*M*C := by
    unfold variationFactor M; ring
  rw [he]
  apply hg _ _ (mul_nonneg hL hm) ((withLetter_cont hk' j hf).comp
    (continuous_id.prodMk continuous_const))
  intro v w
  apply (hl _ _).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (letter_lipschitz hk _ (inputs_mem u) v w) hL

def partialTest (hk : 2 ≤ k) (f : UnitInterval → ℝ) (P : Law) (u : Fin j → UnitInterval) :=
  ∫ v, f (withLetter hk u v) ∂P.toMeasure

theorem partial_cont (hk : 2 ≤ k) (hf : Continuous f) (j : ℕ) (P : Law) :
    Continuous (fun u : Fin j → UnitInterval => partialTest hk f P u) := by
  unfold partialTest
  simpa using continuous_parametric_integral_of_continuous
    (μ := P.toMeasure) (f := fun (u : Fin j → UnitInterval) (v : UnitInterval) => f (withLetter hk u v))
    ((withLetter_cont hk j hf).comp (continuous_snd.prodMk continuous_fst)) isCompact_univ

theorem one_background (hk : 3 ≤ k) (hf : Continuous f) (hL : 0 ≤ L) (hl : LipTest f L)
    (hg : Gap P Q C) (hc : 0 ≤ C) (R : ArrayLaw j) (hr : ∀ i, wild (R i) ≤ r) :
    |(∫ u, partialTest (by omega : 2 ≤ k) f P u ∂joint R) -
      ∫ u, partialTest (by omega : 2 ≤ k) f Q u ∂joint R| ≤
      variationFactor k L C * (1-(1-r)/k)^j := by
  have hk' : 2 ≤ k := by omega
  have hh : (2:ℝ) ≤ k := by exact_mod_cast hk'
  have hi (T : Law) : Integrable (fun u => partialTest hk' f T u) (joint R) :=
    (partial_cont hk' hf j T).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu : Continuous (fun u : Fin j → UnitInterval =>
      variationFactor k L C * avoiding k 1 (inputs u)) := by
    simp only [avoiding,inputs,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
    apply continuous_const.mul
    refine continuous_finsetProd
      (f := fun x (u : Fin j → UnitInterval) =>
        1 - ((1 : ℕ) : ℝ) * (1 - (u x : ℝ)) / k)
      (Finset.univ : Finset (Fin j)) ?_
    intro i _
    fun_prop
  have hv : 0 ≤ variationFactor k L C :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) hc
  rw [← integral_sub (hi P) (hi Q)]
  apply abs_integral_le_integral_abs.trans
  refine le_trans (integral_mono ((hi P).sub (hi Q)).abs
    (hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u => one_input hk hf hL hl hg u)) ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (background_le hk' R hr) hv

def change (j : ℕ) (P Q : Law) (n : ℕ) : ArrayLaw j := fun i => if i.val < n then P else Q

theorem replace_all (hk : 3 ≤ k) (hf : Continuous f) (hL : 0 ≤ L) (hl : LipTest f L)
    (hg : Gap P Q C) (hc : 0 ≤ C) (hp : wild P ≤ r) (hq : wild Q ≤ r) (j : ℕ) :
    |outputTest (by omega : 2 ≤ k) (fun _ : Fin (j+1) => P) f -
     outputTest (by omega : 2 ≤ k) (fun _ : Fin (j+1) => Q) f| ≤
       ((j:ℝ)+1) * (variationFactor k L C * (1-(1-r)/k)^j) := by
  have hk' : 2 ≤ k := by omega
  let g (n : ℕ) := outputTest hk' (change (j+1) P Q n) f
  have h (i : Fin (j+1)) :
      |g (i.val+1) - g i.val| ≤ variationFactor k L C * (1-(1-r)/k)^j := by
    have same : dropInput (change (j+1) P Q (i.val+1)) i =
        dropInput (change (j+1) P Q i.val) i := by
      funext l
      have hn := Fin.succAbove_ne i l
      simp only [change,dropInput]
      split_ifs <;> first | rfl | omega
    have hr (l : Fin j) : wild (dropInput (change (j+1) P Q i.val) i l) ≤ r := by
      unfold dropInput change
      split <;> assumption
    have hp' : change (j+1) P Q (i.val+1) i = P := by simp [change]
    have hq' : change (j+1) P Q i.val i = Q := by simp [change]
    unfold g
    rw [message_split hk' _ i hf, message_split hk' (change _ _ _ i.val) i hf,same,hp',hq']
    exact one_background hk hf hL hl hg hc _ hr
  have hsum := (abs_sum_le_sum_abs (fun i : Fin (j+1) => g (i.val+1) - g i.val) univ).trans
    (sum_le_card_nsmul _ _ _ (fun i _ => h i))
  rw [Fin.sum_univ_eq_sum_range (fun l => g (l+1) - g l),sum_range_sub] at hsum
  have hn : change (j+1) P Q (j+1) = fun _ => P := by funext i; simp [change,i.isLt]
  have hz : change (j+1) P Q 0 = fun _ => Q := by funext i; simp [change]
  simpa only [g,hn,hz,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hsum
end Response.ER
