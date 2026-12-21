module

public import ZigzagSignedFieldExpansion
public import ZigzagSingleContact
@[expose] public section

/-! First-order expansion of the tilted marginal for an actual retained tag. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

private theorem centeredEdgeFactor_log_identity (x : ℝ) :
    log (2/(1+exp x)) = -x/2-log (centeredEdgeFactor x) := by
  have form : 1+exp x = 2*exp (x/2)*centeredEdgeFactor x := by
    unfold centeredEdgeFactor
    calc
      _ = exp (x/2)*exp (-(x/2)) + exp (x/2)*exp (x/2) := by
        rw [← exp_add,← exp_add,add_neg_cancel,exp_zero,show x/2+x/2=x by ring]
      _ = _ := by ring
  rw [form,log_div (by norm_num) (by unfold centeredEdgeFactor; positivity),
    log_mul (by positivity) (by unfold centeredEdgeFactor; positivity),log_mul (by norm_num) (exp_pos _).ne',log_exp]
  ring

private theorem centeredEdgeFactor_log_le {x : ℝ} (h : |x| ≤ 1) :
    |log (centeredEdgeFactor x)| ≤ 2*x^2 := by
  have e := centeredEdgeFactor_error h
  have x₂ : x^2 ≤ 1 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by norm_num)
  have x₄ : x^4 ≤ x^2 := by nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr x₂)]
  rw [show log (centeredEdgeFactor x) = (log (centeredEdgeFactor x)-x^2/8)+x^2/8 by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ x^2/8)]
  linarith only [e,x₄,sq_nonneg x]

private theorem freeRatio_expansion (S : ER.Edges n) (θ : EdgeField n) {η : ℝ} (hn : 0 ≤ η)
    (small : 3*η*S.card ≤ 1) (field : ∀ e ∈ S, |θ e| ≤ η) :
    |(∏ e ∈ S, 2/(1+exp (θ e))) - (1-(∑ e ∈ S, θ e)/2)| ≤ 11*(η*S.card)^2 := by
  let r := ∏ e ∈ S, 2/(1+exp (θ e))
  let A := ∑ e ∈ S, θ e
  let L := ∑ e ∈ S, log (centeredEdgeFactor (θ e))
  have rp : 0 < r := prod_pos fun e _ => by positivity
  have id : log r = -A/2-L := by
    unfold r A L
    rw [log_prod (fun e _ => by positivity)]
    simp_rw [centeredEdgeFactor_log_identity,sum_sub_distrib]
    congr 1
    rw [div_eq_mul_inv,← sum_neg_distrib,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have Ac : |A| ≤ η*S.card := by
    unfold A
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum field).trans_eq (by simp [mul_comm]))
  have one (e : Fin n × Fin n) (he : e ∈ S) : |θ e| ≤ 1 := by
    have p : (1:ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr ⟨e,he⟩
    linarith only [field e he,small,le_mul_of_one_le_right (show 0 ≤ 3*η by positivity) p]
  have Lc : |L| ≤ 2*(η*S.card)^2 := by
    unfold L
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => 2*η^2) (fun e he =>
      (centeredEdgeFactor_log_le (one e he)).trans (mul_le_mul_of_nonneg_left
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (field e he) 2) (by norm_num)))).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    by_cases empty : S = ∅
    · simp [empty]
    · have p : (1:ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr (Finset.ne_empty_iff_nonempty.mp empty)
      nlinarith only [mul_nonneg (sq_nonneg η) (mul_nonneg (show (0:ℝ) ≤ S.card by positivity) (sub_nonneg.mpr p))]
  have proxy : |log r| ≤ 3*η*S.card := by
    rw [id,sub_eq_add_neg]
    refine (abs_add_le ..).trans ?_
    simp only [neg_div,abs_neg,abs_div,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    have n : 0 ≤ η*S.card := by positivity
    nlinarith only [Ac,Lc,mul_nonneg n (show 0 ≤ 1-3*(η*S.card) by linarith),n]
  have e := Real.exp_bound (n:=2) (proxy.trans small) (by norm_num)
  norm_num [Finset.sum_range_succ] at e
  have base : |r-(1+log r)| ≤ |log r|^2 := by
    refine (le_of_eq ?_).trans (e.trans ?_)
    · rw [exp_log rp]
    · rw [← sq_abs]
      exact mul_le_of_le_one_right (by positivity) (show (3:ℝ)/4 ≤ 1 by norm_num)
  have logerr : |log r+A/2| ≤ 2*(η*S.card)^2 := by
    rw [id,show -A/2-L+A/2 = -L by ring,abs_neg]
    exact Lc
  change |r-(1-A/2)| ≤ _
  rw [show r-(1-A/2) = (r-(1+log r))+(log r+A/2) by ring]
  refine (abs_add_le ..).trans ((add_le_add (base.trans (pow_le_pow_left₀ (abs_nonneg _) proxy 2)) logerr).trans_eq ?_)
  ring

theorem retained_marginal_expansion (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (s : Label n b) (ret : retained R s) (zn : 0 ≤ z s) {η : ℝ}
    (hn : 0 ≤ η) (small : 3*η*b.choose 2 ≤ 1) (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) :
    |taggedMarginal R θ z s - fairTagged z s *
      (1+(inside s.val ∩ R).card-(∑ e ∈ inside s.val, θ e)/2)| ≤
      fairTagged z s*(22*(η*b.choose 2)^2+
        (inside s.val ∩ R).card*(η*(b.choose 2+1))) := by
  let U := inside s.val
  let F := U \ R
  let A := U ∩ R
  let Q := b.choose 2
  let g := fairTagged z s
  have uq : U.card = Q := by unfold U Q; rw [inside_size,(mem_powersetCard.mp s.property).2]
  have r : A.card ≤ 1 := ret
  have eq : taggedMarginal R θ z s = g*(1+(A.card:ℝ))*(∏ e ∈ F, 2/(1+exp (θ e))) := by
    unfold taggedMarginal tiltedAbsence
    rw [field_normaliser_tag_ratio R U θ (inside_subset _)]
    change (z s*∏ e ∈ F, (1+exp (θ e))⁻¹) = g*(1+(A.card:ℝ))*(∏ e ∈ F, 2/(1+exp (θ e)))
    have w : (2:ℝ)^A.card = 1+(A.card:ℝ) := by interval_cases A.card <;> norm_num
    rw [← w]
    have c := card_sdiff_add_card_inter U R
    change F.card+A.card = U.card at c
    unfold g fairTagged
    change (z s*∏ e ∈ F, (1+exp (θ e))⁻¹) = z s/(2:ℝ)^Q*(2:ℝ)^A.card*(∏ e ∈ F, 2/(1+exp (θ e)))
    rw [← uq,← c,pow_add,prod_div_distrib,prod_const]
    rw [prod_inv_distrib]
    field_simp
  have Fcard : F.card ≤ Q := (card_le_card sdiff_subset).trans uq.le
  have hF := freeRatio_expansion F θ hn
    (by exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr Fcard) (by positivity)).trans small)
    (fun e he => field e (inside_subset s.val (mem_sdiff.mp he).1))
  have gn : 0 ≤ g := by unfold g fairTagged; positivity
  have h₁ : |taggedMarginal R θ z s - g*(1+(A.card:ℝ))*(1-(∑ e ∈ F, θ e)/2)| ≤
      g*(22*(η*Q)^2) := by
    rw [eq,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ g*(1+(A.card:ℝ)))]
    have m : (1+(A.card:ℝ)) ≤ 2 := by linarith [show (A.card:ℝ) ≤ 1 by exact_mod_cast r]
    refine (mul_le_mul_of_nonneg_left hF (by positivity)).trans ?_
    have c := pow_le_pow_left₀ (mul_nonneg hn (Nat.cast_nonneg F.card))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr Fcard) hn) 2
    calc
      _ = g*((1+(A.card:ℝ))*(11*(η*F.card)^2)) := by ring
      _ ≤ g*(2*(11*(η*Q)^2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul m (mul_le_mul_of_nonneg_left c (by norm_num)) (by positivity) (by norm_num)) gn
      _ = _ := by ring
  have h₂ : |g*(1+(A.card:ℝ))*(1-(∑ e ∈ F, θ e)/2) -
        g*(1+(A.card:ℝ)-(∑ e ∈ U, θ e)/2)| ≤ g*(A.card*(η*(Q+1))) := by
    have spl := sum_sdiff (f:=θ) (show A ⊆ U from inter_subset_left)
    have ed : U \ A = F := by ext e; simp only [A,F,mem_sdiff,mem_inter]; tauto
    rw [ed] at spl
    rw [← spl,show g*(1+(A.card:ℝ))*(1-(∑ e ∈ F, θ e)/2) -
        g*(1+(A.card:ℝ)-((∑ e ∈ F, θ e)+(∑ e ∈ A, θ e))/2) =
        g*((∑ e ∈ A, θ e)/2-(A.card:ℝ)*(∑ e ∈ F, θ e)/2) by ring]
    rw [abs_mul,abs_of_nonneg gn]
    refine mul_le_mul_of_nonneg_left ((abs_sub_le _ 0 _).trans ?_) gn
    simp only [sub_zero,zero_sub,abs_neg]
    simp only [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) A.card),
      abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    have ab (S : ER.Edges n) (sub : S ⊆ U) : |∑ e ∈ S, θ e| ≤ η*S.card :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e he => field e (inside_subset _ (sub he))).trans_eq (by simp [mul_comm]))
    have f := (ab F sdiff_subset).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr Fcard) hn)
    nlinarith only [ab A inter_subset_left,mul_le_mul_of_nonneg_left f (Nat.cast_nonneg A.card),
      mul_nonneg (Nat.cast_nonneg A.card) hn,mul_nonneg (Nat.cast_nonneg A.card) (mul_nonneg hn (Nat.cast_nonneg Q))]
  change |taggedMarginal R θ z s-g*(1+(A.card:ℝ)-(∑ e ∈ U, θ e)/2)| ≤ _
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

end Response.Zigzag.Replica.FibreRepair
