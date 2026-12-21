module

public import Response.SATModel.Duo
@[expose] public section

/-!
A positive single-level trial forces positive violation density. All
inequalities before `positive_density` are finite. Tempering q is fixed in
(0,1) and the number of terms K need not depend on the graph size.
-/
noncomputable section
namespace Response.SATModel.Upper
open Finset Filter Real
open scoped BigOperators Topology
open ER (Law)

variable {n m : ℕ} {q α : ℝ} {P : Law}

def sample (q : ℝ) (K : ℕ) (P : Law) (n m : ℕ) :=
  ∑ j ∈ range K, coeff q j * joint P (j+1) n m

def partialPrice (q : ℝ) (K : ℕ) (P : Law) (α : ℝ) :=
  ∑ j ∈ range K, coeff q j * miss (3*α/2) P (j+1)^2

def vertexPrice (d : ℝ) (P : Law) :=
  ∑' j : ℕ, miss d P (j+1)^2 / (j+1)

def trial (α : ℝ) (P : Law) := vertexPrice (3*α/2) P - 2*α*edgePrice P

theorem rolled_price [NeZero n] (hq : q ∈ Set.Ioo (0:ℝ) 1) (P : Law) (K m : ℕ) :
    roll P (3*m) (pressure q 0) (clear (Lit n)) ≤ -n * sample q K P n m := by
  let f := fun (i : Fin n) (j : ℕ) (A : Priors n) => coeff q j * conflict A i ^ (j+1)
  let g := fun i (A : Priors n) => ∑ j ∈ range K, f i j A
  have hf (i : Fin n) (j : ℕ) : Continuous (f i j) := by unfold f conflict; fun_prop
  have hg (i : Fin n) : Continuous (g i) :=
    continuous_finsetSum _ fun j _ => hf i j
  have hle (A : Priors n) : pressure q 0 A ≤ -1 * ∑ i, g i A := by
    rw [pressure_blank hq,neg_one_mul]
    refine neg_le_neg (sum_le_sum fun i _ => ?_)
    exact (coeff_sum hq (conflict_mem A i)).summable.sum_le_tsum _
      (fun j _ => mul_nonneg (coeff_nn hq.1.le _) (pow_nonneg (conflict_mem A i).1 _)) |>.trans_eq
      (coeff_sum hq (conflict_mem A i)).tsum_eq
  have hc : Continuous (fun A : Priors n => ∑ i : Fin n, g i A) :=
    continuous_finsetSum Finset.univ fun i _ => hg i
  have hs := roll_mono P (3*m) (pressure_cont hq (0 : Cost n))
    (show Continuous (fun A : Priors n => -1*∑ i, g i A) from
      continuous_const.mul hc) hle (clear _)
  rw [roll_mul,roll_sum _ _ _ hg] at hs
  have h (i : Fin n) : roll P (3*m) (g i) (clear _) = sample q K P n m := by
    unfold g
    rw [roll_sum _ _ _ (hf i)]
    apply sum_congr rfl
    intro j _
    unfold f
    rw [roll_mul,joint_roll]
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  linarith only [hs]

theorem finite_price (hn : 0 < n) (hP : SAT.Regular P) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (K m : ℕ) :
    n * sample q K P n m - 2*m*edgePrice P ≤
      thinning (3*m) (fixedMean n) 0 * (-log (1-q)) := by
  let : NeZero n := ⟨hn.ne'⟩
  have h := (pressure_walk hP hq (3*m) (0 : Cost n) (clear _))
  rw [(real_endpoint (q := q) hn m).1,Nat.cast_mul,Nat.cast_ofNat] at h
  linarith only [h,rolled_price (n := n) hq P K m]

theorem sample_limit (hα : 0 ≤ α) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 α)) (q : ℝ) (K : ℕ) (P : Law) :
    Tendsto (fun n => sample q K P n (m n)) atTop (𝓝 (partialPrice q K P α)) :=
  tendsto_finsetSum _ fun j _ => (joint_limit hα hm P (j+1)).const_mul _

theorem price_witness (h : 0 < trial α P) (hα : 0 ≤ α) :
    ∃ (K : ℕ) (q : ℝ), q ∈ Set.Ioo (0:ℝ) 1 ∧ 2*α*edgePrice P < partialPrice q K P α := by
  have hc : 0 ≤ 2*α*edgePrice P := by
    have he : 0 ≤ edgePrice P := tsum_nonneg (fun j =>
      div_nonneg (pow_nonneg (moment_mem P _).1 3) (by positivity))
    positivity
  have hl : 2*α*edgePrice P < vertexPrice (3*α/2) P := sub_pos.mp h
  have hs : Summable (fun j : ℕ => miss (3*α/2) P (j+1)^2 / (j+1)) := by
    by_contra h'
    rw [vertexPrice,tsum_eq_zero_of_not_summable h'] at hl
    exact hl.not_ge hc
  have hk : ∃ K, 2*α*edgePrice P < partialPrice 1 K P α := by
    obtain ⟨K,hK⟩ := (hs.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds hl)).exists
    refine ⟨K,?_⟩
    simp only [partialPrice,coeff,one_pow,one_div,inv_mul_eq_div]
    exact hK
  obtain ⟨K,hK⟩ := hk
  have hq : Continuous fun q => partialPrice q K P α := by
    unfold partialPrice coeff
    fun_prop
  have hh : ∀ᶠ q in 𝓝[<] (1:ℝ), q ∈ Set.Ioo (0:ℝ) 1 ∧
      2*α*edgePrice P < partialPrice q K P α := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ),
      (hq.continuousWithinAt (s := Set.Iio 1)).eventually (lt_mem_nhds hK)] with q h1 h2
    exact ⟨h1,h2⟩
  exact ⟨K,hh.exists⟩

theorem positive_density (hα : 0 ≤ α) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 α))
    (hP : SAT.Regular P) (h : 0 < trial α P) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c*n ≤ fixedMean n (m n) := by
  obtain ⟨K,q,hq,hgain⟩ := price_witness h hα
  let t := -log (1-q)
  have ht : 0 < t := neg_pos.mpr (log_neg (sub_pos.mpr hq.2) (sub_lt_self 1 hq.1))
  let gap := (partialPrice q K P α - 2*α*edgePrice P) / t
  have hgap : 0 < gap := div_pos (sub_pos.mpr hgain) ht
  have h1 : Tendsto
      (fun n => (sample q K P n (m n) - 2*((m n:ℝ)/n)*edgePrice P)/t)
      atTop (𝓝 gap) :=
    ((sample_limit hα hm q K P).sub ((hm.const_mul 2).mul_const _)).div_const _
  have h2 : Tendsto (fun n => √(2*((m n:ℝ)/n)/3/n)) atTop (𝓝 0) := by
    have h' := ((hm.const_mul 2).div_const 3).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using h'.sqrt
  refine ⟨gap/2,half_pos hgap,?_⟩
  have h0 : gap/2 < gap-0 := by linarith
  filter_upwards [eventually_gt_atTop 0,(h1.sub h2).eventually (lt_mem_nhds h0)] with n hn hb
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu : (sample q K P n (m n) - 2*((m n:ℝ)/n)*edgePrice P)/t ≤
      thinning (3*m n) (fixedMean n) 0 / n := by
    rw [div_le_div_iff₀ ht hp]
    have hh := finite_price hn hP hq K (m n)
    rw [sub_mul,mul_right_comm (2*((m n:ℝ)/n)),mul_assoc 2,div_mul_cancel₀ _ hp.ne']
    unfold t
    linarith only [hh]
  have hd : thinning (3*m n) (fixedMean n) 0/n - fixedMean n (m n)/n ≤
      √(2*((m n:ℝ)/n)/3/n) := by
    apply le_sqrt_of_sq_le
    rw [← sub_div, div_pow]
    refine (div_le_div_of_nonneg_right (real_endpoint (q := q) hn (m n)).2
      (sq_nonneg _)).trans_eq ?_
    ring
  apply (le_div_iff₀ hp).mp
  linarith only [hb,hu,hd]

#print axioms finite_price
#print axioms positive_density

end Response.SATModel.Upper
