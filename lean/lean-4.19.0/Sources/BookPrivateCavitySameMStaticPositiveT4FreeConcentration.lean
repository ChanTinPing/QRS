module

public import BookPrivateCavitySameMStaticPositiveT4FreeM2
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CriticalQuery.FixedSample JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw Reservoir
open scoped BigOperators Topology Classical
noncomputable section

theorem t4_freeB_square : t4FreeB^2=(1/2:ℝ) := by
  unfold t4FreeB
  rw [inv_pow,Real.sq_sqrt (by norm_num),one_div]

theorem t4_book_M2_tendsto (r : ℕ) (hr : 1≤r) (hr3 : r≤3) :
    Tendsto (t4FreeBookM2 r) atTop (𝓝 0) := by
  classical
  let U := Bool⊕Fin r
  let : Fintype (@ExactPositiveOverlapChart U U) := Fintype.ofFinite _
  let C : ℝ := Fintype.card (@ExactPositiveOverlapChart U U)
  have hB : (t4FreeB^(2*r))^2≤1 := by
    have h0 : 0≤t4FreeB := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have h1 : t4FreeB≤1 := (sq_le_sq₀ h0 (by norm_num)).mp (by rw [t4_freeB_square]; norm_num)
    exact pow_le_one₀ (pow_nonneg h0 _) (pow_le_one₀ h0 h1)
  have h1 : Tendsto (fun n : ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h2 : Tendsto (fun n : ℕ=>(n:ℝ)^(-1/2:ℝ)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (show (0:ℝ)<1/2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Function.comp_apply,neg_div] using! hh
  have hRest : Tendsto (fun n : ℕ=>(2*(Fintype.card U:ℝ)^2)/(n:ℝ)+C*2*(n:ℝ)^(-1/2:ℝ))
        atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using
      (h1.const_mul (2*(Fintype.card U:ℝ)^2)).add (h2.const_mul (C*2))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let eta := min 1 (ε/12)
  have hEta : 0<eta := lt_min (by norm_num) (by positivity)
  have hEta1 : eta≤1 := min_le_left _ _
  have hEtaε : eta≤ε/12 := min_le_right _ _
  filter_upwards [t4_free_book_M2_bound r hr hr3 eta hEta hEta1,
    hRest.eventually (Iio_mem_nhds (show (0:ℝ)<ε/2 by positivity))] with n hN hR
  have hNon : 0≤t4FreeBookM2 r n := by
    unfold t4FreeBookM2 finiteWeightedMean
    exact sum_nonneg fun a _=>mul_nonneg (fullWeight_nonneg _ _) (sq_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hNon]
  change 2*(Fintype.card U:ℝ)^2/(n:ℝ)+C*2*(n:ℝ)^(-1/2:ℝ)<ε/2 at hR
  have hh := mul_le_mul_of_nonneg_right hB
    (show 0≤3*eta+2*(Fintype.card U:ℝ)^2/(n:ℝ) by positivity)
  change t4FreeBookM2 r n ≤ (t4FreeB^(2*r))^2*(3*eta+2*(Fintype.card U:ℝ)^2/(n:ℝ))+
    C*2*(n:ℝ)^(-1/2:ℝ) at hN
  apply hN.trans_lt
  refine (add_le_add_left hh _).trans_lt ?_
  rw [one_mul,add_assoc]
  exact (add_lt_add_of_le_of_lt (show 3*eta≤ε/4 by linarith only [hEtaε]) hR).trans
    (by linarith only [hε])

def t4BookRough (r n : ℕ) (a : ActualRank (physicalCompleteOffers n)) : Bool :=
  decide ((1/2000:ℝ)≤|t4BookTotal (t4FinAdj n a) r/(n:ℝ)^2-t4FreeB^(2*r)|)

theorem t4_book_rough_mass_zero (r : ℕ) (hr : 1≤r) (hr3 : r≤3) :
    Tendsto (fun n=>weightedTest (fullWeight (t4RankN n)) (t4BookRough r n)) atTop (𝓝 0) := by
  classical
  have hUp : Tendsto (fun n=>4000000*t4FreeBookM2 r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (t4_book_M2_tendsto r hr hr3).const_mul (4000000:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
  · exact Eventually.of_forall fun n=>by
      unfold weightedTest
      exact sum_nonneg (fun a _=>by split; exact fullWeight_nonneg _ _; exact le_rfl)
  · exact Eventually.of_forall fun n=>by
      unfold weightedTest t4FreeBookM2 finiteWeightedMean
      rw [mul_sum]
      apply sum_le_sum
      intro a _
      let t := t4BookTotal (t4FinAdj n a) r/(n:ℝ)^2-t4FreeB^(2*r)
      by_cases hh : (1/2000:ℝ)≤|t|
      · have hE : t4BookRough r n a=true := decide_eq_true hh
        rw [ite_eq_left (show t4BookRough r n a=true from hE)]
        have hD := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2000) hh (2:ℕ)
        rw [sq_abs] at hD
        have hT := mul_le_mul_of_nonneg_left hD (fullWeight_nonneg (t4RankN n) a)
        norm_num at hT
        change fullWeight (t4RankN n) a ≤ 4000000*(fullWeight (t4RankN n) a * t^2)
        calc
          _ = 4000000*(fullWeight (t4RankN n) a*(1/4000000:ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hT (by norm_num)
      · have hE : t4BookRough r n a=false := decide_eq_false hh
        rw [ite_eq_right (show ¬t4BookRough r n a=true by simp [hE])]
        have hW := fullWeight_nonneg (t4RankN n) a
        positivity
end
end JSP960.BookPrivateCavity.SameM
