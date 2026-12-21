module

public import CriticalQueryTrueResidualActualResidualDegreeRMS
public import CriticalQueryTrueResidualForestDegreePower
public import CriticalQueryTrueResidualForestDegreeTilt
public import CriticalQueryTrueResidualForestDegreeNorm
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X : Type*}

/-- Common weak sup and strong RMS enter the normalized forest degree powers
at different places. The mean pays the variance because the stationary
degree-size-bias cancels the otherwise linear term. -/
theorem forest_physical_degree_power_budgets (H : Finset X) (A : X→X→ℝ)
    (D σ v : ℝ) (b : ℕ) (hD : 0<D) (hN : 0<(H.card:ℝ)) (hσ : 0≤σ) (hv : 0≤v)
    (hav : ∑ x∈H,forestHostDegree H A x=(H.card:ℝ)*D)
    (hLow : ∀ x∈H,0≤forestHostDegree H A x)
    (hCap : ∀ x∈H,forestHostDegree H A x≤2*D)
    (hSup : ∀ x∈H,|forestHostDegree H A x/D-1|≤σ)
    (hRMS : (∑ x∈H,(forestHostDegree H A x/D-1)^2)/(H.card:ℝ)≤v) :
    let π := forestHostStationary H A
    let r := fun x=>forestHostDegree H A x/D
    let T := (b:ℝ)*σ
    ∀ k≤b,
      (∀ x∈H,|r x^k-1|≤T+Real.exp T*T^2) ∧
      forestL2 H π (fun x=>r x^k-1)≤(1+Real.exp T*T)*(b:ℝ)*√(2*v) ∧
      |forestExpect H π (fun x=>r x^k-1)|≤(b:ℝ)*v+2*Real.exp T*(b:ℝ)^2*v := by
  dsimp only
  let π := forestHostStationary H A
  let r := fun x=>forestHostDegree H A x/D
  let T := (b:ℝ)*σ
  have hTp : 0≤T := by unfold T; positivity
  have hz : 0<∑ x∈H,forestHostDegree H A x := by rw [hav]; positivity
  have hπ : ∀ x∈H,0≤π x := fun x hx=>div_nonneg (hLow x hx) hz.le
  have hπ1 : ∑ x∈H,π x=1 := forest_host_stationary_sum H A hz.ne'
  have hSq := forest_stationary_degree_l2 H A D 2 hD hN hav hCap
  have hV : forestL2 H π (fun x=>r x-1)≤√(2*v) :=
    Real.sqrt_le_sqrt (hSq.trans (mul_le_mul_of_nonneg_left hRMS (by norm_num)))
  have hFr := forest_stationary_degree_excess H A D hD.ne' hN.ne' hav
  have hFabs : |forestExpect H π (fun x=>r x-1)|≤v := by
    rw [hFr,abs_of_nonneg (by positivity)]
    exact hRMS
  intro k hk
  have hkR : (k:ℝ)≤b := by exact_mod_cast hk
  have hSize (x : X) (hx : x∈H) : (k:ℝ)*|r x-1|≤T :=
    (mul_le_mul_of_nonneg_left (hSup x hx) (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hkR hσ)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have hh := forest_degree_product_remainder (range k) (fun _ : ℕ=>r x-1) (0:ℝ)
    simp only [zero_add,add_zero,one_mul,add_sub_cancel,prod_const,card_range,sum_const,nsmul_eq_mul,abs_zero,sub_zero] at hh
    have hh' : |r x^k-1-(k:ℝ)*(r x-1)|≤Real.exp T*T^2 := by
      refine hh.trans (mul_le_mul (Real.exp_le_exp.mpr (hSize x hx)) ?_ (sq_nonneg _) (Real.exp_nonneg _))
      exact pow_le_pow_left₀ (by positivity) (hSize x hx) 2
    rw [show r x^k-1=(r x^k-1-(k:ℝ)*(r x-1))+(k:ℝ)*(r x-1) by ring]
    refine (abs_add_le _ _).trans ?_
    have ha : |(k:ℝ)*(r x-1)|=(k:ℝ)*|r x-1| := by
      rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤(k:ℝ) from Nat.cast_nonneg k)]
    rw [ha]
    change _≤T+Real.exp T*T^2
    linarith only [hh',hSize x hx]
  · have he := forest_degree_power_l2 H π r k T hTp hπ hSize
    refine he.trans ?_
    have hm := mul_le_mul hkR hV (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)
  · have he := forest_degree_power_mean H π r k T hπ hπ1 hSize
    have hb : forestExpect H π (fun x=>r x^k-1)=forestExpect H π (fun x=>r x^k)-1 := by
      unfold forestExpect
      simp only [mul_sub,mul_one,sum_sub_distrib,hπ1]
    rw [hb,show forestExpect H π (fun x=>r x^k)-1=
      (forestExpect H π (fun x=>r x^k)-1-(k:ℝ)*forestExpect H π (fun x=>r x-1))+
      (k:ℝ)*forestExpect H π (fun x=>r x-1) by ring]
    refine (abs_add_le _ _).trans ?_
    have ha : |(k:ℝ)*forestExpect H π (fun x=>r x-1)|=
        (k:ℝ)*|forestExpect H π (fun x=>r x-1)| := by
      rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤(k:ℝ) from Nat.cast_nonneg k)]
    rw [ha]
    have hP := mul_le_mul hkR hV (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    have hP2 := pow_le_pow_left₀ (by unfold forestL2; positivity :
        0≤(k:ℝ)*forestL2 H π (fun x=>r x-1)) hP 2
    rw [mul_pow (b:ℝ),Real.sq_sqrt (by positivity)] at hP2
    refine (add_le_add (he.trans (mul_le_mul_of_nonneg_left hP2 (Real.exp_nonneg _)))
      (mul_le_mul hkR hFabs (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq ?_
    ring

end
end JSP960.CriticalQuery.FixedSample

