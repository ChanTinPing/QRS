module

public import CriticalQueryTrueResidualForestActualNativeComponentScalars
public import CriticalQueryTrueResidualForestActualPerronComponents
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable
open scoped Topology Classical
noncomputable section

theorem native_small_exp_power_tendsto (b c v : ℝ) (hb : 0<b) (hc : 0<c) :
    Tendsto (fun n : ℕ=> (√(n:ℝ))^v*Real.exp (-c*(√(n:ℝ))^b)) atTop (𝓝 0) := by
  have hX : Tendsto (fun n : ℕ=>(√(n:ℝ))^b) atTop atTop := by
    simp_rw [native_sqrt_power_to_population]
    exact (tendsto_rpow_atTop (show 0<b/2 by positivity)).comp tendsto_natCast_atTop_atTop
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (v/b) c hc).comp hX
  convert hh using 1
  funext n
  dsimp only [Function.comp_apply]
  rw [←Real.rpow_mul (Real.sqrt_nonneg _),show b*(v/b)=v by field_simp [hb.ne']]

theorem native_true_physical_component_power_bounds (q : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (H : Finset (Fin n)) (s Δ : ℕ) (lam : ℝ) (ψ : H→ℝ),
      let R := √(n:ℝ)
      let m := nativeLateForestComponentCap n
      (n:ℝ)/2≤(H.card:ℝ) → 0<s → s≤H.card → (s:ℝ)≤2*R →
      1≤Δ → (Δ:ℝ)≤3*R → (∀ x,(neighbors G x).card≤Δ) →
      (∀ x,1/2≤ψ x∧ψ x≤2) →
      (∀ x : H,(∑ y : H,forestAdjMatrix G x.val y.val*ψ y)=lam*ψ x) →
      R^(-41/200:ℝ)/128≤1-((s:ℝ)/H.card)*lam →
      (((3*m):ℕ):ℝ)≤R^(21/50:ℝ) ∧
      sliceMean H s (fun S=>if ∃ v∈S,m≤(rootedSampleComponent G S v).card then (1:ℝ) else 0)≤R^(-q) ∧
      sliceMean H s (fun S=>∑ v∈S,((rootedSampleComponent G S v).card:ℝ)^2)≤
        70000000000*R^(323/200:ℝ) := by
  have hTail := (native_small_exp_power_tendsto (1/100) (1/16777216) (q+1) (by norm_num) (by norm_num)).eventually
    (eventually_le_nhds (show (0:ℝ)<1/3 by norm_num))
  have hTail' := (native_small_exp_power_tendsto (1/100) (1/16777216) 3 (by norm_num) (by norm_num)).eventually
    (eventually_le_nhds (show (0:ℝ)<1/9 by norm_num))
  filter_upwards [native_late_forest_component_scalars,hTail,hTail',eventually_ge_atTop (4:ℕ)] with n hM hT hT' hn
  intro G _ H s Δ lam ψ
  dsimp only
  intro hH hs hsH hsU hΔ1 hΔU hΔ hψ hev hm
  let R := √(n:ℝ)
  let m := nativeLateForestComponentCap n
  let δ := R^(-41/200:ℝ)/128
  let X := Real.exp (-(R^(1/100:ℝ)/16777216))
  have hR : 0<R := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hR1 : 1≤R := by
    simpa only [R,Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega))
  have hH2 : 2≤H.card := by
    have hn4 : (4:ℝ)≤n := by exact_mod_cast hn
    have h : (2:ℝ)≤(H.card:ℝ) := by linarith only [hH,hn4]
    exact_mod_cast h
  obtain ⟨hδ,hδ1,h3,hDepl,hExp⟩ := hM
  have hh : ((m*Δ:ℕ):ℝ)≤δ*((H.card:ℝ)-1)/4 := by
    push_cast
    refine (mul_le_mul_of_nonneg_left hΔU (Nat.cast_nonneg m)).trans (hDepl.trans ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hH 1) hδ.le) (by norm_num)
  have hν : ((s:ℝ)/H.card)*lam≤1-δ := by
    change δ≤1-((s:ℝ)/H.card)*lam at hm
    linarith only [hm]
  obtain ⟨hMax,hC⟩ := forest_physical_hole_components_perron G H s m Δ hs hH2 hsH hΔ1 hΔ δ lam hδ hδ1 hh ψ hψ hev hν
  have hExpU : Real.exp (-(δ^2/256*(m:ℝ)))≤X := Real.exp_le_exp.mpr (neg_le_neg hExp)
  change δ≤1 at hδ1
  have hPref : 1+δ/8≤9/8 := by linarith only [hδ1]
  have hE' : (1+δ/8)*Real.exp (-(δ^2/256*(m:ℝ)))≤(9/8:ℝ)*X :=
    mul_le_mul hPref hExpU (Real.exp_nonneg _) (by norm_num)
  change R^(q+1)*Real.exp (-(1/16777216:ℝ)*R^(1/100:ℝ))≤1/3 at hT
  change R^(3:ℝ)*Real.exp (-(1/16777216:ℝ)*R^(1/100:ℝ))≤1/9 at hT'
  have hXeq : Real.exp (-(1/16777216:ℝ)*R^(1/100:ℝ))=X := by unfold X; congr 1; ring
  rw [hXeq,Real.rpow_add hR,Real.rpow_one] at hT
  rw [hXeq,show R^(3:ℝ)=R^3 by norm_cast] at hT'
  refine ⟨h3,?_,?_⟩
  · refine le_trans (b:=(s:ℝ)*(1+δ/8)*Real.exp (-(δ^2/256*(m:ℝ)))) ?_ ?_
    · convert hMax using 1
      congr 1
      funext S
      by_cases hh : ∃ v∈S, m≤(rootedSampleComponent G S v).card
      · exact (ite_eq_left hh).trans (ite_eq_left hh).symm
      · exact (ite_eq_right hh).trans (ite_eq_right hh).symm
    have hS : (s:ℝ)*(1+δ/8)*Real.exp (-(δ^2/256*(m:ℝ)))≤3*R*X := by
      rw [mul_assoc]
      refine (mul_le_mul hsU hE' (by positivity) (by positivity)).trans ?_
      have hc := mul_nonneg hR.le (Real.exp_nonneg (-(R^(1/100:ℝ)/16777216)))
      change 0≤R*X at hc
      nlinarith only [hc]
    apply hS.trans
    rw [Real.rpow_neg hR.le,←one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hR _)).mpr
    nlinarith only [hT]
  · apply hC.trans
    have hC₁ : (s:ℝ)^2*((1+δ/8)*Real.exp (-(δ^2/256*(m:ℝ))))≤(2*R)^2*((9/8:ℝ)*X) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hsU 2) hE' (by positivity) (sq_nonneg _)
    have hC₂ := mul_le_mul hsU (add_le_add_right hC₁ (16384/δ^3)) (by positivity) (by positivity)
    apply hC₂.trans
    have he1 : 2*R*(16384/δ^3)=68719476736*R^(323/200:ℝ) := by
      unfold δ
      rw [div_pow,←Real.rpow_mul_natCast hR.le]
      have hs' : (-41/200:ℝ)*((3:ℕ):ℝ)=-(123/200) := by norm_num
      rw [hs',Real.rpow_neg hR.le]
      have hh : R*R^(123/200:ℝ)=R^(323/200:ℝ) := by
        rw [show R*R^(123/200:ℝ)=R^(1:ℝ)*R^(123/200:ℝ) by rw [Real.rpow_one],←Real.rpow_add hR]
        congr 1
        norm_num
      rw [show 2*R*(16384/((R^(123/200:ℝ))⁻¹/128^3))=
        68719476736*(R*R^(123/200:ℝ)) by field_simp; ring,hh]
    have hB : 1≤R^(323/200:ℝ) := Real.one_le_rpow hR1 (by norm_num)
    calc
      _ = (2*R*(16384/δ^3))+9*(R^3*X) := by ring
      _ ≤ _ := by rw [he1]; linarith only [hB,hT']

#print axioms native_true_physical_component_power_bounds
end
end JSP960.CriticalQuery.FixedSample
