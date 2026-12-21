module

public import CriticalQueryActualLateNativeClosedComponents
public import CriticalQueryTrueResidualForestActualOriginalDensitySource
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Filter
open scoped Topology
noncomputable section

def nativeOriginalRowTail (a : ℝ) (n : ℕ) : ℝ :=
  let R := √(n:ℝ)
  (2+2*R^2)*Real.exp (-(a^2/256)*R^(99/100:ℝ))

theorem native_original_row_tail_tendsto (a : ℝ) (ha : 0<a) :
    Tendsto (nativeOriginalRowTail a) atTop (𝓝 0) := by
  let A := a^2/256
  have hA : 0<A := by unfold A; positivity
  let b := (99/100:ℝ)
  have hb : 0<b := by norm_num [b]
  have hX : Tendsto (fun n : ℕ=>(√(n:ℝ))^b) atTop atTop := by
    simp_rw [native_sqrt_power_to_population]
    exact (tendsto_rpow_atTop (show 0<b/2 by positivity)).comp tendsto_natCast_atTop_atTop
  have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2/b) A hA).comp hX
  have h₀ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 A hA).comp hX
  have hSum := (h₀.const_mul 2).add (h₁.const_mul 2)
  simp only [Function.comp_def,Real.rpow_zero,one_mul,mul_zero,zero_add] at hSum
  convert hSum using 1
  funext n
  unfold nativeOriginalRowTail
  dsimp only
  rw [←Real.rpow_mul (Real.sqrt_nonneg _),show b*(2/b)=2 by field_simp [hb.ne'],Real.rpow_two]
  unfold A b
  ring

theorem native_original_source_energy_small (ε : ℝ) (hε : 0<ε) :
    ∃ a : ℝ, 0<a ∧ a≤1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ B K U : ℝ,
      let R := √(n:ℝ)
      let E := 16*a*R+1400*(1+B+K*(B+1))
      0≤B → B≤R^(1/200:ℝ) → 0≤K → K≤R^(21/50:ℝ) →
      0≤U → U≤R^(301/100:ℝ) →
      0≤E ∧ E≤R ∧
      10^13*(((E+4)/R)^2+nativeOriginalRowTail a n+(B+1)^2/R+U^2/R^7+(1+K)^2/R)≤ε := by
  let a := min (1/100:ℝ) (ε/(10^17))
  have ha : 0<a := lt_min (by norm_num) (by positivity)
  have hA : a≤1/100 := min_le_left _ _
  have hεA : a≤ε/(10^17) := min_le_right _ _
  have hTail := (native_original_row_tail_tendsto a ha).eventually
    (eventually_le_nhds (show (0:ℝ)<a^2 by positivity))
  have h1 := (native_sqrt_negative_power_tendsto (-23/40) (by norm_num)).eventually
    (eventually_le_nhds (show (0:ℝ)<a/11200 by positivity))
  have h2 := (native_sqrt_negative_power_tendsto (-1) (by norm_num)).eventually
    (eventually_le_nhds (show (0:ℝ)<a/8 by positivity))
  have h3 := (native_sqrt_negative_power_tendsto (-99/100) (by norm_num)).eventually
    (eventually_le_nhds (show (0:ℝ)<a^2/4 by positivity))
  have h4 := (native_sqrt_negative_power_tendsto (-49/50) (by norm_num)).eventually
    (eventually_le_nhds (show (0:ℝ)<a^2 by positivity))
  have h5 := (native_sqrt_negative_power_tendsto (-4/25) (by norm_num)).eventually
    (eventually_le_nhds (show (0:ℝ)<a^2/4 by positivity))
  refine ⟨a,ha,hA.trans (by norm_num),?_⟩
  filter_upwards [hTail,h1,h2,h3,h4,h5,eventually_ge_atTop (1:ℕ)] with n ht h1 h2 h3 h4 h5 hn
  intro B K U
  dsimp only
  intro hb hbU hk hkU hu huU
  let R := √(n:ℝ)
  let E := 16*a*R+1400*(1+B+K*(B+1))
  have hR0 : 0<R := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<n by omega))
  have hR1 : 1≤R := by
    simpa only [R,Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ)≤n by exact_mod_cast hn)
  have hB : B+1≤2*R^(1/200:ℝ) := by
    have hh : 1≤R^(1/200:ℝ) := Real.one_le_rpow hR1 (by norm_num)
    linarith only [hbU,hh]
  have hK : 1+K≤2*R^(21/50:ℝ) := by
    have hh : 1≤R^(21/50:ℝ) := Real.one_le_rpow hR1 (by norm_num)
    linarith only [hkU,hh]
  have hBsq : (B+1)^2/R≤4*R^(-99/100:ℝ) := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hB 2) hR0.le).trans_eq ?_
    rw [mul_pow,←Real.rpow_mul_natCast hR0.le]
    simp only [Nat.cast_ofNat]
    have hh : R^((1/200:ℝ)*2)/R=R^(-99/100:ℝ) := by
      rw [show R^((1/200:ℝ)*2)/R=R^((1/200:ℝ)*2)/R^(1:ℝ) by rw [Real.rpow_one],←Real.rpow_sub hR0]
      congr 1
      norm_num
    rw [mul_div_assoc,hh]
    norm_num
  have hKsq : (1+K)^2/R≤4*R^(-4/25:ℝ) := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK 2) hR0.le).trans_eq ?_
    rw [mul_pow,←Real.rpow_mul_natCast hR0.le]
    simp only [Nat.cast_ofNat]
    have hh : R^((21/50:ℝ)*2)/R=R^(-4/25:ℝ) := by
      rw [show R^((21/50:ℝ)*2)/R=R^((21/50:ℝ)*2)/R^(1:ℝ) by rw [Real.rpow_one],←Real.rpow_sub hR0]
      congr 1
      norm_num
    rw [mul_div_assoc,hh]
    norm_num
  have hUsq : U^2/R^7≤R^(-49/50:ℝ) := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu huU 2) (by positivity)).trans_eq ?_
    rw [←Real.rpow_mul_natCast hR0.le]
    simp only [Nat.cast_ofNat,show (301/100:ℝ)*2=301/50 by norm_num]
    rw [show R^(301/50:ℝ)/R^7=R^(301/50:ℝ)/R^(7:ℝ) by norm_cast,←Real.rpow_sub hR0]
    congr 1
    norm_num
  have he : (E+4)/R≤17*a := by
    have hProd := mul_le_mul hB hK (by positivity : 0≤1+K) (by positivity : 0≤2*R^(1/200:ℝ))
    have hh : (2*R^(1/200:ℝ))*(2*R^(21/50:ℝ))=4*R^(17/40:ℝ) := by
      rw [show (2*R^(1/200:ℝ))*(2*R^(21/50:ℝ))=4*(R^(1/200:ℝ)*R^(21/50:ℝ)) by ring,
        ←Real.rpow_add hR0]
      congr 2
      norm_num
    rw [hh] at hProd
    have hProd' : (B+1)*(1+K)/R≤4*R^(-23/40:ℝ) :=
      (div_le_div_of_nonneg_right hProd hR0.le).trans_eq (by
        rw [mul_div_assoc,←Real.rpow_one R,Real.rpow_one R]
        rw [show R^(17/40:ℝ)/R=R^(17/40:ℝ)/R^(1:ℝ) by rw [Real.rpow_one],←Real.rpow_sub hR0]
        congr 2
        norm_num)
    have hID : (E+4)/R=16*a+1400*((B+1)*(1+K)/R)+4*R^(-1:ℝ) := by
      rw [Real.rpow_neg hR0.le,Real.rpow_one]
      unfold E
      field_simp
      ring
    have h1' := mul_le_mul_of_nonneg_left h1 (show (0:ℝ)≤5600 by norm_num)
    have h2' := mul_le_mul_of_nonneg_left h2 (show (0:ℝ)≤4 by norm_num)
    have hp := mul_le_mul_of_nonneg_left hProd' (show (0:ℝ)≤1400 by norm_num)
    change R^(-23/40:ℝ)≤a/11200 at h1
    change R^(-1:ℝ)≤a/8 at h2
    rw [hID]
    linarith only [h1,h2,hp]
  have he0 : 0≤E := by unfold E; positivity
  have heU : E≤R := by
    have hh := (div_le_iff₀ hR0).mp he
    nlinarith only [hh,mul_le_mul_of_nonneg_right hA hR0.le,hR0]
  refine ⟨he0,heU,?_⟩
  have he2 := pow_le_pow_left₀ (by positivity : 0≤(E+4)/R) he 2
  have haa : a^2≤a := by nlinarith only [mul_le_mul_of_nonneg_right (hA.trans (by norm_num : (1/100:ℝ)≤1)) ha.le]
  change 10^13*(((E+4)/R)^2+nativeOriginalRowTail a n+(B+1)^2/R+U^2/R^7+(1+K)^2/R)≤ε
  change R^(-99/100:ℝ)≤a^2/4 at h3
  change R^(-49/50:ℝ)≤a^2 at h4
  change R^(-4/25:ℝ)≤a^2/4 at h5
  nlinarith only [he2,hBsq,hKsq,hUsq,ht,h3,h4,h5,haa,hεA,hε]

#print axioms native_original_source_energy_small
end
end JSP960.CriticalQuery.FixedSample
