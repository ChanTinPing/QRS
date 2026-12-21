module

public import CriticalQueryActualLatePhysicalPerronL2
public import CriticalQueryPerronPrivateRows
@[expose] public section

/-! A fixed-depth adjacency walk recovers a bounded Perron
eigenfunction, even when the one-step L² bound alone would allow
exceptional pointwise spikes. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

theorem native_mean_bound_norm (f : V→ℝ) :
    |hostMean f|≤euclid f/Real.sqrt (Fintype.card V:ℝ) := by
  let N := (Fintype.card V:ℝ)
  let r := Real.sqrt N
  have hN : 0<N := by
    change (0:ℝ)<(Fintype.card V:ℝ)
    exact_mod_cast (show 0<Fintype.card V from Fintype.card_pos)
  have hr : 0<r := Real.sqrt_pos.mpr hN
  have hs : r^2=N := Real.sq_sqrt hN.le
  have hf := host_dot_cauchy f (fun _=>1)
  simp only [hostDot,mul_one,host_euclid_ones] at hf
  rw [hostMean,abs_div,abs_of_pos (show (0:ℝ)<(Fintype.card V:ℝ) from hN)]
  change |∑ v,f v|/N≤euclid f/r
  have he := div_le_div_of_nonneg_right hf hN.le
  change |∑ v,f v|/N≤euclid f*r/N at he
  apply he.trans_eq
  rw [←hs]
  field_simp; ring

omit [Nonempty V] in
theorem native_host_step_power_ones (G : SimpleGraph V) [DecidableRel G.Adj]
    (p Δ : ℝ) (hp : 0≤p) (hΔ : 0≤Δ) (hD : ∀ x,degreeReal G x≤Δ)
    (s : ℕ) (x : V) :
    |(hostStep G p)^[s] (fun _=>1) x|≤(p*Δ)^s := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply',pow_succ,mul_comm ((p*Δ)^s)]
    exact hostStep_sup G p hp _ _ Δ (pow_nonneg (mul_nonneg hp hΔ) _) ih hD x

theorem native_perron_pointwise_from_power
    (G : SimpleGraph V) [DecidableRel G.Adj] (p Λ ω Δ : ℝ) (φ : V→ℝ)
    (hp : 0≤p) (hP : p*Λ=1) (hω : 0≤ω) (hΔ : 0≤Δ)
    (hΛ : ∀ x,hostStep G 1 φ x=Λ*φ x)
    (hM : 0<hostMean φ) (hM1 : hostMean φ≤1)
    (hN : ∑ x,(φ x)^2=(Fintype.card V:ℝ)) (hDeg : ∀ x,degreeReal G x≤Δ)
    (hGap : ∀ f,hostDot f φ=0→euclid (hostStep G p f)≤ω*euclid f)
    (s : ℕ) (x : V) :
    |φ x|≤((p*Δ)^s+2*ω^s*Real.sqrt (Fintype.card V:ℝ))/hostMean φ := by
  let a := hostMean φ
  let f := fun y=>1-a*φ y
  let N := (Fintype.card V:ℝ)
  let A := hostStep G p
  have hEigen (v : V) : A φ v=1*φ v := by
    unfold A
    rw [native_host_step_scale]
    change p*hostStep G 1 φ v=1*φ v
    rw [hΛ,←mul_assoc,hP]
  have hCV : ∑ y,φ y=a*N := by
    unfold a hostMean N
    field_simp
  have hOrth : hostDot f φ=0 := by
    unfold hostDot
    have h (v : V) : f v*φ v=φ v-a*(φ v)^2 := by unfold f; ring
    simp only [h,sum_sub_distrib,←mul_sum,hCV,hN,N,sub_self]
  have hPhiNorm : euclid φ=Real.sqrt N := by unfold euclid; rw [hN]
  have hf : euclid f≤2*Real.sqrt N := by
    have hf' : f=(fun y=>1+(-a)*φ y) := by funext y; unfold f; ring
    rw [hf']
    have hh := host_euclid_triangle (fun _=>(1:ℝ)) (fun y=>(-a)*φ y)
    rw [host_euclid_ones,host_euclid_scale,abs_neg,abs_of_pos hM,hPhiNorm] at hh
    exact hh.trans (by
      have hB := mul_le_mul_of_nonneg_right hM1 (Real.sqrt_nonneg N)
      linarith only [hB])
  have hRep : (fun _ : V=>(1:ℝ))=(fun y=>f y+a*φ y) := by funext y; unfold f; ring
  have hIt : (A^[s]) (fun _=>1) x=(A^[s]) f x+a*φ x := by
    conv_lhs => rw [hRep]
    have h := congrFun (hostIterate_split G p 1 a f φ hEigen s) x
    simpa only [A,one_pow,mul_one] using h
  have hErr := centered_iterates_uniform G p 1 ω φ f hω hEigen hOrth hGap s x
  have hErr' : |(A^[s]) f x|≤2*ω^s*Real.sqrt N := by
    exact hErr.trans ((mul_le_mul_of_nonneg_left hf (pow_nonneg hω _)).trans_eq (by ring))
  have hOne := native_host_step_power_ones G p Δ hp hΔ hDeg s x
  have ha : 0<a := hM
  apply (le_div_iff₀ ha).mpr
  have hh := abs_sub ((A^[s]) (fun _=>1) x) ((A^[s]) f x)
  have hDiff : (A^[s]) (fun _=>1) x-(A^[s]) f x=a*φ x := by linarith only [hIt]
  rw [hDiff,abs_mul,abs_of_pos ha] at hh
  rw [mul_comm]
  exact hh.trans (add_le_add hOne hErr')

#print axioms native_perron_pointwise_from_power
end
end JSP960.CriticalQuery.FixedSample
