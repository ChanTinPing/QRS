module

public import CriticalQueryActualLatePhysicalPerronRate
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

omit [DecidableEq V] [Nonempty V] in
theorem host_euclid_ones : euclid (fun _ : V=>1)=Real.sqrt (Fintype.card V:ℝ) := by
  simp [euclid]

omit [DecidableEq V] [Nonempty V] in
theorem native_host_step_scale (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (f : V→ℝ) : hostStep G p f=(fun x=>p*hostStep G 1 f x) := by
  funext x
  simp [hostStep]

omit [DecidableEq V] in
/-- Contract the subspace perpendicular to the *adjacency* Perron
vector, using only the centered operator gate. -/
theorem native_host_perron_orthogonal_contraction (G : SimpleGraph V) [DecidableRel G.Adj]
    {Λ L : ℝ} {φ : V→ℝ} (hφ : hostMean φ=1)
    (hEq : ∀ v,hostStep G 1 φ v=Λ*φ v)
    (hΛ : forestActualMeanDegree univ G≤Λ) (hD : 0<forestActualMeanDegree univ G)
    (hL : 0≤L) (hSpec : forestSpectralOpOK univ G (L^2)) (hSmall : L≤forestActualMeanDegree univ G/2)
    (p : ℝ) (hp : 0≤p) (f : V→ℝ) (hf : hostDot f φ=0) :
    euclid (hostStep G p f)≤p*(3*L)*euclid f := by
  let d := forestActualMeanDegree (univ : Finset V) G
  let e := fun v=>φ v-1
  let S := fun v=>degreeReal G v-d
  let N := (Fintype.card V:ℝ)
  let root := Real.sqrt N
  have hN : 0<N := by
    change (0:ℝ)<(Fintype.card V:ℝ)
    exact_mod_cast (show 0<Fintype.card V from Fintype.card_pos)
  have hr : 0<root := Real.sqrt_pos.mpr hN
  have hrs : root^2=N := Real.sq_sqrt hN.le
  have hΛL : 0<Λ-L := by change L≤d/2 at hSmall; change 0<d at hD; change d≤Λ at hΛ; linarith
  have hV := native_host_perron_deviation_of_degree G Λ L φ hφ hEq hΛ hL hSpec (by linarith)
  have hEs : euclid S≤L*root := by
    have h0 := native_host_error_operator_norm G hL hSpec (fun _=>1)
    rw [host_euclid_ones] at h0
    rw [funext (host_error_operator_constant_profile G)] at h0
    exact h0
  have hE : euclid e≤(L*root)/(Λ-L) :=
    hV.1.trans (div_le_div_of_nonneg_right hEs hΛL.le)
  have hfS : (∑ x,f x)=-hostDot f e := by
    have he (x : V) : f x*φ x=f x+f x*e x := by unfold e; ring
    unfold hostDot at hf ⊢
    simp only [he,sum_add_distrib] at hf
    linarith only [hf]
  have hfs : |∑ x,f x|≤euclid f*(L*root)/(Λ-L) := by
    rw [hfS,abs_neg]
    have hh := (host_dot_cauchy f e).trans (mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _))
    simpa only [mul_div_assoc] using hh
  have hcon : euclid (fun _ : V=>d*hostMean f)≤2*L*euclid f := by
    have hcalc : euclid (fun _ : V=>d*hostMean f)=d*(|∑ x,f x|/root) := by
      rw [show (fun _ : V=>d*hostMean f)=(fun _ : V=>(d*hostMean f)*(1:ℝ)) from by funext x; rw [mul_one]]
      rw [host_euclid_scale,host_euclid_ones]
      change |d*hostMean f| * root=_
      rw [abs_mul,abs_of_pos hD]
      unfold hostMean
      rw [abs_div,abs_of_pos (show (0:ℝ)<(Fintype.card V:ℝ) from hN)]
      change d*(|∑ x,f x|/N)*root=d*(|∑ x,f x|/root)
      rw [←hrs]
      field_simp; ring
    rw [hcalc]
    have hM : d*L/(Λ-L)≤2*L := by
      apply (div_le_iff₀ hΛL).mpr
      have hA : d≤2*(Λ-L) := by change L≤d/2 at hSmall; change d≤Λ at hΛ; linarith
      nlinarith only [mul_le_mul_of_nonneg_right hA hL]
    have hF := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfs hr.le) hD.le
    have he : d*(euclid f*(L*root)/(Λ-L)/root)=d*L/(Λ-L)*euclid f := by field_simp; ring
    rw [he] at hF
    exact hF.trans (mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _))
  have hSplit : hostStep G 1 f = (fun x=>nativeHostErrorOperator G f x+d*hostMean f) := by
    funext x
    rw [native_host_error_subtract]
    change _=_-d*hostMean f+d*hostMean f
    ring
  have hA := host_euclid_triangle (nativeHostErrorOperator G f) (fun _=>d*hostMean f)
  rw [←hSplit] at hA
  have hE' := native_host_error_operator_norm G hL hSpec f
  have h3 : euclid (hostStep G 1 f)≤3*L*euclid f := by linarith only [hA,hE',hcon]
  rw [native_host_step_scale,host_euclid_scale,abs_of_nonneg hp]
  nlinarith only [mul_le_mul_of_nonneg_left h3 hp]

#print axioms native_host_perron_orthogonal_contraction
end
end JSP960.CriticalQuery.FixedSample
