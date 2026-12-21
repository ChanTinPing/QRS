module

public import CriticalQueryActualLatePhysicalPerronGap
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

theorem native_perron_mean_one_to_norm (f : V→ℝ) (hf : hostMean f=1) :
    let e := fun x=>f x-1
    let N := (Fintype.card V:ℝ)
    let a := Real.sqrt N/euclid f
    let g := fun x=>a*f x
    0<a ∧ a≤1 ∧ hostMean g=a ∧
      (∑ x,(g x)^2)=N ∧
      euclid (fun x=>g x-1)≤2*euclid e := by
  dsimp only
  let N := (Fintype.card V:ℝ)
  let root := Real.sqrt N
  let a := root/euclid f
  let g := fun x=>a*f x
  let e := fun x=>f x-1
  have hN : 0<N := by
    change (0:ℝ)<(Fintype.card V:ℝ)
    exact_mod_cast (show 0<Fintype.card V from Fintype.card_pos)
  have hr : 0<root := Real.sqrt_pos.mpr hN
  have hs : ∑ x,f x=N := by
    unfold hostMean at hf
    exact (div_eq_iff (ne_of_gt hN)).mp hf |>.trans (one_mul N)
  have hS : (euclid f)^2=N+(euclid e)^2 := by
    unfold euclid
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    have h (x : V) : (e x)^2=(f x)^2-2*f x+1 := by unfold e; ring
    simp only [h,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,hs,mul_one]
    ring
  have hR : root≤euclid f := by
    apply (sq_le_sq₀ hr.le (Real.sqrt_nonneg _)).mp
    change root^2≤(euclid f)^2
    rw [hS,Real.sq_sqrt hN.le]
    linarith only [sq_nonneg (euclid e)]
  have hF : 0<euclid f := hr.trans_le hR
  have ha : 0<a := div_pos hr hF
  have ha1 : a≤1 := (div_le_one hF).mpr hR
  have heq : a*euclid f=root := div_mul_cancel₀ _ hF.ne'
  have hW : euclid g=root := by
    unfold g
    rw [host_euclid_scale,abs_of_pos ha,heq]
  change 0<a ∧ a≤1 ∧ hostMean g=a ∧ (∑ x,(g x)^2)=N ∧ euclid (fun x=>g x-1)≤2*euclid e
  refine ⟨ha,ha1,?_ ,?_,?_⟩
  · unfold g
    rw [host_mean_scale,hf,mul_one]
  · have h : (euclid g)^2=∑ x,(g x)^2 := Real.sq_sqrt (by positivity)
    rw [←h,hW,Real.sq_sqrt hN.le]
  · have hDist : euclid f-root≤euclid e := by
      have he : (fun x=>e x+(1:ℝ))=f := by funext x; unfold e; ring
      have h := host_euclid_triangle e (fun _=>1)
      rw [he,host_euclid_ones] at h
      linarith only [h]
    have hg : (fun x=>g x-1)=(fun x=>e x+(a-1)*f x) := by funext x; unfold e g; ring
    rw [hg]
    have hh := host_euclid_triangle e (fun x=>(a-1)*f x)
    rw [host_euclid_scale,abs_of_nonpos (sub_nonpos.mpr ha1)] at hh
    change euclid (fun x=>e x+(a-1)*f x)≤_
    linarith only [hh,heq,hDist]

theorem native_perron_normed_physical_exists [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} (hL : 0≤L)
    (hSpec : forestSpectralOpOK univ G (L^2)) (hSmall : L<forestActualMeanDegree univ G) :
    ∃ Λ : ℝ, ∃ φ : V→ℝ,
      (∑ x,(φ x)^2)=(Fintype.card V:ℝ) ∧
      0<hostMean φ ∧ hostMean φ≤1 ∧
      forestActualMeanDegree univ G≤Λ ∧
      (∀ v,hostStep G 1 φ v=Λ*φ v) ∧
      euclid (fun x=>φ x-1)≤2*euclid (fun x=>degreeReal G x-forestActualMeanDegree univ G)/(Λ-L) ∧
      Λ-forestActualMeanDegree univ G≤
        (euclid (fun x=>degreeReal G x-forestActualMeanDegree univ G))^2/((Fintype.card V:ℝ)*(Λ-L)) ∧
      (∀ p≥0,∀ f,hostDot f φ=0 → L≤forestActualMeanDegree univ G/2 →
        euclid (hostStep G p f)≤p*(3*L)*euclid f) := by
  obtain ⟨Λ,e,he,hΛ,hEq⟩ := native_host_perron_normalized G hL hSpec hSmall
  have hRate := native_host_perron_deviation_of_degree G Λ L e he hEq hΛ hL hSpec hSmall
  let a := Real.sqrt (Fintype.card V:ℝ)/euclid e
  let φ := fun x=>a*e x
  obtain ⟨ha,ha1,hφmean,hφnorm,hDist⟩ := native_perron_mean_one_to_norm e he
  have hEigen : ∀ x,hostStep G 1 φ x=Λ*φ x := by
    intro x
    have hh := hEq x
    unfold φ hostStep at *
    simp only [one_mul,←mul_sum]
    rw [show (∑ z∈neighbors G x,e z)=Λ*e x from by simpa only [one_mul] using hh]
    ring
  refine ⟨Λ,φ,hφnorm,hφmean.symm ▸ ha,hφmean.symm ▸ ha1,hΛ,hEigen,?_,hRate.2.2,?_⟩
  · apply hDist.trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hRate.1 (by norm_num)
  · intro p hp f hOrth hThin
    have hF : hostDot f e=0 := by
      have hh : hostDot f φ=a*hostDot f e := by
        unfold hostDot φ
        rw [mul_sum]
        exact sum_congr rfl (fun _ _=>by ring)
      rw [hh,mul_eq_zero] at hOrth
      exact hOrth.resolve_left ha.ne'
    exact native_host_perron_orthogonal_contraction G he hEq hΛ
      (hL.trans_lt hSmall) hL hSpec hThin p hp f hF

#print axioms native_perron_normed_physical_exists
end
end JSP960.CriticalQuery.FixedSample
