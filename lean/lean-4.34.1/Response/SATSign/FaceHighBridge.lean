module

public import Response.SATSign.FaceHighConvex
@[expose] public section

namespace Response.SATSign
open Set Finset MeasureTheory

/-- Plug either checked chord price into the actual conditional query,
without replacing the signed polynomial by its positive part outside
the pricing step. The cap must correspond to the same price at both endpoints. -/
theorem highMeshCell_conditional {α ι κ : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (I : Finset ι) (J : Finset κ)
    (g : ι→ℝ) (n t : ι→ℕ) (w : κ→ℝ) (d : κ→ℕ)
    {R x y z L U ε : ℝ} (hR : 0≤R) (hx : 0≤x) (hxy : x≤y) (hy : y≤1)
    (hz : z∈Icc x y) (hz' : z<1)
    (hcap : max (L-highPoly J w d x) (U-highPoly J w d y)+
        (y-x)^2/8*highCurvature J w d y≤ε)
    (hprices :
      (y<1 ∧
        (∀ v∈Icc (0:ℝ) 1,highMesh (highPressure R x) (fun i=>max (g i) 0*x^(t i)) n I v≤L) ∧
        (∀ v∈Icc (0:ℝ) 1,highMesh (highPressure R y) (fun i=>max (g i) 0*y^(t i)) n I v≤U)) ∨
      (R/(1+Real.sqrt (1-x))+highPoly I (fun i=>max (g i) 0) t x≤L ∧
       R/(1+Real.sqrt (1-y))+highPoly I (fun i=>max (g i) 0) t y≤U))
    (f : α→ℝ) (hF : ∀ᵐ i ∂μ,f i∈Icc (0:ℝ) 1)
    (hf : Integrable f μ) (hfs : Integrable (fun i=>Real.sqrt (1-f i)) μ)
    (hm : (∫ i,f i ∂μ)=z)
    (hI : Integrable (fun i=>highRaw R z (fun j=>g j*z^(t j)) n I (f i)) μ) :
    (∫ i,highRaw R z (fun j=>g j*z^(t j)) n I (f i) ∂μ)≤z*(highPoly J w d z+ε) := by
  have hZ : z∈Icc (0:ℝ) 1 := ⟨hx.trans hz.1,hz.2.trans hy⟩
  have eq (i : ι) : max (g i*z^t i) 0=max (g i) 0*z^t i := by
    simpa only [zero_mul] using (max_mul_of_nonneg (g i) (0:ℝ) (pow_nonneg hZ.1 (t i))).symm
  rcases hprices with ⟨hY,hL,hU⟩ | ⟨hL,hU⟩
  · apply highPressure_conditional_first I _ n R z f hF hf hm hI
    intro v hv
    simp only [eq]
    have H := (highOuter_first I J g n t w d hR hx hxy hY hz hL hU hv).trans hcap
    linarith only [H]
  · have H := highPressure_conditional_second I (fun j=>g j*z^(t j)) n hR hZ hz' f hF hf hfs hm hI
    simp only [eq] at H
    have K := (highOuter_second I J g t w d hR hx hxy hy hz hL hU).trans hcap
    exact H.trans (mul_le_mul_of_nonneg_left (by unfold highPoly at K ⊢; dsimp only at K; linarith only [K]) hZ.1)

/-- Signed coefficients, and only the checked moments that they use:
`E[z (D₀(z)+ε)]` can go directly to its rational moment bracket. -/
theorem highMesh_momentBracket {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    (J : Finset κ) (w lo hi : κ→ℝ) (d : κ→ℕ) (z : α→ℝ)
    {ε hi1 : ℝ} (hε : 0≤ε) (hz : Integrable z μ)
    (hZi : ∀ i∈J,Integrable (fun q=>z q^(d i+1)) μ)
    (hm : ∀ i∈J,(∫ q,z q^(d i+1) ∂μ)∈Icc (lo i) (hi i))
    (h1 : (∫ q,z q ∂μ)≤hi1)
    (cls : α→ℝ) (hcl : Integrable cls μ)
    (hc : ∀ᵐ q ∂μ,cls q≤z q*(highPoly J w d (z q)+ε)) :
    (∫ q,cls q ∂μ)≤ε*hi1+∑ i∈J,max (w i*lo i) (w i*hi i) := by
  have heq (q : α) : z q*(highPoly J w d (z q)+ε) =
      (∑ i∈J,w i*z q^(d i+1)) + ε*z q := by
    simp only [highPoly,mul_add,mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    · ring
  have hS : Integrable (fun q=>∑ i∈J,w i*z q^(d i+1)) μ :=
    by
      have eqF : (fun q=>∑ i∈J,w i*z q^(d i+1)) = ∑ i∈J,(fun q=>w i*z q^(d i+1)) := by
        ext q
        rw [Finset.sum_apply]
      rw [eqF]
      exact integrable_finsetSum' J fun i hi' => (hZi i hi').const_mul (w i)
  have hE := integral_mono_ae hcl (hS.add (hz.const_mul ε)) (by
    filter_upwards [hc] with q hq
    change cls q≤(∑ i∈J,w i*z q^(d i+1))+ε*z q
    rwa [heq] at hq)
  simp only [Pi.add_apply] at hE
  rw [integral_add hS (hz.const_mul ε),integral_finsetSum _ (fun i hi'=> (hZi i hi').const_mul _),
      integral_const_mul] at hE
  refine hE.trans ?_
  have hS' : (∑ i∈J,∫ q,w i*z q^(d i+1) ∂μ)≤∑ i∈J,max (w i*lo i) (w i*hi i) := by
    apply Finset.sum_le_sum
    intro i hi'
    rw [integral_const_mul]
    by_cases hp : 0≤w i
    · exact (mul_le_mul_of_nonneg_left (hm i hi').2 hp).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left (hm i hi').1 (le_of_not_ge hp)).trans (le_max_left _ _)
  have hε' := mul_le_mul_of_nonneg_left h1 hε
  linarith only [hS',hε']

/-- Exact assembly of the signed gradient, polynomial moment price and
single distinguished coordinate, as in HIGH-POSTERIOR (9). Neither sign
of the free multiplier nor any coefficient is assumed. -/
theorem highMesh_finalPrice {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (i₀ : ι) (hi₀ : i₀∈I) (G g X Y N lo hi : ι→ℝ)
    {β ρ k Φ E C V L U : ℝ} (hβ : 0<β)
    (hG : ∀ i∈I,G i=β*(g i+if i=i₀ then ρ else 0))
    (hN : ∀ i∈I,N i∈Icc (lo i) (hi i))
    (hc : X i₀-N i₀∈Icc L U)
    (hf : Φ≤E+C+∑ i∈I,G i*(X i-N i-Y i))
    (hv : k+∑ i∈I,g i*X i≤V) :
    k+Φ/β≤V+(E+C)/β-∑ i∈I,(g i*Y i+min (g i*lo i) (g i*hi i))+
        max (ρ*(L-Y i₀)) (ρ*(U-Y i₀)) := by
  have heq : (∑ i∈I,G i*(X i-N i-Y i)) =
      β*((∑ i∈I,g i*X i)-(∑ i∈I,(g i*Y i+g i*N i))+
        ρ*(X i₀-N i₀-Y i₀)) := by
    rw [mul_add,mul_sub,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    have hs : (∑ i∈I, if i=i₀ then β*(ρ*(X i₀-N i₀-Y i₀)) else 0) =
        β*(ρ*(X i₀-N i₀-Y i₀)) := by simp [hi₀]
    rw [← hs,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi'
    rw [hG i hi']
    by_cases he : i=i₀
    · subst i
      simp only [ite_true]
      ring
    · simp only [he,ite_false]
      ring
  have hNc : (∑ i∈I,(g i*Y i+min (g i*lo i) (g i*hi i)))≤
      ∑ i∈I,(g i*Y i+g i*N i) := by
    apply Finset.sum_le_sum
    intro i hi'
    apply add_le_add le_rfl
    by_cases h : 0≤g i
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hN i hi').1 h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hN i hi').2 (le_of_not_ge h))
  have hR : ρ*(X i₀-N i₀-Y i₀)≤max (ρ*(L-Y i₀)) (ρ*(U-Y i₀)) := by
    by_cases h : 0≤ρ
    · exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hc.2 _) h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left (sub_le_sub_right hc.1 _) (le_of_not_ge h)).trans (le_max_left _ _)
  rw [heq] at hf
  have H := (div_le_div_iff_of_pos_right hβ).2 hf
  rw [add_div,(mul_div_cancel_left₀ _ hβ.ne')] at H
  linarith only [H,hNc,hR,hv]

end Response.SATSign
