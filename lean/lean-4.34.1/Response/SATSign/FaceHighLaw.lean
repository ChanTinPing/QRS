module

public import Response.SATSign.FaceHighProduct
@[expose] public section

namespace Response.SATSign
open Finset Set MeasureTheory Filter Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem warning_fst {p : α→Prop} (h : ∀ᵐ x ∂μ,p x) :
    ∀ᵐ u : α×α ∂μ.prod μ,p u.1 :=
  (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae h

omit [IsProbabilityMeasure μ] in
private theorem warning_snd {p : α→Prop} (h : ∀ᵐ x ∂μ,p x) :
    ∀ᵐ u : α×α ∂μ.prod μ,p u.2 :=
  (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae h

/-- Product integration of the finite history budget. The only moment
equality consumed here is the actual stationary variance, not a
large-list approximation to it. -/
theorem highWarning_budget_rows (A a : α→ℝ)
    (hA : ∀ᵐ u ∂μ,A u∈Icc (0:ℝ) 1) (ha : ∀ᵐ u ∂μ,a u∈Ioc (0:ℝ) 1)
    (hI : ∀ j t,Integrable (fun u=>A u*(1-A u)^j*(1-a u)^t) μ)
    (hB : Integrable (fun u:α×α=> highWarning_pairBudget (A u.1) (A u.2) (a u.1) (a u.2)) (μ.prod μ))
    (J N : ℕ) :
    (∑ t∈range N,(highWarningRow μ A a 0 t*highWarningRow μ A a 1 t+
      (∑ j∈range (J+1),highWarningRow μ A a (j+1) t*highWarningRow μ A a (j+2) t)))≤
      ∫ u:α×α,highWarning_pairBudget (A u.1) (A u.2) (a u.1) (a u.2) ∂μ.prod μ := by
  let F : ℕ→ℕ→α→ℝ := fun j t u=>A u*(1-A u)^j*(1-a u)^t
  let f : ℕ→ℕ→α×α→ℝ := fun t j u=>F (j+1) t u.1*F j t u.2
  have hF (j t : ℕ) : Integrable (F j t) μ := hI j t
  have hprod (t j : ℕ) : Integrable (f t j) (μ.prod μ) := (hF _ _).mul_prod (hF _ _)
  have hSum (t : ℕ) : Integrable (fun u=>∑ j∈range (J+2),f t j u) (μ.prod μ) := by
    have he : (fun u=>∑ j∈range (J+2),f t j u)=∑ j∈range (J+2),f t j := by
      ext u; rw [Finset.sum_apply]
    rw [he]
    exact integrable_finsetSum' _ fun j _=>hprod t j
  have hSum' : Integrable (fun u=>∑ t∈range N,∑ j∈range (J+2),f t j u) (μ.prod μ) := by
    have he : (fun u=>∑ t∈range N,∑ j∈range (J+2),f t j u)=
        ∑ t∈range N,(fun u=>∑ j∈range (J+2),f t j u) := by ext u; rw [Finset.sum_apply]
    rw [he]
    exact integrable_finsetSum' _ fun t _=>hSum t
  have hint := integral_mono_ae hSum' hB (by
    filter_upwards [warning_fst hA,warning_snd hA,warning_fst ha,warning_snd ha] with u hAu hDu hau hbu
    exact highWarning_pairGeom hAu hDu ⟨hau.1.le,hau.2⟩ ⟨hbu.1.le,hbu.2⟩ hau.1 (J+2) N)
  rw [integral_finsetSum _ (fun t _=>hSum t)] at hint
  have he (t : ℕ) :
      (∫ u:α×α,∑ j∈range (J+2),f t j u ∂μ.prod μ)=
        highWarningRow μ A a 0 t*highWarningRow μ A a 1 t+
        ∑ j∈range (J+1),highWarningRow μ A a (j+1) t*highWarningRow μ A a (j+2) t := by
    rw [integral_finsetSum _ (fun j _=>hprod t j),sum_range_succ']
    have H (j : ℕ) : (∫ u, f t j u ∂μ.prod μ)=
        highWarningRow μ A a j t*highWarningRow μ A a (j+1) t := by
      exact (integral_prod_mul (F (j+1) t) (F j t)).trans (mul_comm _ _)
    simp only [H]
    ring
  simpa only [he] using hint

/-- The literal weighted variance in the updated report is the rational
pair budget, including at a zero-survival posterior pair. -/
theorem highWarning_weightedVariance {A D a b : ℝ}
    (_hA : A∈Icc (0:ℝ) 1) (_hD : D∈Icc (0:ℝ) 1) :
    let W := A+D-A*D
    let w := a+b-a*b
    let X := (1-A)*D/W
    W/w*(X-X^2)=highWarning_pairBudget A D a b := by
  let W := A+D-A*D
  let w := a+b-a*b
  let X := (1-A)*D/W
  change W/w*(X-X^2)=A*D*(1-A)/(w*W)
  by_cases hw : w=0
  · simp [hw]
  by_cases hW : W=0
  · simp [hW]
  dsimp [X]
  field_simp [hw,hW]
  dsimp [W]
  ring

/-- The reference row is determined by the scalar prior and its strict
survival. Calibration is tested only against the required bounded row
functions, not against any posterior-dependent weight. -/
theorem highWarning_reference_tsum (A a : α→ℝ) (hm : Measurable a)
    (ha : ∀ᵐ u ∂μ,a u∈Ioc (0:ℝ) 1)
    (hcal : ∀ t,highWarningRow μ A a 0 t=highWarningRow μ a a 0 t) :
    HasSum (fun t=>highWarningRow μ A a 0 t^2)
      (∫ u:α×α,(a u.1*a u.2)/(a u.1+a u.2-a u.1*a u.2) ∂μ.prod μ) := by
  let f (t : ℕ) (u : α) := a u*(1-a u)^t
  let F (n : ℕ) (u : α×α) := ∑ t∈range n,f t u.1*f t u.2
  have hfm (t : ℕ) : Measurable (f t) := by dsimp [f]; fun_prop
  have hFm (n : ℕ) : Measurable (F n) := by
    unfold F
    exact Finset.measurable_sum _ fun t _ => (hfm t).comp measurable_fst |>.mul ((hfm t).comp measurable_snd)
  have hFdom (n : ℕ) : ∀ᵐ u : α×α ∂μ.prod μ,‖F n u‖≤1 := by
    filter_upwards [warning_fst ha,warning_snd ha] with u hu hv
    let a₁ := a u.1
    let a₂ := a u.2
    have h₁ : a₁∈Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2⟩
    have h₂ : a₂∈Icc (0:ℝ) 1 := ⟨hv.1.le,hv.2⟩
    have hw := warning_surv_sum_pos h₁ h₂ (.inl hu.1)
    have h : 0≤F n u := Finset.sum_nonneg fun t _ =>
      mul_nonneg
        (mul_nonneg h₁.1 (pow_nonneg (sub_nonneg.2 h₁.2) _))
        (mul_nonneg h₂.1 (pow_nonneg (sub_nonneg.2 h₂.2) _))
    rw [Real.norm_eq_abs,abs_of_nonneg h]
    exact (highWarning_referenceGeom h₁ h₂ hu.1 h₁.1 h₂.1 n).trans
      ((div_le_one hw).2 (by
        nlinarith only [mul_nonneg h₁.1 (sub_nonneg.2 h₂.2),mul_nonneg h₂.1 (sub_nonneg.2 h₁.2)]))
  have hFint (t : ℕ) : Integrable (f t) μ := by
    apply Integrable.of_bound (hfm t).aestronglyMeasurable 1
    filter_upwards [ha] with u hu
    have hI : 0≤1-a u := sub_nonneg.2 hu.2
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hu.1.le (pow_nonneg hI _))]
    exact (mul_le_of_le_one_right hu.1.le (pow_le_one₀ hI (by linarith only [hu.1]) (n:=t))).trans hu.2
  have hLim : ∀ᵐ u : α×α ∂μ.prod μ, Tendsto (fun n=>F n u) atTop
      (𝓝 ((a u.1*a u.2)/(a u.1+a u.2-a u.1*a u.2))) := by
    filter_upwards [warning_fst ha,warning_snd ha] with u hu hv
    let a₁ := a u.1
    let a₂ := a u.2
    let r := (1-a₁)*(1-a₂)
    have h₁ : a₁∈Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2⟩
    have h₂ : a₂∈Icc (0:ℝ) 1 := ⟨hv.1.le,hv.2⟩
    have hw := warning_surv_sum_pos h₁ h₂ (.inl hu.1)
    have hr := hasSum_geometric_of_lt_one (warning_mul_mem h₁ h₂).1 (warning_mul_lt h₁ h₂ hw)
    have heq (n : ℕ) : F n u=a₁*a₂*∑ t∈range n,r^t := by
      unfold F f
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _=>by dsimp [r,a₁,a₂]; rw [mul_pow]; ring
    have hR : 1-r=a₁+a₂-a₁*a₂ := by dsimp [r]; ring
    simp only [heq]
    convert hr.tendsto_sum_nat.const_mul (a₁*a₂) using 2
    rw [hR,div_eq_mul_inv]
  have hDC := tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n=>(hFm n).aestronglyMeasurable) (integrable_const _) hFdom hLim
  have he (n : ℕ) : (∫ u,F n u ∂μ.prod μ)=
      ∑ t∈range n,(highWarningRow μ A a 0 t)^2 := by
    unfold F
    rw [integral_finsetSum _ (fun t _=>(hFint t).mul_prod (hFint t))]
    apply Finset.sum_congr rfl
    intro t _
    rw [integral_prod_mul,hcal]
    unfold highWarningRow f
    simp [pow_two]
  simp only [he] at hDC
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun _=>sq_nonneg _) _).2 hDC

/-- For an iid pair of scalar prior arms, the normalization in the
common-warning pressure is exactly one minus twice the scalar updated mean. -/
theorem highWarning_referenceValue (a : α→ℝ) (hm : Measurable a)
    (ha : ∀ᵐ u ∂μ,a u∈Ioc (0:ℝ) 1) {m : ℝ}
    (hfirst : (∫ u:α×α,((1-a u.1)*a u.2)/(a u.1+a u.2-a u.1*a u.2) ∂μ.prod μ)=m) :
    (∫ u:α×α,(a u.1*a u.2)/(a u.1+a u.2-a u.1*a u.2) ∂μ.prod μ)=1-2*m := by
  let W (u : α×α) := a u.1+a u.2-a u.1*a u.2
  let C (u : α×α) := (a u.1*a u.2)/W u
  let P (u : α×α) := ((1-a u.1)*a u.2)/W u
  let Q (u : α×α) := ((1-a u.2)*a u.1)/W u
  have haP : ∀ᵐ u : α×α ∂μ.prod μ,
      0≤C u ∧ 0≤P u ∧ 0≤Q u ∧ C u+P u+Q u=1 := by
    filter_upwards [warning_fst ha,warning_snd ha] with u h₁ h₂
    have hW : 0<W u := warning_surv_sum_pos ⟨h₁.1.le,h₁.2⟩ ⟨h₂.1.le,h₂.2⟩ (.inl h₁.1)
    refine ⟨div_nonneg (mul_nonneg h₁.1.le h₂.1.le) hW.le,
      div_nonneg (mul_nonneg (sub_nonneg.2 h₁.2) h₂.1.le) hW.le,
      div_nonneg (mul_nonneg (sub_nonneg.2 h₂.2) h₁.1.le) hW.le,?_⟩
    dsimp [C,P,Q]
    field_simp [hW.ne']
    dsimp [W]; ring
  have hC : Integrable C (μ.prod μ) := by
    apply Integrable.of_bound (show Measurable C by dsimp [C,W]; fun_prop).aestronglyMeasurable 1
    filter_upwards [haP] with u h
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    linarith only [h.2.1,h.2.2.1,h.2.2.2]
  have hP : Integrable P (μ.prod μ) := by
    apply Integrable.of_bound (show Measurable P by dsimp [P,W]; fun_prop).aestronglyMeasurable 1
    filter_upwards [haP] with u h
    rw [Real.norm_eq_abs,abs_of_nonneg h.2.1]
    linarith only [h.1,h.2.2.1,h.2.2.2]
  have hQ : Integrable Q (μ.prod μ) := by
    apply Integrable.of_bound (show Measurable Q by dsimp [Q,W]; fun_prop).aestronglyMeasurable 1
    filter_upwards [haP] with u h
    rw [Real.norm_eq_abs,abs_of_nonneg h.2.2.1]
    linarith only [h.1,h.2.1,h.2.2.2]
  have hswap : (∫ u,Q u ∂μ.prod μ)=m := by
    have he (u : α×α) : Q u=P u.swap := by dsimp [P,Q,W]; ring
    rw [show Q=fun u=>P u.swap from funext he,integral_prod_swap]
    exact hfirst
  have H : (∫ u,C u+P u+Q u ∂μ.prod μ)=∫ _ : α×α,(1:ℝ) ∂μ.prod μ :=
    integral_congr_ae (haP.mono fun _ h=>h.2.2.2)
  have hCP : Integrable (fun u=>C u+P u) (μ.prod μ) := hC.add hP
  rw [integral_add hCP hQ,integral_add hC hP,hswap,integral_const,probReal_univ,one_smul] at H
  change (∫ u,P u ∂μ.prod μ)=m at hfirst
  change (∫ u,C u ∂μ.prod μ)=1-2*m
  linarith only [H,hfirst]

/-- Assemble all row inputs using a calibrated arm and its paired
terminal update. The two blue-warning bounds are the only remaining
probabilistic inputs; variance and reference normalization are computed
from the literal marked product. -/
theorem highWarning_cut_of_arms (A a : α→ℝ) (hm : Measurable a)
    (hA : ∀ᵐ u ∂μ,A u∈Icc (0:ℝ) 1) (ha : ∀ᵐ u ∂μ,a u∈Ioc (0:ℝ) 1)
    (hI : ∀ j t,Integrable (fun u=>A u*(1-A u)^j*(1-a u)^t) μ)
    (hcal : ∀ t,highWarningRow μ A a 0 t=highWarningRow μ a a 0 t)
    {m M : ℝ} (h : 0<1-2*m)
    (hfirst : (∫ u:α×α,((1-a u.1)*a u.2)/(a u.1+a u.2-a u.1*a u.2) ∂μ.prod μ)=m)
    (hB : Integrable (fun u:α×α=> highWarning_pairBudget (A u.1) (A u.2) (a u.1) (a u.2)) (μ.prod μ))
    (hV : (∫ u:α×α,highWarning_pairBudget (A u.1) (A u.2) (a u.1) (a u.2) ∂μ.prod μ)=m-M)
    (p q : ℕ→ℝ) (hp : ∀ j,0≤p j) (hq : ∀ j,0≤q j) (J : ℕ)
    (hcommon : ∀ j t,p j*highWarningRow μ A a 0 t≤highWarningRow μ A a j t)
    (hexcess : ∀ j,q j≤∑' t,
      (highWarningRow μ A a j t-p j*highWarningRow μ A a 0 t)*highWarningRow μ A a 0 t) :
    let H := 1-2*m
    H*p 1+q 1+(p 1*(H*p 2+q 2)+p 2*q 1)/2+
        (∑ j∈range J,(H*p (j+2)+q (j+2))^2/H) ≤m-M := by
  have hs := highWarning_reference_tsum A a hm ha hcal
  rw [highWarning_referenceValue a hm ha hfirst] at hs
  obtain ⟨hNN,hMon,hDiff⟩ := highWarningRow_order A a hA (ha.mono fun _ huv=>⟨huv.1.le,huv.2⟩) hI
  exact highCommonWarning_tsum (highWarningRow μ A a) p q h J hs hNN hMon hDiff hp hq hcommon hexcess
    (fun N => (highWarning_budget_rows A a hA ha hI hB J N).trans (le_of_eq hV))

end Response.SATSign
