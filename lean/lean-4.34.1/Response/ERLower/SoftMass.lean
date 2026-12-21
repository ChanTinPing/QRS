module

public import Response.ERLower.TreeAbsence
@[expose] public section

/-! Quantitative soft-vertex readout, without a typical-degree truncation.
Use factorial moments of the *actual missing set* and do the Poisson
average only after the deterministic ratio has been bounded. -/

open Finset Real Response.ER Response.Overlap MeasureTheory
noncomputable section
namespace Response.ERLower

theorem many_bonferroni_lower {k : ℕ} (hk : 2 ≤ k) (us : List ℝ)
    (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) :
    k*((k:ℝ)-1)*avoiding k 2 us/2 -
      k*((k:ℝ)-1)*((k:ℝ)-2)*avoiding k 3 us/3 ≤ Y k us := by
  rw [← eval_doubles hk, ← eval_triples hk]
  calc
    _ = eval us (fun s => (1/2)*doubles s + -(1/3)*triples s) := by rw [linear]; ring
    _ ≤ Y k us := by
      apply eval_mono _ hu
      intro s
      unfold many doubles triples
      rcases (show s.card=0 ∨ s.card=1 ∨ s.card=2 ∨ s.card=3 ∨ 4≤s.card by omega)
        with h|h|h|h|h
      · simp [h]
      · simp [h]
      · norm_num [h]
      · norm_num [h]
      · have h' : 4 ≤ (s.card:ℝ) := by exact_mod_cast h
        simp only [ite_eq_left (show 2 ≤ s.card by omega)]
        have h₁ := mul_nonneg (show 0≤(s.card:ℝ) by positivity)
          (show 0 ≤ (s.card:ℝ)-1 by linarith)
        have h₂ := mul_nonneg h₁ (show 0 ≤ (s.card:ℝ)-7/2 by linarith)
        nlinarith only [h₂]

theorem z_le_vOne {k : ℕ} (hk : 2 ≤ k) (us : List ℝ)
    (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) :
    Z k us ≤ vOne k us := by
  rw [vOne,← eval_singles hk]
  apply eval_mono _ hu
  intro s
  unfold live singles
  split
  · positivity
  · rename_i h
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem avoiding_cons (k r : ℕ) (u : ℝ) (us : List ℝ) :
    avoiding k r (u::us) = (1-(r:ℝ)*(1-u)/k)*avoiding k r us := by simp [avoiding]

theorem avoidance_product_lower {k : ℕ} (hk : 3 ≤ k) (us : List ℝ)
    (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) :
    avoiding k 1 us * (1-1/((k:ℝ)-1))^us.length ≤ avoiding k 2 us := by
  let x : ℝ := k
  let b := 1-1/(x-1)
  have hx : 3 ≤ x := by
    change (3:ℝ) ≤ (k:ℝ)
    exact_mod_cast hk
  have hx0 : 0 < x := by linarith
  have hm : 0 < x-1 := by linarith
  have hb : 0 ≤ b := by unfold b; rw [sub_nonneg,div_le_one hm]; linarith
  induction us with
  | nil => simp [avoiding]
  | cons u us ih =>
    obtain ⟨hl,hh⟩ := hu u (by simp)
    have ht := ih (fun v hv => hu v (by simp [hv]))
    have h₁ : 0 ≤ (1 - (1-u)/x) := by rw [sub_nonneg,div_le_one hx0]; linarith
    have h₂ : (1 - (1-u)/x)*b ≤ 1 - 2*(1-u)/x := by
      unfold b
      field_simp
      nlinarith only [mul_nonneg hl hx0.le]
    simp only [avoiding_cons,Nat.cast_one,one_mul,Nat.cast_ofNat,List.length_cons]
    change (1-(1-u)/x)*avoiding k 1 us*b^(us.length+1) ≤
      (1-2*(1-u)/x)*avoiding k 2 us
    rw [pow_succ,show (1-(1-u)/x)*avoiding k 1 us*(b^us.length*b) =
      ((1-(1-u)/x)*b)*(avoiding k 1 us*b^us.length) by ring]
    exact mul_le_mul h₂ ht (mul_nonneg (avoiding_bounds (by omega : 2≤k) _
      (fun v hv => hu v (by simp [hv]))).1.le (pow_nonneg hb _))
      (sub_nonneg.mpr ((div_le_iff₀ hx0).mpr (by linarith)))

theorem avoidance_triple_cap {k : ℕ} (hk : 3 ≤ k) (us : List ℝ)
    (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) :
    avoiding k 3 us ≤ avoiding k 1 us * avoiding k 2 us := by
  let x : ℝ := k
  have hx : 3 ≤ x := by
    change (3:ℝ) ≤ (k:ℝ)
    exact_mod_cast hk
  have hx0 : 0 < x := by linarith
  induction us with
  | nil => simp [avoiding]
  | cons u us ih =>
    obtain ⟨hl,hh⟩ := hu u (by simp)
    let t := (1-u)/x
    have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hh) hx0.le
    have ht₁ : t ≤ 1/3 := by unfold t; rw [div_le_iff₀ hx0]; linarith
    have hh' : ∀ v ∈ us, 0 ≤ v ∧ v ≤ 1 := fun v hv => hu v (by simp [hv])
    obtain ⟨g₁,g₂,_⟩ := avoiding_bounds (by omega : 2≤k) _ hh'
    simp only [avoiding_cons,Nat.cast_one,one_mul,Nat.cast_ofNat,mul_div_assoc]
    change (1-3*t)*avoiding k 3 us ≤
      ((1-t)*avoiding k 1 us)*((1-2*t)*avoiding k 2 us)
    calc
      _ ≤ (1-3*t)*(avoiding k 1 us * avoiding k 2 us) :=
        mul_le_mul_of_nonneg_left (ih hh') (by linarith)
      _ ≤ (1-t)*(1-2*t)*(avoiding k 1 us*avoiding k 2 us) :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg t]) (mul_nonneg g₁.le g₂)
      _ = _ := by ring

theorem soft_list_lower {k : ℕ} (hk : 3 ≤ k) (us : List ℝ)
    (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) :
    ((k:ℝ)-1)/2 * (1-1/((k:ℝ)-1))^us.length -
      ((k:ℝ)-1)*((k:ℝ)-2)/3 * avoiding k 2 us ≤ beta k us := by
  let x : ℝ := k
  let m : ℝ := x-1
  let b : ℝ := 1-1/m
  let a₁ := avoiding k 1 us
  let a₂ := avoiding k 2 us
  let a₃ := avoiding k 3 us
  have hx : 3 ≤ x := by
    change (3:ℝ) ≤ (k:ℝ)
    exact_mod_cast hk
  have hx0 : 0 < x := by linarith
  have hm : 0 < m := by unfold m; linarith
  have hxb : 0 ≤ x-2 := by linarith
  have hk' : 2 ≤ k := by omega
  obtain ⟨ha,_,_⟩ := avoiding_bounds hk' us hu
  have hv : 0 < x*a₁ := mul_pos hx0 ha
  have hz := z_fraction hk' us hu
  change x*a₁/(1+x*a₁) ≤ Z k us at hz
  have hz0 : 0 < Z k us := (div_pos hv (by positivity)).trans_le hz
  have hZ := z_le_vOne hk' us hu
  change Z k us ≤ x*a₁ at hZ
  have hY := many_bonferroni_lower hk' us hu
  change x*m*a₂/2-x*m*(x-2)*a₃/3 ≤ _ at hY
  have htr : a₃ ≤ a₁*a₂ := avoidance_triple_cap hk us hu
  have hlo : a₁*b^us.length ≤ a₂ := avoidance_product_lower hk us hu
  change m/2*b^us.length - m*(x-2)/3*a₂ ≤ _
  calc
    _ ≤ Y k us/(x*a₁) := by
      rw [le_div_iff₀ hv]
      nlinarith only [hY,mul_le_mul_of_nonneg_left hlo (show 0≤x*m by positivity),
        mul_le_mul_of_nonneg_left htr (show 0≤x*m*(x-2) by positivity)]
    _ ≤ _ := div_le_div_of_nonneg_left (bounds hk' us hu).1 hz0 hZ

private theorem soft_mass_pointwise {k : ℕ} (hk : 3 ≤ k) (P : Law) (j : ℕ) :
    ((k:ℝ)-1)/2 * (1-1/((k:ℝ)-1))^j -
      ((k:ℝ)-1)*((k:ℝ)-2)/3 * (1-2*(1-wild P)/(k:ℝ))^j ≤
      ∫ u, beta k (inputs u) ∂listLaw P j := by
  let m : ℝ := (k:ℝ)-1
  let b : ℝ := 1-1/m
  let c : ℝ := m*((k:ℝ)-2)/3
  let M : Measure (Fin j → UnitInterval) := listLaw P j
  let v : (Fin j → UnitInterval) → ℝ := fun u => avoiding k 2 (inputs u)
  let g : (Fin j → UnitInterval) → ℝ := fun u => beta k (inputs u)
  let f : (Fin j → UnitInterval) → ℝ := fun u => m/2*b^j-c*v u
  let : IsProbabilityMeasure M := by dsimp [M, listLaw]; infer_instance
  have hk' : 2 ≤ k := by omega
  have hv : Continuous v := V_cont k j 2
  have hg : Continuous g :=
    (continuous_payoff j (@many k)).div (continuous_Z hk' j) (fun u => (z_pos hk' u).ne')
  have ht : Continuous (fun u => c * v u) := continuous_const.mul hv
  have hf : Continuous f := continuous_const.sub ht
  have hfI : Integrable f M := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgI : Integrable g M := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heb (u : Fin j → UnitInterval) : f u ≤ g u := by
    simpa only [f,g,v,c,m,b,inputs,List.length_ofFn] using
      (soft_list_lower hk (inputs u) (inputs_mem u))
  have h : (∫ u, f u ∂M) ≤ ∫ u, g u ∂M := integral_mono hfI hgI heb
  have hi : Integrable (fun u => c * v u) M :=
    ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ u, m/2*b^j-c*v u ∂M) ≤ ∫ u, g u ∂M at h
  rw [integral_sub (integrable_const _) hi, integral_const, integral_const_mul] at h
  have hx : (∫ u, v u ∂M) = (1 - 2*(1-wild P)/k)^j := expected_two k j P
  rw [hx] at h
  simpa only [m,b,c,g,M,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using h

theorem soft_mass_lower {k : ℕ} (hk : 3 ≤ k) {d : ℝ} (hd : 0 ≤ d) (P : Law) :
    ((k:ℝ)-1)/2 * exp (-d/((k:ℝ)-1)) -
      ((k:ℝ)-1)*((k:ℝ)-2)/3 * exp (-2*d*(1-wild P)/k) ≤
      wild (transform (show 2 ≤ k by omega) hd P) := by
  let x : ℝ := k
  let m : ℝ := x-1
  let b : ℝ := 1-1/m
  let a : ℝ := 1-2*(1-wild P)/x
  have hk' : 2 ≤ k := by omega
  have hj (j : ℕ) : poissonMass d j * (m/2*b^j-m*(x-2)/3*a^j) ≤
      poissonMass d j * ∫ u, beta k (inputs u) ∂listLaw P j := by
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg hd j)
    exact soft_mass_pointwise hk P j
  have h1 := (poisson_pgf d b).mul_left (m/2)
  have h2 := (poisson_pgf d a).mul_left (m*(x-2)/3)
  rw [show d*(b-1) = -d/m by unfold b; ring] at h1
  rw [show d*(a-1) = -2*d*(1-wild P)/x by unfold a; ring] at h2
  have hs : HasSum (fun j => poissonMass d j * (m/2*b^j-m*(x-2)/3*a^j))
      (m/2*exp (-d/m)-m*(x-2)/3*exp (-2*d*(1-wild P)/x)) :=
    (h1.sub h2).congr_fun (fun _ => by ring)
  have hm : HasSum (fun j => poissonMass d j * ∫ u, beta k (inputs u) ∂listLaw P j)
      (wild (transform hk' hd P)) :=
    mean_transform hk' hd P (f := fun x : UnitInterval => (x:ℝ)) continuous_subtypeVal
  exact hasSum_le hj hs hm

end Response.ERLower

#print axioms Response.ERLower.soft_mass_lower
