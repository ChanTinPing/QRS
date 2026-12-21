module

public import Response.ERLower.RateBridge
@[expose] public section

open Finset Real Response.ER Response.Overlap MeasureTheory
noncomputable section
namespace Response.ERLower

/-- The third falling factorial of the actual missing set. -/
def triples {k : ℕ} (s : State k) : ℝ := (s.card : ℝ) * (s.card - 1 : ℝ) * (s.card - 2 : ℝ)

theorem step_triples {k : ℕ} (hk : 2 ≤ k) (u : ℝ) :
    step u (@triples k) = fun s => (1-3*(1-u)/k) * triples s := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  funext s
  have h := erase_payoff s (fun x => x * (x-1) * (x-2))
  unfold step triples
  rw [h]
  field_simp
  ring

theorem eval_triples {k : ℕ} (hk : 2 ≤ k) (us : List ℝ) :
    eval us (@triples k) = k * ((k : ℝ)-1) * ((k : ℝ)-2) * avoiding k 3 us := by
  induction us with
  | nil => simp [eval,triples,avoiding]
  | cons u us ih =>
    rw [eval,step_triples hk,eval_scale,ih]
    simp [avoiding]
    ring

theorem bonferroni_upper {k : ℕ} (hk : 2 ≤ k) (us : List ℝ)
    (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) :
    Z k us ≤ k * avoiding k 1 us - k * ((k : ℝ)-1) * avoiding k 2 us / 2 +
      k * ((k : ℝ)-1) * ((k : ℝ)-2) * avoiding k 3 us / 6 := by
  rw [← eval_singles hk,← eval_doubles hk,← eval_triples hk]
  let f : State k → ℝ := fun s => 1 * singles s + -(1/2) * doubles s
  calc
    _ ≤ eval us (fun s => 1 * f s + (1/6) * triples s) := by
      apply eval_mono _ hu
      intro s
      unfold live f singles doubles triples
      split
      · rename_i h
        simp [h]
      · rename_i h
        rcases (show s.card = 1 ∨ s.card = 2 ∨ 3 ≤ s.card by omega) with h₁|h₂|h₃
        · simp [h₁]
        · norm_num [h₂]
        · have hn : 3 ≤ (s.card : ℝ) := by exact_mod_cast h₃
          nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ (s.card : ℝ)-1 by linarith)
            (show 0 ≤ (s.card : ℝ)-2 by linarith)) (show 0 ≤ (s.card : ℝ)-3 by linarith)]
    _ = _ := by rw [linear]; unfold f; rw [linear]; ring

theorem hard_list_dirac (j : ℕ) :
    listLaw hard j = Measure.dirac (fun _ : Fin j => origin) := by
  classical
  unfold listLaw
  apply Measure.pi_eq
  intro s hs
  by_cases h : ∀ i : Fin j, origin ∈ s i
  · rw [Measure.dirac_apply_of_mem (by simpa only [Set.mem_pi,Set.mem_univ,true_implies] using h)]
    simp [hard,Measure.dirac_apply_of_mem,h]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hn : (fun _ : Fin j => origin) ∉ Set.pi Set.univ s := by
      intro hx
      exact hi (hx i (Set.mem_univ i))
    rw [Measure.dirac_apply,Set.indicator_of_notMem hn]
    symm
    exact prod_eq_zero (mem_univ i) (by simp [hard,Set.indicator_of_notMem hi])

/-- Close the logarithm before Poisson averaging: the two factorial-moment
ratios have exact hard-input generating functions. -/
theorem hard_log_bonferroni {k : ℕ} (hk : 4 ≤ k) (j : ℕ) :
    (∫ u, log (Z k (inputs u)) ∂listLaw hard j)
      ≤ log k + j * log (1-1/(k : ℝ)) -
        ((k : ℝ)-1)/2 * (1-1/((k : ℝ)-1))^j +
        ((k : ℝ)-1)*((k : ℝ)-2)/6 * (1-2/((k : ℝ)-1))^j := by
  rw [hard_list_dirac,integral_dirac]
  let x : ℝ := k
  let u : Fin j → UnitInterval := fun _ => origin
  let a : ℝ := 1-1/x
  let b : ℝ := 1-1/(x-1)
  let c : ℝ := 1-2/(x-1)
  have hx : 0 < x := by
    change (0:ℝ) < (k : ℝ)
    exact_mod_cast (show 0 < k by omega)
  have hxm : x-1 ≠ 0 := by
    have h : (4:ℝ) ≤ k := by exact_mod_cast hk
    dsimp [x]
    linarith
  have hk₂ : 2 ≤ k := by omega
  have ha : 0 < a := base_pos hk₂
  have hz : 0 < Z k (inputs u) := z_pos hk₂ u
  have hA : 0 < x * a^j := mul_pos hx (pow_pos ha j)
  have havo (r : ℕ) : avoiding k r (inputs u) = (1-(r : ℝ)/x)^j := by
    simp [avoiding,inputs,x,u,origin]
  have h₂ : (1-2/x)^j = a^j * b^j := by
    rw [← mul_pow]
    congr 1
    unfold a b
    field_simp
    ring
  have h₃ : (1-3/x)^j = a^j * c^j := by
    rw [← mul_pow]
    congr 1
    unfold a c
    field_simp
    ring
  have hbon := bonferroni_upper hk₂ (inputs u) (inputs_mem u)
  rw [havo 1,havo 2,havo 3] at hbon
  simp only [Nat.cast_one,Nat.cast_ofNat] at hbon
  change Z k (inputs u) ≤ x*a^j - x*(x-1)*(1-2/x)^j/2 +
    x*(x-1)*(x-2)*(1-3/x)^j/6 at hbon
  rw [h₂,h₃] at hbon
  have hrat : Z k (inputs u) / (x*a^j) ≤ 1 - (x-1)/2*b^j + (x-1)*(x-2)/6*c^j := by
    apply (div_le_iff₀ hA).mpr
    convert hbon using 1
    ring
  have hlog := log_le_sub_one_of_pos (div_pos hz hA)
  rw [log_div hz.ne' hA.ne',log_mul hx.ne' (pow_pos ha _).ne',log_pow] at hlog
  change log (Z k (inputs u)) ≤ log x + j*log a - (x-1)/2*b^j + (x-1)*(x-2)/6*c^j
  linarith only [hlog,hrat]

theorem hard_pressure_upper {k : ℕ} (hk : 4 ≤ k) {d : ℝ} (hd : 0 ≤ d) :
    phi k d hard ≤ ordinary k d -
      ((k : ℝ)-1)/2 * exp (-d/((k : ℝ)-1)) +
      ((k : ℝ)-1)*((k : ℝ)-2)/6 * exp (-2*d/((k : ℝ)-1)) := by
  let x : ℝ := k
  let a : ℝ := 1-1/x
  let b : ℝ := 1-1/(x-1)
  let c : ℝ := 1-2/(x-1)
  have hk₂ : 2 ≤ k := by omega
  have hkpos : (0 : ℝ) < x := by
    change (0:ℝ) < (k:ℝ)
    exact_mod_cast (show 0 < k by omega)
  have h₁ := (mass_total hd).mul_right (log x)
  have h₂ := (mass_mean hd).mul_right (log a)
  have h₃ := (poisson_pgf d b).mul_left ((x-1)/2)
  have h₄ := (poisson_pgf d c).mul_left ((x-1)*(x-2)/6)
  have hS : HasSum (fun j => poissonMass d j *
      (log x + j*log a - (x-1)/2*b^j + (x-1)*(x-2)/6*c^j))
      (log x+d*log a - (x-1)/2 * exp (-d/(x-1)) +
                      (x-1)*(x-2)/6 * exp (-2*d/(x-1))) := by
    rw [show d*(b-1) = -d/(x-1) by unfold b; ring] at h₃
    rw [show d*(c-1) = -2*d/(x-1) by unfold c; ring] at h₄
    rw [one_mul] at h₁
    exact (((h₁.add h₂).sub h₃).add h₄).congr_fun (fun j => by ring)
  have hV := hasSum_le (fun j => mul_le_mul_of_nonneg_left (hard_log_bonferroni hk j)
    (mass_nonneg hd j)) (summable_vertex hk₂ hd hard).hasSum hS
  have hphi : phi k d hard = vertex k d hard + d/2 * energy k hard hard := by
    unfold phi vertex energy logVertex
    rw [integral_neg,mul_neg,← sub_eq_add_neg]
    rfl
  have hb : ((k : ℝ)-1)/(k : ℝ) = 1-1/(k : ℝ) := by
    have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
    field_simp
  rw [hphi,hard_energy hk₂]
  unfold ordinary
  rw [hb]
  change vertex k d hard + d/2 * -log a ≤ _
  change vertex k d hard ≤ _ at hV
  dsimp only [x,a] at hV ⊢
  linarith only [hV]


/-- Positive chosen score puts the *actual original window* in the hypotheses
of the analytic mixed-overlap bound. Using the hard test avoids any soft-rate
approximation for the selected optimizer. -/
theorem overlap_window_of_score {k : ℕ} {d : ℝ} (hk : 100000000 ≤ k)
    (hlarge : 129 ≤ log k) (hw : d ∈ Set.Icc (left k) (right k))
    (hS : 0 < score k d) : Window (k : ℝ) d := by
  let x : ℝ := k
  let m : ℝ := x-1
  have hx : (100000000 : ℝ) ≤ x := by
    change (100000000 : ℝ) ≤ (k : ℝ)
    exact_mod_cast hk
  have hx0 : 0 < x := by linarith
  have hm : 0 < m := by dsimp [m]; linarith
  have hm1 : 1 ≤ m := by dsimp [m]; linarith
  have hxm : x = m+1 := by unfold m; ring
  have hleft : (2*x-1)*log x-2 ≤ d := hw.1
  have hright : d ≤ (2*x-1)*log x := hw.2
  have hrat : log x - log m ≤ 1/m := by
    have h := log_le_sub_one_of_pos (div_pos hx0 hm)
    rw [log_div hx0.ne' hm.ne'] at h
    exact h.trans_eq (by rw [hxm]; field_simp; ring)
  have hlarge' : 128 ≤ log m := by
    have ht : 1/m ≤ 1 := (div_le_iff₀ hm).mpr (by linarith)
    change 129 ≤ log x at hlarge
    linarith only [hlarge,hrat,ht]
  have hLogMono : log m ≤ log x := log_le_log hm (by rw [hxm]; linarith)
  have hdlo : 2*m*log m ≤ d := by
    have h := mul_le_mul_of_nonneg_left hLogMono (show 0 ≤ 2*m by positivity)
    change 129 ≤ log x at hlarge
    nlinarith only [h,hleft,hxm,hlarge]
  have hd0 : 0 ≤ d := (show 0 ≤ 2*m*log m from
    mul_nonneg (by positivity) (by linarith only [hlarge'])).trans hdlo
  have hsqrt : 10000 ≤ √x := (Real.le_sqrt (by norm_num) hx0.le).mpr (by nlinarith only [hx])
  have hlogbound : 2000 * log x ≤ x := by
    have h := log_le_sub_one_of_pos (sqrt_pos.mpr hx0)
    rw [log_sqrt hx0.le] at h
    nlinarith only [h,sq_sqrt hx0.le,mul_nonneg
      (show 0 ≤ √x-4000 by linarith) (sqrt_nonneg x)]
  have hxsmall : log x + 2 ≤ 0.001*m := by
    dsimp only [m]
    linarith only [hlogbound,hx]
  have hdhi : d/m ≤ 2*log m + 0.001 := by
    rw [div_le_iff₀ hm]
    have hstep : m*(log x-log m) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hrat hm.le
      rwa [show m*(1/m)=1 by field_simp] at h
    nlinarith only [hright,hstep,hxsmall,hxm]
  let A := exp (-d/m)
  have hA₁ : A ≤ 1/m^2 := by
    have h' : 2*log m ≤ d/m := by
      rw [le_div_iff₀ hm]
      nlinarith only [hdlo]
    calc
      _ ≤ exp (-(log m+log m)) := exp_le_exp.mpr (by rw [neg_div]; linarith only [h'])
      _ = _ := by rw [exp_neg,exp_add,exp_log hm,one_div,sq]
  have hA₀ : 0.999/m^2 ≤ A := by
    have h := add_one_le_exp (-0.001 : ℝ)
    calc
      _ ≤ exp (-0.001)/m^2 := div_le_div_of_nonneg_right (by linarith only [h]) (sq_nonneg m)
      _ = exp (-2*log m - 0.001) := by
        rw [show -2*log m - 0.001 = (-0.001) - (log m+log m) by ring,
          exp_sub,exp_add,exp_log hm,sq]
      _ ≤ A := exp_le_exp.mpr (by rw [neg_div]; linarith only [hdhi])
  have hbnd : 0.495/m ≤ m/2*A - m*(m-1)/6*A^2 := by
    have ht₀ : 0.4995/m ≤ m/2*A := by
      refine le_trans (b := m/2*(0.999/m^2)) ?_
        (mul_le_mul_of_nonneg_left hA₀ (by positivity))
      field_simp
      norm_num
    have ht₁ : m*(m-1)/6*A^2 ≤ 1/(6*m^2) := by
      have h₀ : 0 ≤ A := (exp_pos _).le
      have h₁ : 0 ≤ m*(m-1)/6 := div_nonneg (mul_nonneg hm.le (sub_nonneg.mpr hm1)) (by norm_num)
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hA₁ 2) h₁).trans ?_
      field_simp
      nlinarith only [hm]
    have hm100 : 100 ≤ m := by dsimp [m]; linarith
    have hsmall : 1/(6*m^2) ≤ 0.0045/m := by
      field_simp
      nlinarith only [hm100,hm]
    simp only [div_eq_mul_inv] at ht₀ ht₁ hsmall ⊢
    linarith only [ht₀,ht₁,hsmall]
  have hk' : 10000 ≤ k := by omega
  obtain ⟨_,P,_,_,he,hom⟩ := score_attained hk' hw
  have hhard : hard ∈ tests k := by
    change wild hard ≤ _
    rw [show wild hard = 0 by simp [wild,hard,origin]]
    positivity
  have hp := hard_pressure_upper (show 4 ≤ k by omega) hd0
  have hu : score k d ≤ phi k d hard := hom hard hhard
  have hbase : 0.495/m ≤ ordinary k d := by
    have hsq : exp (-2*d/m) = A^2 := by unfold A; rw [← exp_natCast_mul]; congr 1; push_cast; ring
    change phi k d hard ≤ ordinary k d-m/2*A + m*(x-2)/6*exp (-2*d/m) at hp
    rw [show x-2=m-1 by unfold m; ring,hsq] at hp
    linarith only [hS,hu,hp,hbnd]
  refine ⟨?_,hlarge',?_,?_,hbase⟩
  · change (1000:ℝ) ≤ x
    linarith
  · change log m ≤ d/2/m
    rw [le_div_iff₀ hm]
    linarith only [hdlo]
  · change d/2/m ≤ 1.01*log m
    rw [show d/2/m = (d/m)/2 by ring]
    linarith only [hdhi,hlarge']

end Response.ERLower

#print axioms Response.ERLower.hard_pressure_upper
#print axioms Response.ERLower.overlap_window_of_score
