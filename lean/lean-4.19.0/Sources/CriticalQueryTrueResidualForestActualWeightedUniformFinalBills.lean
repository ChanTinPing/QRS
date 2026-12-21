module

public import CriticalQueryTrueResidualForestActualStoppedAveraging
public import CriticalQueryTrueResidualForestActualShapeEnergy0795
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Topology Predictable Poissonization
open scoped Classical
noncomputable section
universe u

/-- End of the weighted forest comparison, with its three kinds of
physical bills kept separate. The shape budget really tends to zero
at the .795 late stop, including the source three-component energy. -/
theorem native_weighted_forest_uniform_cost_from_physical_bills (C ε : ℝ) (hC : 0≤C) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
    let R := √(n:ℝ)
    ∀ (X : Type u) [Fintype X] [DecidableEq X], ∀ (G : SimpleGraph X) [DecidableRel G.Adj] (T : CanonicalCursor X) (W K N : ℕ)
      (w : ℝ), 0≤w → w≤R^(1/100:ℝ) →
      ∀ (D B A forst : (j : ℕ)→Path (IntegerAction W×OrderedArrival W X) j→ℝ),
      (∀ j w,0≤D j w ∧ 0≤B j w ∧ 0≤A j w) →
      nativeStoppedWeightedCost G T W K N D≤ε^2/3000 →
      nativeStoppedWeightedCost G T W K N B≤ε^2/3000 →
      nativeStoppedWeightedCost G T W K N A≤70000000000*R^(323/200:ℝ) →
      let eH := 40*w^2*R^(-93/100:ℝ)
      let eC := C*R^(-17/20:ℝ)
      (∀ j≤N,∀ u,0<(orderedTrueTape G W j T).mass u →
        firstLateEmpty K j (mapPath Prod.fst j u)=some j →
        forst j u≤Real.sqrt (1296*D j u+72*(2*eH+4*eC)^2*A j u+36*B j u)) →
      nativeStoppedWeightedCost G T W K N forst≤ε := by
  have h0 := (native_sqrt_negative_power_tendsto (-17/200) (by norm_num)).eventually
    (eventually_le_nhds (show 0<ε^2/(2304*70000000000*(40+C)^2) by positivity))
  filter_upwards [h0,eventually_ge_atTop (1:ℕ)] with n h0 hn
  dsimp only
  intro X _ _ G _ T W K N w hw hwU D B A forst hNonneg hD hB hA hComparison
  let R := √(n:ℝ)
  let eH := 40*w^2*R^(-93/100:ℝ)
  let eC := C*R^(-17/20:ℝ)
  let L := 2*eH+4*eC
  let a := fun j (u : Path (IntegerAction W×OrderedArrival W X) j)=>1296*D j u+72*L^2*A j u+36*B j u
  have hR : 1≤R := by unfold R; simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ)≤n by exact_mod_cast hn)
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have ha j u : 0≤a j u := by
    obtain ⟨h₁,h₂,h₃⟩ := hNonneg j u
    unfold a
    positivity
  have hSh := forest_shape_squared_energy_0795 R C w (R^(-93/100:ℝ)) eC
    (nativeStoppedWeightedCost G T W K N A) hR hC hw
    (hwU.trans (Real.rpow_le_rpow_of_exponent_le hR (by norm_num))) (by positivity) le_rfl
    (by unfold eC; positivity) le_rfl (by
      unfold nativeStoppedWeightedCost pathMean
      apply sum_nonneg
      intro j _
      apply sum_nonneg
      intro u _
      apply mul_nonneg (FiniteLaw.nonneg _ _)
      dsimp only
      split
      · exact (hNonneg _ _).2.2
      · exact le_rfl) hA
  change (eH+eC)^2*nativeStoppedWeightedCost G T W K N A≤_ at hSh
  have hL : L≤4*(eH+eC) := by
    unfold L
    have hE : 0≤eH := by unfold eH; positivity
    linarith only [hE]
  have hL0 : 0≤L := by unfold L eH eC; positivity
  have hA0 : 0≤nativeStoppedWeightedCost G T W K N A := by
    unfold nativeStoppedWeightedCost pathMean
    apply sum_nonneg
    intro j _
    apply sum_nonneg
    intro u _
    apply mul_nonneg (FiniteLaw.nonneg _ _)
    dsimp only
    split
    · exact (hNonneg _ _).2.2
    · exact le_rfl
  have he : 72*L^2*nativeStoppedWeightedCost G T W K N A≤ε^2/2 := by
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hL0 hL 2) hA0) (show (0:ℝ)≤72 by norm_num)
    have h1 := mul_le_mul_of_nonneg_left hSh (show (0:ℝ)≤1152 by norm_num)
    have h2 : (2304*70000000000*(40+C)^2)*R^(-17/200:ℝ)≤ε^2 := by
      apply (le_div_iff₀ (show 0<2304*70000000000*(40+C)^2 by positivity)).mp at h0
      rwa [mul_comm] at h0
    calc
      _ ≤ 72*((4*(eH+eC))^2*nativeStoppedWeightedCost G T W K N A) := by
        simpa only [mul_assoc] using hh
      _ = 1152*((eH+eC)^2*nativeStoppedWeightedCost G T W K N A) := by ring
      _ ≤ 1152*(70000000000*(40+C)^2*R^(-17/200:ℝ)) := h1
      _ ≤ ε^2/2 := by
        have hhh : (1152*(70000000000*(40+C)^2*R^(-17/200:ℝ)))*2≤ε^2 :=
          (le_of_eq (by ring)).trans h2
        exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr hhh
  refine (native_stopped_weighted_cost_mono_on_pos G T W K N _ (fun j u=>Real.sqrt (a j u))
    hComparison).trans ((native_stopped_weighted_sqrt G T W K N a ha).trans ?_)
  rw [←Real.sqrt_sq hε.le]
  apply Real.sqrt_le_sqrt
  unfold a
  rw [native_stopped_weighted_cost_add,native_stopped_weighted_cost_add,native_stopped_weighted_cost_smul,
    native_stopped_weighted_cost_smul,native_stopped_weighted_cost_smul]
  have hD' := mul_le_mul_of_nonneg_left hD (show (0:ℝ)≤1296 by norm_num)
  have hB' := mul_le_mul_of_nonneg_left hB (show (0:ℝ)≤36 by norm_num)
  exact (add_le_add (add_le_add hD' he) hB').trans (by nlinarith only [sq_nonneg ε])

#print axioms native_weighted_forest_uniform_cost_from_physical_bills
end
end JSP960.CriticalQuery.FixedSample

