module

public import BookSingleSurvivalLocalCavityCertificate
@[expose] public section

/-! # Finite tape depth never adds an extra asymptotic hypothesis -/
namespace JSP960.BookSingleSurvival.FuelChoice
open Filter Topology JSP960.BookPrivateCavity
open scoped Topology
noncomputable section

theorem depthEnvelope_tendsto_zero {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (depthEnvelope B) atTop (𝓝 0) := by
  let m := ⌈4*B⌉₊
  have hm : 4*B ≤ (m:ℝ)+2 := (Nat.le_ceil (4*B)).trans (by linarith)
  have hGeo := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_const (depthEnvelope B m)
  rw [zero_mul] at hGeo
  have hsub : Tendsto (fun n : ℕ => n-m) atTop atTop := by
    apply tendsto_atTop.2
    intro z
    exact (eventually_ge_atTop (m+z)).mono (fun n hn => by omega)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hGeo.comp hsub) ?_ ?_
  · exact Filter.Eventually.of_forall (fun n => by unfold depthEnvelope; positivity)
  · refine (eventually_ge_atTop m).mono (fun n hn => ?_)
    have hh := JSP960.BookSingleSurvival.DepthReady.depth_geometric_after hB hm (n-m)
    rw [Nat.add_sub_of_le hn] at hh
    exact hh

/-- Since the physical priority scan admits arbitrarily large exact
fuel, select one sufficiently deep tape for all omitted-path bounds.
The small parameter r concerns the host stability only. There is
no need to assume a separate growth rate for tape fuel. -/
theorem exists_fuel_for_local_cavity (m d B : ℕ) (D r gamma eps : ℝ)
    (hD : 0 < D) (hr : r < 1/4)
    (hγ : Real.exp r/(1-r) < gamma) (hE : 2*r < eps) :
    ∃ fuel : ℕ, m ≤ fuel+1 ∧ d ≤ fuel+1 ∧ 2*(B:ℝ) ≤ ((fuel+1-d+1:ℕ):ℝ)+2 ∧
      Real.exp r/(1-r) + (B:ℝ)*depthEnvelope (B:ℝ) (fuel+1-d+1) / benchmark D 1 ≤ gamma ∧
      r + depthEnvelope (B:ℝ) (fuel+1-d+1) ≤ 1/4 ∧
      2*r*benchmark D 1 + (B:ℝ)*depthEnvelope (B:ℝ) (fuel+1) ≤ eps*benchmark D 1 := by
  have hB : 0 ≤ (B:ℝ) := by positivity
  have ht := depthEnvelope_tendsto_zero hB
  have hQ : 0 < benchmark D 1 := benchmark_pos hD.le (by norm_num)
  have hRateP : Tendsto (fun j => Real.exp r/(1-r) + (B:ℝ)*depthEnvelope (B:ℝ) j / benchmark D 1)
      atTop (𝓝 (Real.exp r/(1-r))) := by
    simpa only [mul_zero,zero_div,add_zero] using ((ht.const_mul (B:ℝ)).div_const (benchmark D 1)).const_add
      (Real.exp r/(1-r))
  have hRateF : Tendsto (fun j => r+depthEnvelope (B:ℝ) j) atTop (𝓝 r) := by
    simpa only [add_zero] using ht.const_add r
  have hRateE : Tendsto (fun j => 2*r*benchmark D 1+(B:ℝ)*depthEnvelope (B:ℝ) j)
      atTop (𝓝 (2*r*benchmark D 1)) := by
    simpa only [mul_zero,add_zero] using (ht.const_mul (B:ℝ)).const_add (2*r*benchmark D 1)
  obtain ⟨p,hp⟩ := eventually_atTop.mp (hRateP.eventually (Iio_mem_nhds hγ))
  obtain ⟨f,hf⟩ := eventually_atTop.mp (hRateF.eventually (Iio_mem_nhds hr))
  obtain ⟨e,he⟩ := eventually_atTop.mp (hRateE.eventually (Iio_mem_nhds
    (mul_lt_mul_of_pos_right hE hQ)))
  let fuel := m+d+p+f+e+2*B
  have hp' : p ≤ fuel+1-d+1 := by dsimp [fuel]; omega
  have hf' : f ≤ fuel+1-d+1 := by dsimp [fuel]; omega
  have he' : e ≤ fuel+1 := by dsimp [fuel]; omega
  have hN : 2*B ≤ fuel+1-d+1 := by dsimp [fuel]; omega
  refine ⟨fuel,by dsimp [fuel]; omega,by dsimp [fuel]; omega,?_,(hp _ hp').le,(hf _ hf').le,(he _ he').le⟩
  exact (by exact_mod_cast hN : 2*(B:ℝ) ≤ ((fuel+1-d+1:ℕ):ℝ)).trans
    (le_add_of_nonneg_right (by norm_num))

end
end JSP960.BookSingleSurvival.FuelChoice

