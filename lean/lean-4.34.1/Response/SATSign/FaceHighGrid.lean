module

public import Response.SATSign.FaceHighPrice
@[expose] public section

namespace Response.SATSign
open Set Finset MeasureTheory

theorem uniformSegment (N : ℕ) (hN : 0<N) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    ∃ j<N, x∈Icc ((j:ℝ)/N) (((j+1:ℕ):ℝ)/N) := by
  have hNr : 0<(N:ℝ) := by exact_mod_cast hN
  by_cases hx' : x=1
  · refine ⟨N-1,by omega,?_⟩
    rw [hx',show N-1+1=N by omega]
    exact ⟨(div_le_one hNr).2 (by exact_mod_cast Nat.sub_le N 1),le_of_eq (div_self hNr.ne').symm⟩
  · let j := ⌊x*(N:ℝ)⌋₊
    have h0 : 0≤x*(N:ℝ) := by have := hx.1; positivity
    have h1 : x*(N:ℝ)<(N:ℝ) := by
      have H := mul_lt_mul_of_pos_right (lt_of_le_of_ne hx.2 hx') hNr
      simpa using H
    have hJ : j<N := (Nat.floor_lt h0).2 h1
    have hL : (j:ℝ)≤x*(N:ℝ) := Nat.floor_le h0
    have hH : x*(N:ℝ)<((j+1:ℕ):ℝ) := by simpa using Nat.lt_floor_add_one (x*(N:ℝ))
    exact ⟨j,hJ,⟨(div_le_iff₀ hNr).2 hL,((lt_div_iff₀ hNr).2 hH).le⟩⟩

variable {ι : Type*}

theorem highMesh_uniform
    (N : ℕ) (hN : 0<N) (I : Finset ι) (U : ι→ℝ) (degree : ι→ℕ)
    {A T x : ℝ} (hA : 0≤A) (hU : ∀ i∈I,0≤U i)
    (hx : x∈Icc (0:ℝ) 1)
    (hgrid : ∀ j≤N,highMesh A U degree I ((j:ℝ)/N)≤T) :
    highMesh A U degree I x≤T+(A+∑ i∈I,U i*(degree i:ℝ))/(4*(N:ℝ)^2) := by
  obtain ⟨j,hj,hJ⟩ := uniformSegment N hN hx
  have hNr : 0<(N:ℝ) := by exact_mod_cast hN
  have hL : (j:ℝ)/(N:ℝ)∈Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hNr).2 (by exact_mod_cast hj.le)⟩
  have hU' : ((j+1:ℕ):ℝ)/(N:ℝ)∈Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hNr).2 (by exact_mod_cast hj)⟩
  have hd : (((j+1:ℕ):ℝ)/N-(j:ℝ)/N)=1/(N:ℝ) := by push_cast; ring
  have H := highMesh_interval I U degree hA hU hL hU' hJ (by positivity : 0≤1/(N:ℝ)) hd.le
  have H' := max_le (hgrid j hj.le) (hgrid (j+1) hj)
  have eq : (1/(N:ℝ))^2/4*(A+∑ i∈I,U i*(degree i:ℝ)) =
      (A+∑ i∈I,U i*(degree i:ℝ))/(4*(N:ℝ)^2) := by
    field_simp [hNr.ne']
  rw [eq] at H
  exact H.trans (by linarith only [H'])

/-- Verify the original high-posterior conditional prices: the same
conditional law is upper-bounded by each price, so taking their minimum
is valid before integrating over prior reads. -/
theorem highPrice_conditional_min {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (N : ℕ) (hN : 0<N)
    (I : Finset ι) (g : ι→ℝ) (degree : ι→ℕ) {R z : ℝ} (hR : 0≤R)
    (hz : z∈Icc (0:ℝ) 1) (hz' : z<1)
    (f : α→ℝ) (hF : ∀ᵐ i ∂μ,f i∈Icc (0:ℝ) 1)
    (hf : Integrable f μ) (hfs : Integrable (fun i=>Real.sqrt (1-f i)) μ)
    (hm : (∫ i,f i ∂μ)=z) (hI : Integrable (fun i=>highRaw R z g degree I (f i)) μ)
    {T : ℝ} (hgrid : ∀ j≤N, highMesh (highPressure R z) (fun i=>max (g i) 0) degree I ((j:ℝ)/N)≤T) :
    let L₁ := T+(highPressure R z+∑ i∈I,max (g i) 0*(degree i:ℝ))/(4*(N:ℝ)^2)
    let L₂ := R/(1+Real.sqrt (1-z))+∑ i∈I,max (g i) 0
    (∫ i,highRaw R z g degree I (f i) ∂μ)≤z*min L₁ L₂ := by
  let L₁ := T+(highPressure R z+∑ i∈I,max (g i) 0*(degree i:ℝ))/(4*(N:ℝ)^2)
  let L₂ := R/(1+Real.sqrt (1-z))+∑ i∈I,max (g i) 0
  have h₁ := highPressure_conditional_first I g degree R z f hF hf hm hI
    (fun i hi=>highMesh_uniform N hN I _ degree
      (by unfold highPressure; positivity) (fun i _=>le_max_right (g i) 0) hi hgrid)
  have h₂ := highPressure_conditional_second I g degree hR hz hz' f hF hf hfs hm hI
  change (∫ i,highRaw R z g degree I (f i) ∂μ)≤z*min L₁ L₂
  by_cases h : L₁≤L₂
  · rwa [min_eq_left h]
  · rwa [min_eq_right (le_of_not_ge h)]

end Response.SATSign
