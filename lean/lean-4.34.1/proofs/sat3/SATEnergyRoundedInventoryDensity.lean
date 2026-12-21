module

public import SATEnergyTypedInventoryRounding
@[expose] public section

/-! The exact integer socket repair is asymptotically invisible at
fixed finite type alphabet, including in the original clause/variable
density. -/
noncomputable section
open scoped Classical BigOperators Topology
open Filter Finset
namespace Response.SATModel.EnergyBridge

variable {V C A : Type} [Fintype V] [Fintype C] [Fintype A]

def roundedVariableTotal (N : ℕ) (v : V→ℝ) (c : C→ℝ) (Vslots : V→A→ℕ) (Cslots : C→A→ℕ) : ℕ :=
  (∑ i,typedFloor N v i)+(∑ a,typedSingletonDeficit N v c Vslots Cslots a)
def roundedClauseTotal (N : ℕ) (c : C→ℝ) : ℕ :=
  ∑ j,typedCeil N c j

theorem inv_nat_unit_tendsto : Tendsto (fun N : ℕ => (1:ℝ)/N) atTop (𝓝 0) := by
  simpa only [one_div,Function.comp_def] using
    (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop

omit [Fintype V] in
theorem typed_floor_density (v : V→ℝ) (i : V) (hv : 0≤v i) :
    Tendsto (fun N : ℕ => (typedFloor N v i:ℝ)/N) atTop (𝓝 (v i)) := by
  have hL : Tendsto (fun N : ℕ => v i-(1:ℝ)/N) atTop (𝓝 (v i)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=v i)).sub inv_nat_unit_tendsto
  have hb := Filter.eventually_gt_atTop (0:ℕ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds ?_ ?_
  · filter_upwards [hb] with N hN
    have h : (N:ℝ)>0 := by exact_mod_cast hN
    have hFloor := Nat.lt_floor_add_one ((N:ℝ)*v i)
    apply le_of_lt
    apply (lt_div_iff₀ h).mpr
    unfold typedFloor
    have e : ((v i)-(1:ℝ)/N)*(N:ℝ) = (N:ℝ)*v i-1 := by field_simp
    rw [e]
    linarith only [hFloor]
  · filter_upwards [hb] with N hN
    have h : (N:ℝ)>0 := by exact_mod_cast hN
    apply (div_le_iff₀ h).mpr
    unfold typedFloor
    rw [mul_comm (v i) (N:ℝ)]
    exact Nat.floor_le (mul_nonneg h.le hv)

omit [Fintype C] in
theorem typed_ceil_density (c : C→ℝ) (j : C) (hc : 0≤c j) :
    Tendsto (fun N : ℕ => (typedCeil N c j:ℝ)/N) atTop (𝓝 (c j)) := by
  have hU : Tendsto (fun N : ℕ => c j+(1:ℝ)/N) atTop (𝓝 (c j)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=c j)).add inv_nat_unit_tendsto
  have hb := Filter.eventually_gt_atTop (0:ℕ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [hb] with N hN
    have h : (N:ℝ)>0 := by exact_mod_cast hN
    apply (le_div_iff₀ h).mpr
    unfold typedCeil
    rw [mul_comm]
    exact Nat.le_ceil _
  · filter_upwards [hb] with N hN
    have h : (N:ℝ)>0 := by exact_mod_cast hN
    apply le_of_lt
    apply (div_lt_iff₀ h).mpr
    unfold typedCeil
    have e : (c j+(1:ℝ)/N)*(N:ℝ) = (N:ℝ)*c j+1 := by field_simp
    rw [e]
    exact Nat.ceil_lt_add_one (mul_nonneg h.le hc)

theorem typed_deficit_density
    (v : V→ℝ) (c : C→ℝ) (Vslots : V→A→ℕ) (Cslots : C→A→ℕ)
    (hv : ∀ i,0≤v i) (hc : ∀ j,0≤c j) (he : ∀ a,realLeftSlots v Vslots a=realRightSlots c Cslots a) :
    Tendsto (fun N => ((∑ a,typedSingletonDeficit N v c Vslots Cslots a:ℕ):ℝ)/N) atTop (𝓝 0) := by
  let K : ℝ := ∑ a,((∑ i,Vslots i a:ℕ)+(∑ j,Cslots j a:ℕ) : ℕ)
  have hK : Tendsto (fun N : ℕ => K*((1:ℝ)/N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=K)).mul inv_nat_unit_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK (fun _ => by positivity) (fun N => ?_)
  rw [mul_one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold K
  have hh : (((∑ a,typedSingletonDeficit N v c Vslots Cslots a):ℕ):ℝ) ≤
      (((∑ a,((∑ i,Vslots i a:ℕ)+(∑ j,Cslots j a:ℕ))):ℕ):ℝ) := by
    exact_mod_cast typed_rounding_extra_rows_bound N v c Vslots Cslots hv hc he
  simpa only [Nat.cast_sum,Nat.cast_add] using hh

theorem typed_rounding_density
    (v : V→ℝ) (c : C→ℝ) (Vslots : V→A→ℕ) (Cslots : C→A→ℕ)
    (hv : ∀ i,0≤v i) (hc : ∀ j,0≤c j) (he : ∀ a,realLeftSlots v Vslots a=realRightSlots c Cslots a)
    (hV : (∑ i,v i) ≠ 0) :
    Tendsto (fun N => (roundedClauseTotal N c:ℝ)/(roundedVariableTotal N v c Vslots Cslots:ℝ))
      atTop (𝓝 ((∑ j,c j)/(∑ i,v i))) := by
  have hLeft₀ : Tendsto (fun N : ℕ => ∑ i,(typedFloor N v i:ℝ)/N) atTop (𝓝 (∑ i,v i)) :=
    tendsto_finsetSum _ (fun i _ => typed_floor_density v i (hv i))
  have hRight₀ : Tendsto (fun N : ℕ => ∑ j,(typedCeil N c j:ℝ)/N) atTop (𝓝 (∑ j,c j)) :=
    tendsto_finsetSum _ (fun j _ => typed_ceil_density c j (hc j))
  have hLeft : Tendsto (fun N => (roundedVariableTotal N v c Vslots Cslots:ℝ)/N) atTop (𝓝 (∑ i,v i)) := by
    simpa only [roundedVariableTotal,Nat.cast_add,Nat.cast_sum,add_div,Finset.sum_div,add_zero] using
      hLeft₀.add (typed_deficit_density v c Vslots Cslots hv hc he)
  have hRight : Tendsto (fun N => (roundedClauseTotal N c:ℝ)/N) atTop (𝓝 (∑ j,c j)) := by
    simpa only [roundedClauseTotal,Nat.cast_sum,Finset.sum_div] using hRight₀
  refine (hRight.div hLeft hV).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with N hN
  exact div_div_div_cancel_right₀ (show (N:ℝ)≠0 by exact_mod_cast hN.ne') _ _

#print axioms typed_rounding_density
end Response.SATModel.EnergyBridge
