module

-- Source only. Exact degree census for the signed kernel and coarse raw→safe row loss.
public import TrueFourCycleAdjacentOpenLocalBoxCountsCore
public import TrueFourCycleAdjacentOpenActualPowerRates
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators Topology
noncomputable section

theorem eventually_adjacent_open_actual_degree_corridor :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ a : ℝ,∀ g,
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      let N := (n:ℝ)
      let D := lowerCommonD n
      let J := 3*Real.sqrt N*Real.sqrt D
      0≤J ∧ J≤N^(51/100:ℝ) ∧ ∀ u : Fin n,((adjacentLocalLiveNbr g u).card:ℝ)≤J := by
  have ha : 0<canonicalBFLError := by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  have hDegN := eventual_const_rpow_absorption (c:=(2:ℝ)) (a:=-canonicalBFLError) (b:=0) (by linarith)
  have hSize := eventual_const_rpow_absorption (c:=(6:ℝ)) (a:=1/2+sharedCutEta) (b:=51/100)
    (by norm_num [sharedCutEta])
  filter_upwards [hDegN,hSize,eventually_ge_atTop (12:ℕ)] with n hDegN hSize hn
  intro r a g hg N D J
  let p := sharedBFLp n (lowerCommonSteps n)
  have hp : 0<p := native_degree_grid_p_pos hn le_rfl
  have hn₀ : 0<N := by unfold N; exact_mod_cast (show 0<n by omega)
  have hRoot : N*p=Real.sqrt N*Real.sqrt D := by
    change N*p=Real.sqrt N*Real.sqrt (N*p^2)
    rw [Real.sqrt_mul hn₀.le,Real.sqrt_sq hp.le,←mul_assoc,Real.mul_self_sqrt hn₀.le]
  have hp' : p≤2*N^(sharedCutEta-1/2) := by
    have h := (integer_cut_polynomial_corridor sharedCutEta_lower_admissible.1.le
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn).2.1
    change p≤2*N^sharedCutEta/N^(1/2:ℝ) at h
    rwa [mul_div_assoc,←Real.rpow_sub hn₀] at h
  have hJ : J≤N^(51/100:ℝ) := by
    unfold J
    rw [mul_assoc,←hRoot,←mul_assoc]
    refine ((mul_le_mul_of_nonneg_left hp' (show 0≤3*N by positivity)).trans_eq ?_).trans hSize
    calc
      (3*N)*(2*N^(sharedCutEta-1/2))=6*(N^(1:ℝ)*N^(sharedCutEta-1/2)) := by rw [Real.rpow_one];ring
      _=6*N^(1/2+sharedCutEta) := by rw [←Real.rpow_add hn₀]; congr 2;ring
  refine ⟨by unfold J;positivity,hJ,?_⟩
  intro u
  obtain ⟨hNodup,_,hGeo⟩ := complete_accepted_geometry hg.1.1.1.2.1
  have hCan : Canonical g := fun e he=>(hGeo e he).1
  have hh : |(degree g u.val:ℝ)-N*p|≤2*N^(-canonicalBFLError)*(N*p) :=
    le_of_not_gt (fun H=>hg.1.1.2.2 ⟨u.val,Finset.mem_range.mpr u.isLt,le_rfl,H.le⟩)
  have hBound : 2*N^(-canonicalBFLError)≤1 := by simpa only [Real.rpow_zero] using hDegN
  rw [adjacent_local_neighbor_card_real,prefixAdjacency_row g hNodup hCan
    (fun e he=>(hGeo e he).2) u]
  have H := mul_le_mul_of_nonneg_right hBound (mul_nonneg hn₀.le hp.le)
  rw [hRoot] at hh H
  unfold J
  nlinarith only [(abs_le.mp hh).2,H,Real.sqrt_nonneg N,Real.sqrt_nonneg D]

#print axioms eventually_adjacent_open_actual_degree_corridor
end
end JSP960.TrueFourCycle
