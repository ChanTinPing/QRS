module

-- Source only. Actual degree and off-diagonal codegree, independent of any OFF model.
public import TrueFourCycleAdjacentOpenLocalBoxSupport
public import TrueFourCycleAdjacentOpenLocalBoxNumbers
public import TrueFourCyclePrefixSignedGradientPhysicalRows
public import TerminalDegreeNativeMovingStripeFeasible
public import BookPrivateCavitySameMStaticTrueDegreeGateHostStrongPrefixGuard
public import BookJointSurvivalCanonicalGuard
public import TrueFourCycleEffectiveLinkTimeRecovered
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open scoped Topology Classical BigOperators
noncomputable section

theorem adjacent_local_neighbor_indicator {n : ℕ} (g : Graph) (i j : Fin n) :
    prefixAdjacency g i j=(if j∈adjacentLocalLiveNbr g i then 1 else 0) := by
  simp only [prefixAdjacency,adjacentLocalLiveNbr,Finset.mem_filter,Finset.mem_univ,true_and,
    List.mem_toFinset,canonicalEdge,edge]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem adjacent_local_neighbor_card_real {n : ℕ} (g : Graph) (i : Fin n) :
    ((adjacentLocalLiveNbr g i).card:ℝ)=∑ j,prefixAdjacency g i j := by
  simp_rw [adjacent_local_neighbor_indicator]
  rw [←Finset.sum_filter]
  simp

theorem adjacent_local_pair_card_real {n : ℕ} (g : Graph) (i j : Fin n) :
    (((adjacentLocalLiveNbr g i)∩(adjacentLocalLiveNbr g j)).card:ℝ)=
      signedSquare (prefixAdjacency g) i j := by
  unfold signedSquare
  symm
  calc
    _ = ∑ d : Fin n,if d∈adjacentLocalLiveNbr g i∩adjacentLocalLiveNbr g j then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [prefixAdjacency_symm g x j,adjacent_local_neighbor_indicator,adjacent_local_neighbor_indicator]
      by_cases hi : x∈adjacentLocalLiveNbr g i <;>
        by_cases hj : x∈adjacentLocalLiveNbr g j <;> simp [hi,hj]
    _ = _ := by
      have hI : (Finset.univ.filter (fun d : Fin n => d∈adjacentLocalLiveNbr g i ∧
          d∈adjacentLocalLiveNbr g j))=adjacentLocalLiveNbr g i∩adjacentLocalLiveNbr g j := by
        ext d
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
      simp only [Finset.mem_inter]
      rw [←Finset.sum_filter,hI]
      simp

set_option maxHeartbeats 5000000 in
theorem eventually_adjacent_open_local_box_count_guard {a v : ℝ}
    (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g,degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      let D := lowerCommonD n
      let Q := effectiveLinkPhysicalProfile D 1
      ∀ (c : ℝ),0≤c ∧ c≤1/Real.sqrt (n:ℝ) →
      ∀ (x m : CutEdge g→ℝ),
      (∀ e,x e∈Set.Icc 0 (2*Q)) → (∀ e,m e∈Set.Icc 0 (2*Q)) →
      (∀ e,|x e-m e|≤Q*D^(-(1/4):ℝ)) →
      ∀ i j : Fin n,i≠j →
        (∑ d,|adjacentLocalCentered g x c i d*adjacentLocalCentered g x c d j-
          adjacentLocalCentered g m c i d*adjacentLocalCentered g m c d j|)≤14*D^(-(1/4):ℝ) := by
  have hErr : 0<canonicalBFLError := by
    norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  have hDegN := eventual_const_rpow_absorption (c:=(2:ℝ)) (a:= -canonicalBFLError) (b:=0)
    (by linarith only [hErr])
  filter_upwards [native_moving_stripe_jet_feasible v hv hvε,hDegN,eventually_ge_atTop (12:ℕ)]
    with n hSafe hDegN hN
  intro r g hg D Q c hc x m hx hm hΔ i j hij
  let p := sharedBFLp n (lowerCommonSteps n)
  let ζ := nativeDegreeMovingStripe n (lowerCommonSteps n)
  let A := adjacentLocalLiveNbr (n:=n) g
  have hn₀ : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp : 0<p := native_degree_grid_p_pos hN le_rfl
  have hD : 0<D := zero_lt_one.trans_le (native_moving_stripe_pointwise n hN _ le_rfl).1
  obtain ⟨hNodup,_,hGeo⟩ := complete_accepted_geometry hg.1.1.1.2.1
  have hCan : Canonical g := fun e he=>(hGeo e he).1
  obtain ⟨_,_,_,_,_,_,hSmallζ,_,_⟩ := hSafe (lowerCommonSteps n) le_rfl
  change 2200*((n:ℝ)^v)^3*ζ≤1 at hSmallζ
  have hζ₀ : 0≤ζ := (by positivity : 0≤1/Real.sqrt D).trans
    (native_moving_stripe_pointwise n hN _ le_rfl).2.2.2.1
  have hBase : 1≤((n:ℝ)^v)^3 := by
    have hn₁ : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    exact one_le_pow₀ (Real.one_le_rpow hn₁ hv.le)
  have hζ : ζ≤1 := by nlinarith only [hSmallζ,mul_le_mul_of_nonneg_right hBase hζ₀]
  have hRoot : (n:ℝ)*p=Real.sqrt n*Real.sqrt D := by
    change (n:ℝ)*p=Real.sqrt n*Real.sqrt ((n:ℝ)*p^2)
    rw [Real.sqrt_mul hn₀.le,Real.sqrt_sq hp.le,←mul_assoc,Real.mul_self_sqrt hn₀.le]
  have hDeg (u : Fin n) : ((A u).card:ℝ)≤3*Real.sqrt n*Real.sqrt D := by
    have hh : |(degree g u.val:ℝ)-(n:ℝ)*p|≤2*(n:ℝ)^(-canonicalBFLError)*((n:ℝ)*p) := le_of_not_gt (fun H=>hg.1.1.2.2 ⟨u.val,Finset.mem_range.mpr u.isLt,le_rfl,H.le⟩)
    have hBound : 2*(n:ℝ)^(-canonicalBFLError)≤1 := by
      simpa only [Real.rpow_zero] using hDegN
    change ((adjacentLocalLiveNbr g u).card:ℝ)≤_
    rw [adjacent_local_neighbor_card_real,prefixAdjacency_row g hNodup hCan
      (fun e he=>(hGeo e he).2) u]
    have H := mul_le_mul_of_nonneg_right hBound (mul_nonneg hn₀.le hp.le)
    rw [hRoot] at hh H
    nlinarith only [(abs_le.mp hh).2,H,Real.sqrt_nonneg (n:ℝ),Real.sqrt_nonneg D]
  have hPair : ((A i∩A j).card:ℝ)≤2*D := by
    have h := le_of_not_gt (fun H=>hg.2 (Or.inl ⟨i,j,hij,H⟩))
    change |((allPairWedges (physicalCompleteOffers n) g (canonicalEdge i.val j.val)).card:ℝ)-D|≤ζ*D at h
    change (((adjacentLocalLiveNbr g i)∩(adjacentLocalLiveNbr g j)).card:ℝ)≤_
    rw [adjacent_local_pair_card_real,prefixAdjacency_square g hij]
    nlinarith only [(abs_le.mp h).2,mul_le_mul_of_nonneg_right hζ hD.le]
  have hQ : 0≤Q ∧ Q*Real.sqrt D≤1 := by
    unfold Q effectiveLinkPhysicalProfile
    have hD' : 0<1+2*D*(1:ℝ) := by positivity
    refine ⟨by positivity,?_⟩
    rw [mul_comm,←mul_div_assoc,mul_one,div_le_one (Real.sqrt_pos.mpr hD')]
    exact Real.sqrt_le_sqrt (by linarith only [hD])
  have hρ : 0≤D^(-(1/4):ℝ) := Real.rpow_nonneg hD.le _
  have H := adjacent_open_local_box_gram_bound A (adjacentLocalCentered g x c)
    (adjacentLocalCentered g m c) c (2*Q) (Q*D^(-(1/4):ℝ)) hc.1
    (mul_nonneg (by norm_num) hQ.1) (mul_nonneg hQ.1 hρ)
    (adjacent_local_live_nbr_symm g) (adjacent_local_centered_absolute g x hc.1 hx)
    (adjacent_local_centered_absolute g m hc.1 hm) (adjacent_local_same_center_diff g x m c _ hΔ) i j
  exact adjacent_open_local_box_gram_numeric hn₀ hD hc hQ hρ
    ⟨by positivity,hDeg i⟩ ⟨by positivity,hDeg j⟩ ⟨by positivity,hPair⟩ H

#print axioms eventually_adjacent_open_local_box_count_guard
end
end JSP960.TrueFourCycle
