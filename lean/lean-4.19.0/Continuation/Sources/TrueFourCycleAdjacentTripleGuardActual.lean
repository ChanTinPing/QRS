module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleAdjacentTripleGuardGeometry
public import TrueFourCycleSharedPaddedCorridor
public import TrueFourCycleNativeTerminalGuards
@[expose] public section

/-! A uniform triple-codegree guard on the same genuine accepted
trace: all triples are covered by an unconditional guarded spread
union, not by multiplying a rooted conditional approximation. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly Filter
open scoped BigOperators Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem probability_le_sum_cover
    {W I : Type*} [Fintype I] (Q : OutcomeLaw W) (P : W→Bool) (F : I→W→Bool)
    (hF : ∀ w, P w=true → ∃ i,F i w=true) :
    prob Q P≤∑ i,prob Q (F i) := by
  classical
  unfold prob
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  refine Finset.sum_le_sum (fun w hw=>mul_le_mul_of_nonneg_left ?_ (Q.weight_nonneg w hw))
  have h0 (i : I) : 0≤bit (F i w) := by unfold bit; split <;> norm_num
  cases h : P w
  · simpa only [h,bit,Bool.false_eq_true,ite_false] using Finset.sum_nonneg (fun i _=>h0 i)
  · obtain ⟨i,hi⟩ := hF w h
    have hle := Finset.single_le_sum (s:=Finset.univ) (fun i _=>h0 i) (Finset.mem_univ i)
    simpa only [h,hi,bit,ite_true] using hle

set_option maxHeartbeats 800000 in
theorem eventually_native_accepted_triple_codegree_tail :
    ∀ᶠ n : ℕ in atTop,
      let g := physicalCompleteGraph n
      let T := physicalCompleteOffers n
      let H := lowerCommonSteps n
      prob (prefixLaw T H g) (fun w=>decide
        (traceGood (nativeC4Strong n) 0 g w ∧
          ∃ r : Fin 3↪Fin n,20≤(tripleNeighbourFinset (host g w) r).card))≤(n:ℝ)^(-6:ℝ) := by
  let a := nativeC4CutA
  let δ (n : ℕ) := (n:ℝ)^(-a)
  have ha := native_c4_cut_a_pos
  have hδ := canonical_row_delta_eventual ha
  have hWidth := eventual_const_rpow_absorption (c:=(60:ℝ)) (a:=0) (b:=(1/500:ℝ)) (by norm_num)
  have hThin := eventual_const_rpow_absorption (c:=(44/10:ℝ))
    (a:=2*sharedCutEta-1) (b:=(-98/100:ℝ)) (by norm_num [sharedCutEta])
  filter_upwards [hWidth,hThin,hδ,eventually_shared_c4_padded_corridor δ (show 0<a/4 by positivity) hδ,
    native_terminal_integer_bounds,eventually_native_c4_base_data,eventually_ge_atTop (12:ℕ)]
    with n hWide hSmall hRate hCorr hInt hBase hn
  intro g T H
  let cap := 60
  let p := paddedPrefixDensity cap H n (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
  let good := nativeC4Strong n
  let Q := prefixLaw T H g
  have hPos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hN : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hCap : (cap:ℝ)≤(n:ℝ)^(1/500:ℝ) := by simpa only [cap,Real.rpow_zero,mul_one] using! hWide
  have hEd := (integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn).1
  have hMass : 0<lowerCommonM₀ n-3*(H:ℝ) := (Real.rpow_pos_of_pos hPos _).trans_le hEd
  have hEll : 0≤lowerCommonEll n := by unfold lowerCommonEll; positivity
  have hTrack := shared_c4_induced_tracker_all_caps cap T g (nativeC4Base n) hBase hMass
  have hG : Canonical g := fun e he=>((completeInitial_mem n e.1 e.2).mp he).1
  have hG' : ∀ e∈g.toFinset,e.1<e.2 := fun e he=>hG e (List.mem_toFinset.mp he)
  have hHG (w : PrefixTrace H) : Canonical (host g w) :=
    fun e he=>hG e (BookSingleSurvival.GlobalRankLaw.host_subset g w e he)
  have hM : 0<lowerCommonM₀ n := by linarith only [hMass,Nat.cast_nonneg (α:=ℝ) H]
  have hp : 0<p := by
    unfold p paddedPrefixDensity
    exact mul_pos (div_pos hMass hM) (Real.exp_pos _)
  have hP2 : (n:ℝ)*p^2≤(44/10:ℝ)*(n:ℝ)^(2*sharedCutEta) := by
    have hPc := (hCorr cap hCap).2.2
    have hD := hInt.2.1
    linarith only [hPc,hD]
  have hS2 : p^2≤(n:ℝ)^(-98/100:ℝ) := by
    have hDiv : p^2 ≤ ((44/10:ℝ) * (n:ℝ)^(2*sharedCutEta))/(n:ℝ) :=
      (le_div_iff₀ hPos).mpr (by rw [mul_comm (p^2) (n:ℝ)]; exact hP2)
    rw [Real.rpow_sub hPos, Real.rpow_one] at hSmall
    exact hDiv.trans (by simpa only [mul_div_assoc] using hSmall)
  have hPt : p≤(n:ℝ)^(-49/100:ℝ) := by
    have hh : p^2≤((n:ℝ)^(-49/100:ℝ))^2 := by
      rw [←Real.rpow_mul_natCast hPos.le, show (-49/100:ℝ)*((2:ℕ):ℝ) = -98/100 by norm_num]
      exact hS2
    nlinarith only [hh,hp,Real.rpow_nonneg hPos.le (-49/100:ℝ)]
  have hU (u : (Fin 3⊕Fin 20)↪Fin n) :
      prob Q (bareSeed (host g) (fun w=>decide (traceGood good 0 g w)) (tripleBookEdges u))≤p^60 := by
    have hCard := triple_book_edges_card u
    have hh := prefix_induced_spread_padded T g good cap H hPos hMass hRate.1 hEll
      hTrack hG' (hCorr cap hCap).1 (tripleBookEdges u) (by rw [hCard])
    rw [hCard] at hh
    exact hh
  let F (u : (Fin 3⊕Fin 20)↪Fin n) : PrefixTrace H → Bool :=
    bareSeed (host g) (fun w=>decide (traceGood good 0 g w)) (tripleBookEdges u)
  have hCover := probability_le_sum_cover Q
    (fun w=>decide (traceGood good 0 g w ∧ ∃ r : Fin 3↪Fin n,20≤(tripleNeighbourFinset (host g w) r).card)) F
    (by
      intro w hw
      obtain ⟨hGd,r,hr⟩ := of_decide_eq_true hw
      obtain ⟨u,hu⟩ := large_triple_neighbour_selects_book (host g w) (hHG w) r hr
      exact ⟨u,by simp [F,bareSeed,hGd,hu]⟩)
  refine hCover.trans ((Finset.sum_le_sum (fun u _=>hU u)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hL : (Fintype.card ((Fin 3⊕Fin 20)↪Fin n):ℝ)≤(n:ℝ)^23 := by
    exact_mod_cast triple_template_carrier_bound n 20
  refine (mul_le_mul hL (pow_le_pow_left₀ hp.le hPt 60) (by positivity) (by positivity)).trans ?_
  rw [←Real.rpow_mul_natCast hPos.le,←Real.rpow_natCast,←Real.rpow_add hPos]
  apply Real.rpow_le_rpow_of_exponent_le hN
  norm_num

end
end JSP960.TrueFourCycle
