module

public import TrueFourCycleThinEmptyFreshComplete
public import TrueFourCycleThinPositiveWholeClockBill
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

private theorem off_thin_empty_fresh_tip_relative
    (N i : ℕ) (hN : 12≤N) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (hg : sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G)
    (e : Edge) (he : e∈G.toFinset) (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (a b : ℕ) (hm : 0<a+b) (side : Bool) (R : ↥(offThinEmptyPortRims G e he hSort side (a+b))) :
    let h := sharedBFLD N i
    let δ := longInjectiveDelta N i
    |((offThinEmptyRimTipSet N G e side a R.val false).card:ℝ)-h|≤δ*h+((a+b+1:ℕ):ℝ) := by
  intro h δ
  let x := offThinEmptyAnchor e side
  let s := offThinEmptyStart e side
  let U := s::R.val
  let B := ({e.1,e.2}:Finset ℕ)∪R.val.dropLast.toFinset
  obtain ⟨hR,hChain,_,_,_⟩ := off_thin_empty_rim_labels G e he hSort (a+b) hm side R
  have hL : U.length=a+b+1 := by simp [U,hR]
  have hA : a<U.length := by omega
  let y := U[a]
  have hY : U[a]?.getD s=y := by simp [y,List.getElem?_eq_getElem hA]
  have hLive := off_thin_chain_actual_neighbors G x U (by omega) hChain y (List.getElem_mem hA)
  let f : CutEdge G := ⟨edge x y,hLive.2⟩
  have hSize : B.card≤a+b+1 := by
    have hB := Finset.card_union_le ({e.1,e.2}:Finset ℕ) R.val.dropLast.toFinset
    have hP : ({e.1,e.2}:Finset ℕ).card≤2 := by
      simpa only [Finset.card_singleton] using Finset.card_insert_le e.1 ({e.2}:Finset ℕ)
    have hI : R.val.dropLast.toFinset.card≤a+b-1 :=
      (List.toFinset_card_le (l:=R.val.dropLast)).trans (by rw [List.length_dropLast,hR])
    change B.card≤_ at hB
    omega
  have h := (off_thin_actual_tip_width N i hN G hG hg f B).1
  unfold offThinEmptyRimTipSet
  change |(((offFreshIncidentOffers _ (edge x (U[a]?.getD s)).1 (edge x (U[a]?.getD s)).2).filter
    (fun τ=>decide (degreeGateThird (canonicalEdge (edge x (U[a]?.getD s)).1
      (edge x (U[a]?.getD s)).2) τ∈B)=false)).card:ℝ)-sharedBFLD N i|≤_
  rw [hY]
  simp only [decide_eq_false_iff_not]
  exact h.trans (add_le_add_right (by exact_mod_cast hSize) _)

private theorem off_thin_empty_two_side_count {U : Bool→Type*} [∀ s,Fintype (U s)]
    (T : (s : Bool)→U s→ℝ) (C h ε β : ℝ)
    (hC : 0≤C) (hh : 0≤h) (_hε : 0≤ε) (hε' : ε≤1) (hβ : 0≤β)
    (hU : ∀ s,|(Fintype.card (U s):ℝ)-C|≤ε*C)
    (hT : ∀ s t,|T s t-h|≤β*h) :
    |(∑ s : Bool,∑ t : U s,T s t)-2*C*h|≤(ε+2*β)*(2*C*h) := by
  have hEach (s : Bool) : |(∑ t : U s,T s t)-C*h|≤(ε+2*β)*(C*h) := by
    have hN : (Fintype.card (U s):ℝ)≤2*C := by
      have H := (abs_le.mp (hU s)).2
      linarith only [H,mul_le_mul_of_nonneg_right hε' hC]
    have hDev : |(∑ t : U s,T s t)-(Fintype.card (U s):ℝ)*h|≤(Fintype.card (U s):ℝ)*(β*h) := by
      rw [←show (∑ _t : U s,h)=(Fintype.card (U s):ℝ)*h from by simp [nsmul_eq_mul],
        ←Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] using
        (Finset.sum_le_sum (s:=(Finset.univ : Finset (U s))) (fun t _=>hT s t))
    have hBias : |(Fintype.card (U s):ℝ)*h-C*h|≤ε*C*h := by
      rw [←sub_mul,abs_mul,abs_of_nonneg hh]
      exact mul_le_mul_of_nonneg_right (hU s) hh
    calc
      _ ≤ |(∑ t : U s,T s t)-(Fintype.card (U s):ℝ)*h|+|(Fintype.card (U s):ℝ)*h-C*h| := by
        convert abs_add_le ((∑ t : U s,T s t)-(Fintype.card (U s):ℝ)*h)
          ((Fintype.card (U s):ℝ)*h-C*h) using 1
        ring
      _ ≤ (2*C)*(β*h)+ε*C*h := add_le_add (hDev.trans (mul_le_mul_of_nonneg_right hN (by positivity))) hBias
      _ = _ := by ring
  rw [←show (∑ _s : Bool,C*h)=2*C*h from by simp [nsmul_eq_mul]; ring,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum (fun s _=>hEach s)).trans_eq (by simp [nsmul_eq_mul]; ring)

/-- Exact same-host relative count of the ordered zero-common
fresh long cell. The nominal width is 2h/(Np), not a seam width. -/
theorem off_thin_empty_fresh_native_card_schedule (r : ℕ) :
    ∃ q : ℕ,∀ᶠ N : ℕ in atTop,∀ i G,offLongRootJointGuard r N i G → ∀ base : Offer,
      let J := longInjectiveMiddleLogCut N 10
      let h := sharedBFLD N i
      let d₀ := (N:ℝ)*sharedBFLp N i
      offThinPositiveRimError N i q≤1 →
      ∀ e∈G.toFinset,∀ a b, max 3 (2*(q+1))≤a+b → a+b≤J → ∀ d>J,
      |(((offThinEmptyCell N d a b G base false).filter (fun z=>z.1=e)).card:ℝ)-
        (2*h/d₀)*h^(a+b)|≤(3*offLongRootGeomError N i q)*((2*h/d₀)*h^(a+b)) := by
  obtain ⟨q,hCount⟩ := off_thin_actual_spoke_rim_count_schedule r
  refine ⟨q,?_⟩
  filter_upwards [hCount,off_long_root_actual_clock_numbers,eventually_ge_atTop (12:ℕ)] with N hCount hNum hN
  intro i G hg base J h d₀ hErr e he a b hm hJ d hd
  let C := h^(a+b)/d₀
  let ε := offThinPositiveRimError N i q
  let β := offThinPositiveTipError N i
  have hG := hg.1.2.2
  have hs := hg.2.1.1
  obtain ⟨h1,hδ,_,_,_,_,_,hInv,_,_⟩ := hNum i hs.1
  have hh : 0<h := zero_lt_one.trans_le h1
  have hd₀ : 0<d₀ := mul_pos (by exact_mod_cast (show 0<N by omega)) (longInjective_density_pos hN hs.1)
  have hsort (f : Edge) (hf : f∈G.toFinset) : f.1<f.2 :=
    (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp hf))).1
  have hE := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hG.subset (List.mem_toFinset.mp he)),List.mem_toFinset.mp he⟩
  have hR (side : Bool) : |((offThinEmptyPortRims G e he hsort side (a+b)).card:ℝ)-C|≤ε*C := by
    let A := offThinEmptyPhysicalPort G e he hsort side
    have H := hCount i G hg A.x A.s A.t (a+b) {e.1,e.2} hsort
      ((le_max_right _ _).trans hm) hJ
    have hCap : (({e.1,e.2}:Finset ℕ).card:ℝ)≤2 := by
      exact_mod_cast (show ({e.1,e.2}:Finset ℕ).card≤2 by
        simpa only [Finset.card_singleton] using Finset.card_insert_le e.1 ({e.2}:Finset ℕ))
    have hJ' : ((a+b+1:ℕ):ℝ)≤((J+3:ℕ):ℝ) := by exact_mod_cast (show a+b+1≤J+3 by omega)
    have hC : 0≤C := by unfold C; positivity
    refine H.trans (mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) hC)
    apply div_le_div_of_nonneg_right _ hh.le
    calc
      _ ≤ 4*((J+3:ℕ):ℝ)*(2*((J+3:ℕ):ℝ)) := by
        gcongr
        push_cast at hJ' ⊢
        linarith only [hJ',hCap,Nat.cast_nonneg (α:=ℝ) J]
      _ = _ := by ring
  have hT (side : Bool) (R : ↥(offThinEmptyPortRims G e he hsort side (a+b))) :
      |((offThinEmptyRimTipSet N G e side a R.val false).card:ℝ)-h|≤β*h := by
    refine (off_thin_empty_fresh_tip_relative N i hN G hG hs e he hsort a b (by omega) side R).trans ?_
    unfold β offThinPositiveTipError
    rw [add_mul,div_mul_cancel₀ _ hh.ne']
    exact add_le_add_right (by exact_mod_cast (show a+b+1≤J+3 by omega)) _
  have hLog := Real.log_nonneg (show 1≤(N:ℝ) by exact_mod_cast (show 1≤N by omega))
  have hε : 0≤ε := by unfold ε offThinPositiveRimError longInjectiveLinkWindowError longInjectiveLinkBaseError longInjectiveDegreeRelative longInjectiveDegreeThreshold; positivity
  have hβ : 0≤β := by unfold β offThinPositiveTipError; positivity
  have hPay := off_thin_empty_two_side_count
    (U:=fun side=>↥(offThinEmptyPortRims G e he hsort side (a+b)))
    (fun side R=>((offThinEmptyRimTipSet N G e side a R.val false).card:ℝ)) C h ε β
    (by unfold C; positivity) hh.le hε hErr hβ (by simpa only [Fintype.card_coe] using hR) hT
  have hCard := off_thin_empty_fresh_card_exact N d a b G e base hsort he hE hG ((le_max_left _ _).trans hm) (by omega)
  rw [hCard,Nat.cast_sum]
  simp only [Nat.cast_sum]
  have hBase : 2*C*h=(2*h/d₀)*h^(a+b) := by unfold C; ring
  rw [←hBase]
  refine hPay.trans (mul_le_mul_of_nonneg_right ?_ (by unfold C; positivity))
  let J' := longInjectiveMiddleLogCut N 11
  let ξ := longInjectiveLinkWindowError N i q J'
  let δ := longInjectiveDelta N i
  have hξ : 0≤ξ := by unfold ξ longInjectiveLinkWindowError longInjectiveLinkBaseError longInjectiveDegreeRelative longInjectiveDegreeThreshold; positivity
  have hJJ : ((J+3:ℕ):ℝ)≤(J':ℝ)+3 := by
    have H : J≤J' := (Nat.le_succ _).trans (off_long_root_actual_clock_room N hN)
    exact_mod_cast (Nat.add_le_add_right H 3)
  have hM : 1≤(J':ℝ)+3 := by linarith only [Nat.cast_nonneg (α:=ℝ) J']
  have hQuad : ((J+3:ℕ):ℝ)^2/h≤((J':ℝ)+3)^2*δ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hJJ _) (by simpa only [one_div] using hInv)
      (inv_nonneg.mpr hh.le) (by positivity)
  have hLin : ((J+3:ℕ):ℝ)/h≤((J':ℝ)+3)^2*δ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (hJJ.trans (by nlinarith only [hM,sq_nonneg ((J':ℝ)+2)]))
      (by simpa only [one_div] using hInv) (inv_nonneg.mpr hh.le) (by positivity)
  have hSmall : δ≤((J':ℝ)+3)^2*δ := le_mul_of_one_le_left hδ (by nlinarith only [hM,sq_nonneg ((J':ℝ)+2)])
  change ξ+8*((J+3:ℕ):ℝ)^2/h+2*(δ+((J+3:ℕ):ℝ)/h)≤3*(ξ+4*((J':ℝ)+3)^2*δ)
  rw [mul_div_assoc]
  linarith only [hQuad,hLin,hSmall,hξ]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
