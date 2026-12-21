module

public import TrueFourCycleNativeTerminalCutCounts
@[expose] public section

/-! Combine the low terminal paid-word probability with the raw
history cutoff at an actual kept endpoint. The only term left here
is the separate annealed high-pair count. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def c4SuffixLabel (T : Finset Offer) (g : Graph) :
    Fin (Fintype.card (OfferType (suffixCatalog T g))) ≃ OfferType (suffixCatalog T g) :=
  (Fintype.equivFin _).symm

theorem c4_suffix_catalog_eligible (T : Finset Offer) (g : Graph) :
    ∀ t∈suffixCatalog T g,Eligible g t := by
  intro t ht
  have h : t∈liveProposals T g := by simpa [suffixCatalog] using ht
  exact (Finset.mem_filter.mp h).2

structure NativeTerminalEndpoint (n : ℕ) (a : ℝ) (T : Finset Offer) (g : Graph) : Prop where
  nodup : g.Nodup
  canonical : Canonical g
  bounded : ∀ e∈g.toFinset,e.2<n
  mass : (g.toFinset.card:ℝ)=lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ)
  covers : ∀ t, Eligible g t → t∈T
  live : ∀ e∈g.toFinset,
    |((edgeHitChoices (liveProposals T g) e).card:ℝ)-lowerCommonD n|≤(n:ℝ)^(-a)*lowerCommonD n
  wheels : wheelGuard n (lowerCommonSteps n) (2^(33+1)-3) (lowerCommonM₀ n)
    ((n:ℝ)^(-a/4)) (lowerCommonSteps n) g

theorem NativeTerminalEndpoint.full_pool {n : ℕ} {a : ℝ} {T : Finset Offer} {g : Graph}
    (h : NativeTerminalEndpoint n a T g) (t : Offer) (ht : Eligible g t) :
    t∈(suffixCatalog T g).toFinset := by
  simp [suffixCatalog,liveProposals,h.covers t ht,ht]

theorem NativeTerminalEndpoint.rows {n : ℕ} {a : ℝ} {T : Finset Offer} {g : Graph}
    (h : NativeTerminalEndpoint n a T g) (ha : 0≤a) (hn : 1≤n) :
    ∀ e,(incidence (suffixCatalog T g).toFinset e).card≤sharedUpperRows n := by
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hδ : (n:ℝ)^(-a)≤1 := by
    rw [←Real.rpow_zero (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn' (neg_nonpos.mpr ha)
  intro e
  by_cases he : e∈g.toFinset
  · have hEq : incidence (suffixCatalog T g).toFinset e=edgeHitChoices (liveProposals T g) e := by
      ext U
      simp [suffixCatalog,incidence,edgeHitChoices,mem_faceEdges]
    have hD0 : 0≤lowerCommonD n := by unfold lowerCommonD actualCodegreeTarget; positivity
    have hE := (abs_le.mp (h.live e he)).2
    have hCeil : 2*lowerCommonD n≤(sharedUpperRows n:ℝ) := Nat.le_ceil _
    rw [hEq]
    exact_mod_cast (show ((edgeHitChoices (liveProposals T g) e).card:ℝ)≤(sharedUpperRows n:ℝ) by
      linarith only [hE,hCeil,mul_le_mul_of_nonneg_right hδ hD0])
  · have hEmpty : incidence (suffixCatalog T g).toFinset e=∅ := by
      apply Finset.eq_empty_of_forall_not_mem
      intro U hU
      obtain ⟨hm,hf⟩ := Finset.mem_filter.mp hU
      exact he (List.mem_toFinset.mpr ((eligible_iff_edges.mp
        (c4_suffix_catalog_eligible T g U (List.mem_toFinset.mp hm))) e (mem_faceEdges.mp hf)))
    rw [hEmpty,Finset.card_empty]
    exact Nat.zero_le _

def nativeTerminalHighSum (n : ℕ) (T : Finset Offer) (g : Graph) : ℝ :=
  let os := suffixCatalog T g
  let lab := c4SuffixLabel T g
  let k := nativeTerminalDepth n
  let ν : Measure (OfferType os×Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  ∑ i,∑ p,(ν (nativeTerminalHighPairEvent (c4_suffix_catalog_eligible T g) lab i k k 38 p)).toReal

def nativeTerminalRepivotSum (n : ℕ) (T : Finset Offer) (g : Graph) : ℝ :=
  let os := suffixCatalog T g
  let lab := c4SuffixLabel T g
  let d := Fintype.card (OfferType os)
  let ν : Measure (RawTwoTape d) := PriorityClockLaw.clockMeasure clockMeasure
  ∑ i : Fin d,∫ x,(c4PhaseRepivot n d g (fun j => (lab j).val) i x)^2 ∂ν

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
theorem eventually_native_terminal_repivot_at_endpoint {a : ℝ} (ha : 0<a) (hThin : a≤2*sharedCutEta) :
    ∀ᶠ n : ℕ in atTop,∀ (T : Finset Offer) (g : Graph), NativeTerminalEndpoint n a T g →
      nativeTerminalRepivotSum n T g≤(n:ℝ)^(193/100:ℝ)+2*nativeTerminalHighSum n T g := by
  have hL := eventually_native_terminal_low_pair_mass ha (by exact hThin)
  have hA := eventual_const_rpow_absorption (c:=4) (a:=(191/100:ℝ)) (b:=(193/100:ℝ)) (by norm_num)
  filter_upwards [hL,native_terminal_integer_bounds,eventually_native_terminal_low_budget ha,
    eventually_native_terminal_raw_after_candidates 20,eventually_native_terminal_cut_counts,hA,
    eventually_ge_atTop (2:ℕ)] with n hL hX hBudget hRaw hCounts hAbs hn
  intro T g hG
  let N := (n:ℝ)
  let os := suffixCatalog T g
  let d := Fintype.card (OfferType os)
  let label : Fin d ≃ OfferType os := c4SuffixLabel T g
  let hinit := c4_suffix_catalog_eligible T g
  let k := nativeTerminalDepth n
  let row := sharedUpperRows n
  let ν : Measure (OfferType os×Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let μ : Measure (RawTwoTape d) := PriorityClockLaw.clockMeasure clockMeasure
  have hRows := hG.rows ha.le (show 1≤n by omega)
  have hCanon : ∀ e∈g.toFinset,e.1<e.2 := fun e he => hG.canonical e (List.mem_toFinset.mp he)
  have hN : 1≤N := by change (1:ℝ)≤(n:ℝ); exact_mod_cast (show 1≤n by omega)
  have hN0 : 0<N := by linarith
  obtain ⟨hD,_,hk,hr0,_,hEnough,_,_,_,_⟩ := hX
  obtain ⟨hEdges,hTri,hDiag⟩ := hCounts T g hG.mass hRows
  have hBadMass : (ν {r | ¬nativeTerminalClockGate k r}).toReal ≤ 2*N^(-20:ℝ) := by
    refine (native_terminal_clock_gate_failure os k row hk hr0 hRows).trans ?_
    have hCap : (os.toFinset.card:ℝ)≤N^3 := hTri.trans
      ((Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (151/100:ℝ)≤3)).trans_eq (Real.rpow_natCast _ 3))
    have hPos : 0≤(6*(row:ℝ))^k/(k.factorial:ℝ) := by positivity
    have hR := mul_le_mul_of_nonneg_right hCap hPos
    have hS : N^3*((6*(row:ℝ))^k/(k.factorial:ℝ))≤N^(-20:ℝ) := hRaw
    rw [mul_div_assoc]
    linarith only [hR,hS]
  have hBad : (g.toFinset.card:ℝ)^2*(ν {r | ¬nativeTerminalClockGate k r}).toReal ≤ 1 := by
    have hPow := pow_le_pow_left₀ (show (0:ℝ)≤g.toFinset.card by positivity) hEdges 2
    apply (mul_le_mul hPow hBadMass ENNReal.toReal_nonneg (by positivity)).trans
    rw [←pow_mul,←Real.rpow_natCast N (2*2),←mul_assoc,mul_comm (N^((2*2:ℕ):ℝ)) 2,
      mul_assoc,←Real.rpow_add hN0]
    have hNeg : (N:ℝ)^(((2*2:ℕ):ℝ)-20)≤(N:ℝ)^(-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have hN2 : 2≤N := by change (2:ℝ)≤(n:ℝ); exact_mod_cast hn
    have h1 : (2:ℝ)*N^(-1:ℝ)≤1 := by rw [Real.rpow_neg_one,←div_eq_mul_inv]; exact (div_le_one hN0).mpr hN2
    exact (mul_le_mul_of_nonneg_left hNeg (by norm_num)).trans h1
  have hSmall (i : Fin d) :
      let high := ∑ p,(ν (nativeTerminalHighPairEvent hinit label i k k 38 p)).toReal
      (∫ x,(c4PhaseRepivot n d g (fun j => (label j).val) i x)^2 ∂μ) ≤
        4*N^(2/5:ℝ)+2*high := by
    intro high
    have hLow :
        (∑ p,(ν (nativeTerminalLowPairEvent hinit label i k k 38 p)).toReal)≤N^(2/5:ℝ) := by
      apply le_trans _ hBudget
      have hWheel : lowerCommonD n=
          wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n) := by
        unfold lowerCommonD actualCodegreeTarget wheelCutDensity wheelCutMass
        rfl
      have hr (e : Edge) (he : e∈g.toFinset) :
          |((edgeHitChoices os.toFinset e).card:ℝ)-
            wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n)|≤
          N^(-a)*wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n) := by
        rw [←hWheel,show os.toFinset=liveProposals T g from by simp [os,suffixCatalog]]
        exact hG.live e he
      have hL' := hL g os hinit d label i k k 38 hG.nodup (Finset.nodup_toList _) hG.full_pool
        hCanon hG.bounded hr hG.wheels (by rw [←hWheel]; linarith) (by rw [←hWheel]; exact hEnough)
        le_rfl row hRows
      rw [←hWheel] at hL'
      unfold nativeTerminalLowBudget
      push_cast at hL'
      exact hL'
    have h := native_terminal_repivot_integral hinit hG.canonical n label i k k 38 row hRows
    have hDn : N^(1/100:ℝ)≤N^(2/5:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have hOn : 1≤N^(2/5:ℝ) := Real.one_le_rpow hN (by norm_num)
    exact h.trans (by linarith only [hLow,hDiag.trans hDn,hBad,hOn])
  have hDsize : (d:ℝ)≤N^(151/100:ℝ) := by
    dsimp [d]
    rw [Fintype.card_coe]
    exact hTri
  unfold nativeTerminalRepivotSum nativeTerminalHighSum
  refine (Finset.sum_le_sum (fun i _ => hSmall i)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,_root_.nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin]
  have hS : (∑ i : Fin d,2*(∑ p,(ν (nativeTerminalHighPairEvent hinit label i k k 38 p)).toReal)) =
      2*(∑ i : Fin d,∑ p,(ν (nativeTerminalHighPairEvent hinit label i k k 38 p)).toReal) := by
    rw [Finset.mul_sum]
  rw [hS]
  apply add_le_add_right
  have hEq : N^(151/100:ℝ)*(4*N^(2/5:ℝ))=4*N^(191/100:ℝ) := by
    rw [←mul_assoc,mul_comm (N^(151/100:ℝ)) 4,mul_assoc,←Real.rpow_add hN0]
    congr 2
    norm_num
  rw [mul_comm (d:ℝ) (N^(2/5:ℝ)),←mul_assoc,mul_comm (4*N^(2/5:ℝ)) (d:ℝ)]
  exact (mul_le_mul_of_nonneg_right hDsize (by positivity)).trans (hEq.le.trans hAbs)

end
end JSP960.TrueFourCycle

