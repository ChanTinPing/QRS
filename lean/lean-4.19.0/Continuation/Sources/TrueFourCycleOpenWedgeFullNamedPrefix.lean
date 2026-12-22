module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeFullWidth
public import TrueFourCycleOpenWedgeNamedCanonicalSum
public import TrueFourCycleNativeLateLongNamedEffectivePrefix
public import TrueFourCycleNativeLateLongEffectivePrefix
public import TrueFourCycleNativeLateLongNamedCanonicalSum
@[expose] public section

/-! The named raw tail is charged once per prescribed face, on
prefixes where the entire declared cone is actually present. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeOpenWedgeFullNamedLossAtPrefix (n : ℕ) (T : Offer) (L v : ℕ)
    (vs : Fin (L+1)↪ℕ) (cfg : OpenWedgeNamedActualCfg n T L v vs)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let G := host g h
  let os := seedDisabledCatalog all G T
  let q := nativeTerminalDepth n
  let seed := conePathCore v vs
  let seen := conePathVertices v vs
  let ban := nativeLongConeBan os seed
  if traceGood (nativeC4Strong n) 0 g h then
    match cfg h with
    | none => 0
    | some (y,_)=> ∑ u : Fin L,
      ((PriorityClockLaw.clockMeasure clockMeasure)
        (namedEffectiveStoppedBraceLoss y.init seed seen ban (Fintype.equivFin _) (Fintype.equivFin _) q
          y.r y.t (y.tau u))).toReal
  else 0

def nativeOpenWedgeFullNamedPrefixMass (n : ℕ) (T : Offer) (L v : ℕ)
    (vs : Fin (L+1)↪ℕ) (cfg : OpenWedgeNamedActualCfg n T L v vs) : ℝ :=
  let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  ∑ h∈Q.outcomes,Q.weight h*nativeOpenWedgeFullNamedLossAtPrefix n T L v vs cfg h

private theorem open_wedge_named_depth_factor (q row : ℕ) (hr : 0<row) :
    2*q+1≤(3*row+1)^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ]
    calc
      2*(q+1)+1 ≤ (2*q+1)*(3*row+1) := by
        have h : 4≤3*row+1 := by omega
        have hh := Nat.mul_le_mul_left (2*q+1) h
        omega
      _ ≤ (3*row+1)^q*(3*row+1) := Nat.mul_le_mul_right _ ih

set_option maxHeartbeats 16000000 in
theorem eventually_native_open_wedge_full_named_prefix_le_paid_plus_supported_raw :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (L v : ℕ) (vs : Fin (L+1)↪ℕ)
      (cfg : OpenWedgeNamedActualCfg n T L v vs),L≤2*nativeTerminalDepth n+1 →
      let g := physicalCompleteGraph n
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) g
      let ok := bareSeed (host g) (fun h=>decide (traceGood (nativeC4Strong n) 0 g h))
        ((conePathCore v vs).erase (conePathClosure vs))
      nativeOpenWedgeFullNamedPrefixMass n T L v vs cfg≤
        nativeOpenWedgeNamedPrefixMass n T L v vs cfg +
          prob Q ok*actualNativeLongRawCost n := by
  classical
  filter_upwards [eventually_canonical_native_C4_handoff,eventually_ge_atTop (1:ℕ),native_terminal_integer_bounds] with n hPhys hn hInt
  intro T L v vs cfg hL g Q ok
  let all := physicalCompleteOffers n
  let H := lowerCommonSteps n
  let seed := conePathCore v vs
  let seen := conePathVertices v vs
  let q := nativeTerminalDepth n
  let cost := actualNativeLongRawCost n
  have hCost : 0≤cost := by unfold cost actualNativeLongRawCost; positivity
  unfold nativeOpenWedgeFullNamedPrefixMass nativeOpenWedgeNamedPrefixMass
  change (∑ h∈Q.outcomes,Q.weight h*nativeOpenWedgeFullNamedLossAtPrefix n T L v vs cfg h)≤
    (∑ h∈Q.outcomes,Q.weight h*_) + prob Q ok*cost
  unfold prob
  rw [Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro h hh
  rw [mul_assoc,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
  let G := host g h
  let V := conePathClosure vs::G
  let os := seedDisabledCatalog all G T
  let ban := nativeLongConeBan os seed
  by_cases hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h
  · have hEnd : nativeC4Strong n H G := by
      simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hGood
    have hG : NativeTerminalEndpoint n nativeC4CutA all G :=
      (hPhys _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
    unfold nativeOpenWedgeFullNamedLossAtPrefix openWedgeNamedPrefixMarkerEvent
    dsimp only
    simp only [ite_eq_left hGood]
    cases hc : cfg h with
    | none =>
      simp only [measure_empty,ENNReal.toReal_zero,Finset.sum_const_zero,zero_add]
      exact mul_nonneg (show 0≤bit (ok h) by cases (ok h) <;> simp [bit]) hCost
    | some Y =>
      obtain ⟨y,dummy⟩ := Y
      simp only
      have hSeed : seed.erase (conePathClosure vs)⊆G.toFinset := by
        intro e he
        obtain ⟨hne,hSeed'⟩ := Finset.mem_erase.mp he
        change e∈conePathCore v vs at hSeed'
        rw [←y.induced] at hSeed'
        have hV := (Finset.mem_filter.mp hSeed').1
        rw [List.toFinset_cons] at hV
        exact (Finset.mem_insert.mp hV).resolve_left hne
      have hOK : ok h=true := by
        simp only [ok,bareSeed,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨hGood,hSeed⟩
      rw [hOK]
      simp only [bit,ite_true,one_mul]
      let hw : ∀ t∈os.toFinset,Eligible V t := fun t ht=>y.init t (List.mem_toFinset.mp ht)
      let hw₀ : ∀ t∈os.toFinset,Eligible G t :=
        fun t ht=>seed_disabled_catalog_eligible all G T t (List.mem_toFinset.mp ht)
      have hSub : os.toFinset⊆(suffixCatalog all G).toFinset := by
        intro U hU
        exact List.mem_toFinset.mpr ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hU)).1
      have hW₀ := real_endpoint_physical_subcatalogue_width hG native_c4_cut_a_pos.le hn os.toFinset hw₀ hSub
      have hW := closure_full_catalogue_width G (conePathClosure vs) os.toFinset hw₀ hw _ hW₀
      let row := sharedUpperRows n
      let raw := 6*(6*(row:ℝ))^q/(q.factorial:ℝ)
      have hRaw : 0≤raw := by unfold raw; positivity
      have hSum := Finset.sum_le_sum (s:=Finset.univ) (fun j (_ : j∈(Finset.univ : Finset (Fin L)))=>
        actual_named_effective_raw_complement y.init seed seen ban y.canonical y.induced y.hBan
          (Fintype.equivFin _) (Fintype.equivFin _) q row y.r y.t
          (fun j=>(y.roots j).1) (fun j=>(y.roots j).2.1) y.singleFocus hw
          (fun t ht=>y.init t ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp ht)).1) hW y.width (y.tau j))
      refine hSum.trans ?_
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      apply add_le_add_right
      have hC := hL.trans (open_wedge_named_depth_factor q row hInt.2.2.2.1)
      have hCR : (L:ℝ)≤(3*(row:ℝ)+1)^q := by exact_mod_cast hC
      exact mul_le_mul_of_nonneg_right hCR hRaw
  · unfold nativeOpenWedgeFullNamedLossAtPrefix openWedgeNamedPrefixMarkerEvent
    dsimp only
    simp only [ite_eq_right hGood]
    simp only [measure_empty,ENNReal.toReal_zero,Finset.sum_const_zero,zero_add]
    exact mul_nonneg (show 0≤bit (ok h) by cases (ok h) <;> simp [bit]) hCost

end
end JSP960.TrueFourCycle

