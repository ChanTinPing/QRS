module

public import TrueFourCycleNonincidentLiteralLimit
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookPrivateCavity FirstRead
open JSP960.CodegreeMomentAssembly MeasureTheory Set
open JSP960.BookJointSurvival.Timeline
open Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section

local instance : Countable Offer :=
  Function.Injective.countable (f:=fun a : Offer => (a.a,a.b,a.c))
    (by intro a b h; cases a; cases b; simp_all)

theorem opened_order_variable_measurable_fibers
    {Ω : Type*} [MeasurableSpace Ω] (os : List Offer) (get : Ω→Offer→ℝ)
    (hGet : ∀ T,Measurable fun x=>get x T) (s : Ω→ℝ) (hs : Measurable s) :
    MeasurableFibers (fun x=>openedOrder os (get x) (s x)) := by
  classical
  let J := Fin os.length
  let key : J→Offer := os.get
  let tape (x : Ω) : (J⊕(J×J))→Bool := fun j=>match j with
    | .inl i => decide (get x (key i)≤s x)
    | .inr ij => decide (get x (key ij.1)≤get x (key ij.2))
  have hTape : MeasurableFibers tape := by
    intro v
    simp only [funext_iff,Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    cases j with
    | inl i =>
      cases h : v (Sum.inl i)
      · simpa [tape,h] using measurableSet_lt hs (hGet (key i))
      · simpa [tape,h] using measurableSet_le (hGet (key i)) hs
    | inr ij =>
      cases h : v (Sum.inr ij)
      · simpa [tape,h] using measurableSet_lt (hGet (key ij.2)) (hGet (key ij.1))
      · simpa [tape,h] using measurableSet_le (hGet (key ij.1)) (hGet (key ij.2))
  let out (v : (J⊕(J×J))→Bool) := (((List.finRange os.length).filter
    (fun j=>v (.inl j))).mergeSort (fun i j=>v (.inr (i,j)))).map key
  have hEq (x : Ω) : out (tape x)=openedOrder os (get x) (s x) := by
    have hList : (List.finRange os.length).map key=os := by
      exact List.map_get_finRange os
    have hTrans : (((List.finRange os.length).filter
        (fun j=>decide (get x (key j)≤s x))).map key) =
      os.filter (fun T=>decide (get x T≤s x)) := by
      exact (List.filter_map (l:=List.finRange os.length) (f:=key) (p:=fun T=>decide (get x T≤s x))).symm.trans (by rw [hList])
    unfold out openedOrder
    simp only [tape]
    rw [List.map_mergeSort (s:=fun A B=>decide (get x A≤get x B)) (by intros; rfl),hTrans]
  have hh := hTape.comp out
  rw [show out ∘ tape=(fun x=>openedOrder os (get x) (s x)) from funext hEq] at hh
  exact hh

/-- Measurability of the real cutoff survival profile, with the exact
physical sorted lists and a single product-clock law. -/
theorem native_cutoff_survival_profile_measurable
    (g : Graph) (full roster : List Offer) (e : Edge) :
    Measurable (fun s : ℝ=>
      ((PriorityClockLaw.clockMeasure clockMeasure)
        {x : OfferType full→ℝ | e∈(scan g (openedOrder roster (forwardNamedPrio x) s)).1}).toReal) := by
  classical
  let μ : Measure (OfferType full→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let Ω := ℝ×(OfferType full→ℝ)
  let get : Ω→Offer→ℝ := fun x=>forwardNamedPrio x.2
  have hGet T : Measurable fun x=>get x T := by
    by_cases h : T∈full.toFinset
    · simpa [get,forwardNamedPrio,h] using!
        (measurable_pi_apply (⟨T,h⟩:OfferType full)).comp measurable_snd
    · simp [get,forwardNamedPrio,h]
  have hE := (opened_order_variable_measurable_fibers roster get hGet
    Prod.fst measurable_fst).event (fun l=>e∈(scan g l).1)
  simpa [μ,get,Function.comp_def] using! (measurable_measure_prodMk_left (ν:=μ) hE).ennreal_toReal

theorem native_nonincident_cell_profile_measurable {n L : ℕ}
    (C : NativeNonincidentRimCell n L) (h : PrefixTrace (lowerCommonSteps n)) :
    Measurable (fun s : ℝ=>nativeNonincidentCellDebt C s h) := by
  classical
  let g := host (physicalCompleteGraph n) h
  let os := nativeNonincidentDoubleMask (suffixCatalog (physicalCompleteOffers n) g)
    C.roots C.A.pivot C.B.pivot
  let off := os.filter fun f=>decide (f≠C.A.pivot ∧ f≠C.B.pivot)
  by_cases hL : C.live⊆within C.roots g.toFinset
  · simpa [g,os,off,nativeNonincidentCellDebt,hL,Real.norm_eq_abs] using
      ((native_cutoff_survival_profile_measurable g os os C.e).sub
        (native_cutoff_survival_profile_measurable g os off C.e)).norm
  · simp [g,nativeNonincidentCellDebt,hL]

/-- A fixed-time estimate valid for every cutoff integrates on the true
IID gate-clock law without any loss. No substitution of a cutoff
depending on this same tape is made. -/
theorem integrate_native_cutoff_uniform_bound (F : ℝ→ℝ) (B : ℝ)
    (_hB : 0≤B) (hF : ∀ s∈Ioc (0:ℝ) 1, F s≤B) :
    (∫⁻ s,ENNReal.ofReal (F s) ∂clockMeasure)≤ENNReal.ofReal B := by
  have hAE : ∀ᵐ s ∂clockMeasure,s∈Ioc (0:ℝ) 1 := by
    unfold clockMeasure
    exact ae_restrict_mem measurableSet_Ioc
  calc
    _ ≤ ∫⁻ s,ENNReal.ofReal B ∂clockMeasure := lintegral_mono_ae
      (hAE.mono fun s hs=>ENNReal.ofReal_le_ofReal (hF s hs))
    _ = _ := by simp


theorem native_nonincident_cell_profile_integrable {n L : ℕ}
    (C : NativeNonincidentRimCell n L) (h : PrefixTrace (lowerCommonSteps n)) :
    Integrable (fun s : ℝ=>nativeNonincidentCellDebt C s h) clockMeasure := by
  classical
  apply (integrable_const (1:ℝ)).mono'
    (native_nonincident_cell_profile_measurable C h).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro s
  let g := host (physicalCompleteGraph n) h
  let os := nativeNonincidentDoubleMask (suffixCatalog (physicalCompleteOffers n) g)
    C.roots C.A.pivot C.B.pivot
  let off := os.filter fun T=>decide (T≠C.A.pivot ∧ T≠C.B.pivot)
  let μ : Measure (OfferType os→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let A : Set (OfferType os→ℝ) := {x | C.e∈(scan g (openedOrder os (forwardNamedPrio x) s)).1}
  let B : Set (OfferType os→ℝ) := {x | C.e∈(scan g (openedOrder off (forwardNamedPrio x) s)).1}
  let : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  have bound (U : Set (OfferType os→ℝ)) : 0≤(μ U).toReal ∧ (μ U).toReal≤1 := by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    have h := ENNReal.toReal_mono (measure_ne_top μ univ)
      (measure_mono (subset_univ U))
    simpa using h
  change ‖if C.live⊆within C.roots g.toFinset then |(μ A).toReal-(μ B).toReal| else 0‖≤1
  split
  · rw [Real.norm_eq_abs,abs_abs]
    apply abs_le.mpr
    constructor <;> linarith [(bound A).1,(bound A).2,(bound B).1,(bound B).2]
  · norm_num

/-- Averaging a cutoff against the true unit clock preserves the weighted
bound even when the observed prefix and the local catalogue vary. -/
theorem annealed_integrate_native_cutoff
    {H : Type*} (Q : OutcomeLaw H) (f : H→ℝ→ℝ) (B : ℝ)
    (hI : ∀ h∈Q.outcomes,Integrable (f h) clockMeasure)
    (hB : ∀ s∈Ioc (0:ℝ) 1,∑ h∈Q.outcomes,Q.weight h*f h s≤B) :
    (∑ h∈Q.outcomes,Q.weight h*(∫ s,f h s ∂clockMeasure))≤B := by
  classical
  have hInt : ∀ h∈Q.outcomes,Integrable (fun s=>Q.weight h*f h s) clockMeasure :=
    fun h hh=>(hI h hh).const_mul _
  calc
    _ = ∫ s,∑ h∈Q.outcomes,Q.weight h*f h s ∂clockMeasure := by
      rw [integral_finsetSum Q.outcomes hInt]
      simp_rw [integral_const_mul]
    _ ≤ ∫ _s : ℝ,B ∂clockMeasure := by
      apply integral_mono_ae (integrable_finsetSum Q.outcomes hInt) (integrable_const B)
      have h : ∀ᵐ s ∂clockMeasure,s∈Ioc (0:ℝ) 1 := by
        unfold clockMeasure
        exact ae_restrict_mem measurableSet_Ioc
      exact h.mono hB
    _ = _ := by simp


theorem nonincident_native_group_fixed_times_expected
    (L J : ℕ) (hL : L≤4) (cells : ∀ n,Finset (NativeNonincidentRimCell n L))
    (hCells : ∀ n,(cells n).card≤J*n^4)
    (p : ℕ→ℝ) (c : ℝ) (hc : 0≤c)
    (hp : ∀ᶠ n in Filter.atTop,0≤p n ∧ p n≤1 ∧ p n≤c*(n:ℝ)^(-(1:ℝ)/2)) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (s : ℝ),s≤1 →
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      let good := fun h : PrefixTrace (lowerCommonSteps n) =>traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h
      (∑ h∈Q.outcomes,Q.weight h*(if good h then
        ∑ X∈cells n,(p n)^(4-L)*nativeNonincidentCellDebt X s h else 0))≤
        2*(J:ℝ)*(81*1521*3^(L+2)*c^(4-L)+6)*((n:ℝ)^(71/50:ℝ)+(n:ℝ)^(-12:ℝ)) := by
  classical
  let δ : ℕ→ℝ := fun n=>(n:ℝ)^(-nativeC4CutA)
  have hδ : ∀ᶠ n in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-nativeC4CutA) :=
    Filter.Eventually.of_forall fun n=>⟨Real.rpow_nonneg (Nat.cast_nonneg n) _,le_rfl⟩
  filter_upwards [eventually_fixed_native_double_marginal,
    eventual_nonincident_native_scales δ native_c4_cut_a_pos hδ,
    native_terminal_integer_bounds,hp,eventually_ge_atTop (1:ℕ)]
    with n hPrice hSc hD hP hn
  intro s hs
  let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  let good := fun h : PrefixTrace (lowerCommonSteps n) =>traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h
  let q := paddedPrefixDensity (nativeTerminalWidth n) (lowerCommonSteps n) n
    (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
  let β := (1+3*(n:ℝ)^(-nativeC4CutA/4))^2
  obtain ⟨hq,_,_,hPool,hQ,hK,hC⟩ := hSc
  obtain ⟨hD₀,_,_,_,_,_,_,_,_,_⟩ := hD
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  have hβ : β≤16 := by
    have hh : (n:ℝ)^(-nativeC4CutA/4)≤1 := by
      rw [←Real.rpow_zero (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN (by linarith [native_c4_cut_a_pos])
    have h0 : 0≤(n:ℝ)^(-nativeC4CutA/4) := Real.rpow_nonneg (by positivity) _
    dsimp [β]
    have hB : 1+3*(n:ℝ)^(-nativeC4CutA/4)≤4 := by linarith
    nlinarith only [h0,hB]
  have hExp := nonincident_native_fixed_group_expected (cells n) Q good n L J (nativeTerminalDepth n)
    hn hL (hCells n) q (p n) c (lowerCommonD n) β hq hP.1 hP.2.1 hc
    hQ hP.2.2 (by linarith) hPool hβ hK hC
    (fun X h=>nativeNonincidentCellDebt X s h) (by
      intro X _
      simpa only [X.liveCard,nativeNonincidentCellDebt] using
        hPrice X.roots X.e X.rim X.live X.liveSub X.rimBound X.rootLive
          X.A X.B X.distinct X.partner₁ X.partner₂ X.opp X.share₁ X.share₂ X.chord₁ X.chord₂
          s hs)
  apply hExp.trans
  let M : ℝ := 81*1521*3^(L+2)*c^(4-L)
  have hM : 0≤M := by dsimp [M]; positivity
  change 2*(J:ℝ)*(M*(n:ℝ)^(71/50:ℝ)+6*(n:ℝ)^(-12:ℝ))≤
    2*(J:ℝ)*(M+6)*((n:ℝ)^(71/50:ℝ)+(n:ℝ)^(-12:ℝ))
  rw [mul_assoc (2*(J:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp₁ := mul_nonneg hM (Real.rpow_nonneg (by positivity : 0≤(n:ℝ)) (-12:ℝ))
  have hp₂ := mul_nonneg (by norm_num : (0:ℝ)≤6)
    (Real.rpow_nonneg (by positivity : 0≤(n:ℝ)) (71/50:ℝ))
  nlinarith only [hp₁,hp₂]

/-- The fixed-time native charge also vanishes after integrating the
true independent unit clock. This is a direct finite Fubini identity,
not substitution of a tape-dependent cutoff into a pointwise bound. -/
theorem native_nonincident_integrated_group_small
    (L J : ℕ) (hL : L≤4)
    (cells : ∀ n,Finset (NativeNonincidentRimCell n L))
    (hCells : ∀ n,(cells n).card≤J*n^4)
    (p : ℕ→ℝ) (c ε : ℝ) (hc : 0≤c) (hε : 0<ε)
    (hp : ∀ᶠ n in Filter.atTop,0≤p n ∧ p n≤1 ∧ p n≤c*(n:ℝ)^(-(1:ℝ)/2)) :
    Tendsto (fun n=>
      prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun h=>decide (ε*(n:ℝ)^(3/2:ℝ)<
          max 0 (∫ s,∑ C∈cells n,(p n)^(4-L)*nativeNonincidentCellDebt C s h ∂clockMeasure))))
      Filter.atTop (nhds 0) := by
  classical
  let M : ℝ := 2*(J:ℝ)*(81*1521*3^(L+2)*c^(4-L)+6)
  let d (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) :=
    max 0 (∫ s,∑ C∈cells n,(p n)^(4-L)*nativeNonincidentCellDebt C s h ∂clockMeasure)
  apply actual_nonincident_rim_error_tendsto d M ε (by dsimp [M]; positivity) hε
    (fun n h=>le_max_left _ _) ?_
  filter_upwards [nonincident_native_group_fixed_times_expected L J hL cells hCells p c hc hp,hp]
    with n hExpected hpN
  let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  let good := fun h : PrefixTrace (lowerCommonSteps n) =>traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h
  let F (h : PrefixTrace (lowerCommonSteps n)) (s : ℝ) :=
    ∑ C∈cells n,(p n)^(4-L)*nativeNonincidentCellDebt C s h
  have hn h s : 0≤F h s := by
    unfold F
    exact Finset.sum_nonneg fun C _=>mul_nonneg (pow_nonneg hpN.1 _)
      (by dsimp only [nativeNonincidentCellDebt]; split <;> positivity)
  have hid (h : PrefixTrace (lowerCommonSteps n)) :
      (if good h then d n h else 0)=∫ s,(if good h then F h s else 0) ∂clockMeasure := by
    by_cases hGood : good h
    · simp only [hGood,ite_true]
      exact max_eq_right (integral_nonneg (f:=F h) (μ:=clockMeasure) (hn h))
    · simp [hGood]
  change (∑ h∈Q.outcomes,Q.weight h*(if good h then d n h else 0)) ≤ _
  simp_rw [hid]
  apply annealed_integrate_native_cutoff Q (fun h s=>if good h then F h s else 0)
  · intro h _
    by_cases hGood : good h
    · simp only [hGood,ite_true,F]
      apply integrable_finsetSum
      exact fun C _=>(native_nonincident_cell_profile_integrable C h).const_mul _
    · simp [hGood]
  · intro s hs
    exact hExpected s hs.2

#print axioms native_nonincident_integrated_group_small
end
end JSP960.TrueFourCycle
