module

public import TrueFourCycleNativeRoutedNamedRows
@[expose] public section

/-! Each singleton side of a paid named gate costs Q, even after
the selected ordinary onward branches are removed. The actual
paired child calibration bounds the probability of each removed
first-row acceptance. Two disjoint such rows cost Q². -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 3300000 in
theorem actual_singleton_retained_row_uniform_envelope
    {J : Type*} [Fintype J]
    (hw : ∀ T∈os.toFinset,Eligible g T) (c : Call Root g os B)
    (hSup : supportedFocus c)
    (k : ℕ) (hCap : c.history.back.length+k≤B)
    (terminal : J→List (OfferType os)) (s D β : ℝ)
    (hD : 1024≤D) (hβ : 0≤β) (hβU : β≤2) (hs : s∈Icc (0:ℝ) 1)
    (hAll : let C := physicalCatalog g os.toFinset hw
      ∀ e p,p∈C.offers e→∀ t∈Icc (0:ℝ) 1,
        C.omit (C.depthHit k) e p t≤β*benchmark D t)
    (hQ : (callMass c (k+1) s).toReal≤2*benchmark D s) :
    firstRowPassMass c (retainedSideCatalog (range terminal) c) k s≤
      ENNReal.ofReal (2*2^(Fintype.card J)*benchmark D s) := by
  classical
  have hD0 : 0<D := by linarith
  let v := β^2*paidWindowMass D s
  let w : ℝ≥0∞ := 1-ENNReal.ofReal v
  let M := firstRowPassMass c (retainedSideCatalog (range terminal) c) k s
  have hV := paid_window_small_on_unit hD hs
  have hV0 : 0≤v := mul_nonneg (sq_nonneg _) hV.1
  have hβ2 : β^2≤4 := by nlinarith [mul_nonneg hβ (sub_nonneg.mpr hβU)]
  have hVmax : v≤1/2 := (mul_le_mul hβ2 hV.2 hV.1 (by norm_num : (0:ℝ)≤4)).trans (by norm_num)
  have hWR : (1/2:ℝ)≤w.toReal := by
    unfold w
    rw [ENNReal.toReal_sub_of_le (by simpa using (ENNReal.ofReal_le_ofReal (hVmax.trans (by norm_num : (1/2:ℝ)≤1))))
      ENNReal.one_ne_top,ENNReal.toReal_one,ENNReal.toReal_ofReal hV0]
    linarith
  have hRemoved : ∀ a∈(catalog c).toFinset \ (retainedSideCatalog (range terminal) c).toFinset,
      w≤failMass a k s := by
    intro a ha
    have ha' := List.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1
    have hId := (catalog_mem.mp ha').1
    have hCap' : a.1.history.back.length+k≤B := hId.symm ▸ hCap
    apply retained_removed_factor_lower a k hCap' s D (β^2) hD0 hs (sq_nonneg β)
    intro t ht
    obtain ⟨e',f',hne',hF',hP',he',hf'⟩ := actual_physical_child_pair_from_supported_row hw c hSup a ha'
    have hRoom : k=0∨(nextCall a).history.back.length+(k-1)≤B := by
      by_cases hZ : k=0
      · exact .inl hZ
      · right
        have hh : (nextCall a).history.back.length≤a.1.history.back.length+1 := by
          change ((a.2::a.1.history.back).take B).length≤_
          rw [List.length_take,List.length_cons]
          exact min_le_right _ _
        omega
    exact actual_paired_mass_from_omitted_bounds hw (nextCall a) e' f' a.2 hne' hF' hP' he' hf'
      k hRoom hD0.le hβ ht (fun e p hp=>hAll e p hp t ht)
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hM : M≠⊤ := by
    unfold M firstRowPassMass JSP960.PriorityClockLaw.clockMeasure
    exact measure_ne_top _ _
  have hCM : callMass c (k+1) s≠⊤ := measure_ne_top _ _
  have hPay : (w^(Fintype.card J)*M).toReal≤2*benchmark D s :=
    (ENNReal.toReal_mono hCM (retained_side_row_mass_with_marked_word_budget c terminal k hCap s
      w tsub_le_self hRemoved)).trans hQ
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow] at hPay
  have hScale : (1/2:ℝ)^(Fintype.card J)*M.toReal≤2*benchmark D s :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hWR _) ENNReal.toReal_nonneg).trans hPay
  have hCell : M.toReal≤(2*2^(Fintype.card J))*benchmark D s := by
    have hBase := mul_le_mul_of_nonneg_left hScale (show (0:ℝ)≤2^(Fintype.card J) by positivity)
    rw [←mul_assoc,←mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow,one_mul] at hBase
    exact hBase.trans_eq (by ring)
  change M≤_
  rw [←ENNReal.ofReal_toReal hM]
  exact ENNReal.ofReal_le_ofReal hCell

theorem named_pair_from_two_retained_singleton_envelopes {D t C₁ C₂ : ℝ}
    (hD : 0≤D) (ht : 0≤t) (hC₁ : 0≤C₁) (hC₂ : 0≤C₂)
    (q₁ q₂ : ℝ≥0∞)
    (h₁ : q₁≤ENNReal.ofReal (C₁*benchmark D t))
    (h₂ : q₂≤ENNReal.ofReal (C₂*benchmark D t)) :
    q₁*q₂≤ENNReal.ofReal (C₁*C₂)*weightENN D t := by
  refine (mul_le_mul' h₁ h₂).trans_eq ?_
  rw [weightENN,←ENNReal.ofReal_mul (mul_nonneg hC₁ (benchmark_pos hD ht).le),
    ←ENNReal.ofReal_mul (mul_nonneg hC₁ hC₂)]
  congr 1
  calc
    _ = (C₁*C₂)*benchmark D t^2 := by ring
    _ = _ := by rw [benchmark_sq hD ht,weight]

end
end JSP960.TrueFourCycle

