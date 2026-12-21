module

public import TrueFourCycleNativePreStableConeTailMass
public import TrueFourCycleNativeDisjointPrefixProduct
public import TrueFourCycleNativeConePackBitAgreement
public import TrueFourCycleEffectiveCovarianceMismatch
@[expose] public section

/-! Per-cone native effective long-length bound *before* port life
stabilization. It concerns the signed sum of all logical pivot terms
through its endpoint covariance, never a union over pivot coordinates. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

theorem native_effective_path_read_measurable [Fintype Root]
    (ban : Finset Offer) (q : ℕ) (r : Call Root g os B) (s : ℝ) :
    Measurable (nativeEffectivePathRead ban q r s) := by
  let I := EffectiveScopedBase g os B ban
  let num : I≃Fin (Fintype.card I) := Fintype.equivFin I
  let e (x : I→ℝ) := x∘num.symm
  have he : Measurable e := measurable_pi_lambda _ (fun _=>measurable_pi_apply _)
  have h := (measurable_routedBraceScore ban num q r s).comp he
  convert h using 1
  funext x
  unfold nativeEffectivePathRead routedBraceScore routedBraceBit e
  have hK : (x∘num.symm)∘num∘realRoutedEffectiveKey (Root:=Root) ban=
      x∘realRoutedEffectiveKey (Root:=Root) ban := by funext z; simp
  simp only [Function.comp_apply]
  exact congrArg (fun w => pathBoolWeight (timed w (realRoutedEffectiveCatalogue ban)
    (realRoutedEffectiveNext ban) q (.inl r) s).2) hK.symm

theorem native_effective_path_read_unit
    (ban : Finset Offer) (q : ℕ) (r : Call Root g os B) (s : ℝ)
    (x : EffectiveScopedBase g os B ban→ℝ) :
    nativeEffectivePathRead ban q r s x∈Icc (0:ℝ) 1 := by
  unfold nativeEffectivePathRead
  cases (timed (x∘realRoutedEffectiveKey ban) (realRoutedEffectiveCatalogue ban)
    (realRoutedEffectiveNext ban) q (.inl r) s).2 <;> simp [pathBoolWeight]

theorem measure_diff_native_read_clipped_le
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hBan : ∀ U∈os,U∈ban↔∃ j,(τ j).val=U)
    (r : Call Root g os B) (hF : (physicalCall r).focus={coneSpoke v xs 0})
    (hP : r.parent=none) (hSup : supportedFocus r)
    (q d : ℕ) (hDL : d≤L) (hDQ : d≤q) (s : ℝ) :
    let I := EffectiveScopedBase g os B ban
    let A := nativeLeftConePrefixKeys ban r τ d
    let f := nativeEffectivePathRead ban q r s
    (PriorityClockLaw.clockMeasure clockMeasure : Measure (I→ℝ))
      {x | f x≠f (clippedNativePrefixTape A x)}≤(d.factorial:ℝ≥0∞)⁻¹ := by
  intro I A f
  have h := true_routed_left_clipped_discrepancy_factorial hinit ban v xs hV τ hτ
    hBan r hF hP hSup q d hDL hDQ s
  apply (measure_mono _).trans h
  intro x hx hEq
  exact hx (congrArg pathBoolWeight hEq)

set_option maxHeartbeats 13000000 in
theorem actual_pre_stable_cone_covariance_le_factorial [Fintype Root]
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hBan : ∀ U∈os,U∈ban↔∃ j,(τ j).val=U)
    (l r : Call Root g os B) (hF : (physicalCall l).focus={coneSpoke v xs 0})
    (hG : (physicalCall r).focus={coneSpoke v xs (Fin.last L)})
    (hP : l.parent=none) (hQ : r.parent=none)
    (hl : supportedFocus l) (hr : supportedFocus r)
    (q d : ℕ) (hd : 2*d≤L) (hDQ : d≤q) (t s : ℝ) :
    let I := EffectiveScopedBase g os B ban
    let ν : Measure (I→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let f := nativeEffectivePathRead ban q l t
    let g := nativeEffectivePathRead ban q r s
    |(∫ x,f x*g x ∂ν)-(∫ x,f x ∂ν)*(∫ x,g x ∂ν)|≤4/(d.factorial:ℝ) := by
  classical
  intro I ν f g
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  let ys := reverseConeLabels xs
  let σ (j : Fin L) := τ j.rev
  let A := nativeLeftConePrefixKeys ban l τ d
  let C := nativeLeftConePrefixKeys ban r σ d
  let f' (x : I→ℝ) := f (clippedNativePrefixTape A x)
  let g' (x : I→ℝ) := g (clippedNativePrefixTape C x)
  have hSep : Disjoint A C := true_routed_opposite_prefix_sets_disjoint hinit ban v xs hV τ hτ l r
    hF hG hP hQ hl hr d hd
  have hFm : Measurable f := native_effective_path_read_measurable ban q l t
  have hGm : Measurable g := native_effective_path_read_measurable ban q r s
  have hClipM (S : Set I) : Measurable (clippedNativePrefixTape S) := by
    have hEq : clippedNativePrefixTape S=
        (fun x : I→ℝ=>nativePrefixFill S (fun i : S=>x i.val)) :=
      funext (native_clipped_prefix_is_restrict_then_fill S)
    rw [hEq]
    exact (native_prefix_fill_measurable S).comp (measurable_pi_lambda _ fun x=>measurable_pi_apply x.val)
  have hBound := effective_bounded_covariance_mismatch ν f g f' g' hFm hGm
    (hFm.comp (hClipM A)) (hGm.comp (hClipM C))
    (native_effective_path_read_unit ban q l t) (native_effective_path_read_unit ban q r s)
    (fun x=>native_effective_path_read_unit ban q l t (clippedNativePrefixTape A x))
    (fun x=>native_effective_path_read_unit ban q r s (clippedNativePrefixTape C x))
  have hProd : (∫ x,f' x*g' x ∂ν)=(∫ x,f' x ∂ν)*(∫ x,g' x ∂ν) :=
    native_clipped_prefix_integral_product A C hSep clockMeasure f g hFm hGm
  rw [hProd,sub_self,sub_zero] at hBound
  have hDL : d≤L := by omega
  have hMf : (ν {x | f x≠f' x})≤(d.factorial:ℝ≥0∞)⁻¹ :=
    measure_diff_native_read_clipped_le hinit ban v xs hV τ hτ hBan l hF hP hl q d hDL hDQ t
  have hσ (j : Fin L) : faceVerts (σ j).val={v,ys j.castSucc,ys j.succ} := by
    rw [show σ j=τ j.rev from rfl,hτ]
    ext z
    simp [ys,Fin.rev_castSucc,Fin.rev_succ,or_comm,or_left_comm]
  have hBan' (U : Offer) (hU : U∈os) : U∈ban↔∃ j,(σ j).val=U := by
    rw [hBan U hU]
    exact ⟨fun ⟨j,hj⟩=>⟨j.rev,by simpa [σ] using hj⟩,fun ⟨j,hj⟩=>⟨j.rev,hj⟩⟩
  have hF' : (physicalCall r).focus={coneSpoke v ys 0} := by simpa [ys,coneSpoke] using hG
  have hMg : (ν {x | g x≠g' x})≤(d.factorial:ℝ≥0∞)⁻¹ :=
    measure_diff_native_read_clipped_le hinit ban v ys (fun i=>hV i.rev) σ hσ hBan'
      r hF' hQ hr q d hDL hDQ s
  have hInf : (d.factorial:ℝ≥0∞)⁻¹≠⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have hReal (S : Set (I→ℝ)) (hS : ν S≤(d.factorial:ℝ≥0∞)⁻¹) :
      (ν S).toReal≤1/(d.factorial:ℝ) := by
    simpa [one_div] using ENNReal.toReal_mono hInf hS
  have h₁ := hReal _ hMf
  have h₂ := hReal _ hMg
  exact hBound.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

end
end JSP960.TrueFourCycle
