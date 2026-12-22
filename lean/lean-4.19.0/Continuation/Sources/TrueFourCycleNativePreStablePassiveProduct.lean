module

public import TrueFourCycleNativePreStableConeCovariance
public import TrueFourCycleNativeClosureExactOutside
@[expose] public section

/-! A closure root may be retained without stabilization in the
long-cone active/passive covariance. Its raw bank is disjoint from the
left clip; the right bit and the passive bit may be kept together. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

def nativeClosureBankKeys (ban : Finset Offer) (clos : HostEdge g) :
    Set (EffectiveScopedBase g os B ban) :=
  {k | match k with
    | .inl _ => False
    | .inr (f, _) => f = clos}

theorem native_left_prefix_keys_disjoint_closure
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer) (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (hV : ∀ i,v≠xs i) (hL : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (r : Call Root g os B) (hF : (physicalCall r).focus={coneSpoke v xs 0})
    (hP : r.parent=none) (hSup : supportedFocus r)
    (clos : HostEdge g) (hClos : clos.val=conePathClosure xs)
    (d : ℕ) (hd : d≤L) :
    Disjoint (nativeLeftConePrefixKeys ban r τ d) (nativeClosureBankKeys (B:=B) ban clos) := by
  classical
  let P := actualPresentation Root g os B hinit
  have hPorts := (left_named_cone_call_port_and_admission hinit v xs hV τ hτ r hF hP hSup).1
  rw [Set.disjoint_left]
  intro a hA hB
  cases a with
  | inl U => exact hB
  | inr z =>
    obtain ⟨f,o⟩ := z
    have he : f=clos := hB
    subst f
    obtain ⟨i,hi,hFocus⟩ := hA
    let j : Fin (L+1) := ⟨i,by omega⟩
    have hFj := routed_cone_port_focus_eq_frontier P true v xs (fun j=>(τ j).val) (hPorts j).1
    have hMem : clos.val∈(P.data (leftNamedConeCall r τ j.val)).focus :=
      (physicalFocus_mem_iff _ _).mpr hFocus
    rw [hFj] at hMem
    have hh : clos.val∈coneForwardReach v xs j := hMem
    rw [hClos] at hh
    rcases Finset.mem_union.mp hh with hS|hR
    · exact conePathClosure_not_spoke v xs hV (by
        rw [Finset.mem_singleton] at hS
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hS.symm⟩)
    · obtain ⟨k,_,he⟩ := Finset.mem_image.mp hR
      exact conePathClosure_not_rim xs hL (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,he⟩)

theorem clipped_native_subset_idem {K : Type*} {A B : Set K} (hAB : A⊆B) (x : K→ℝ) :
    clippedNativePrefixTape A (clippedNativePrefixTape B x)=clippedNativePrefixTape A x := by
  classical
  funext i
  by_cases hi : i∈A
  · simp [clippedNativePrefixTape,hi,hAB hi]
  · simp [clippedNativePrefixTape,hi]

theorem native_passive_unchanged_by_clip_covering_closure
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i) (hL : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hBan : ∀ U∈os,U∈ban↔∃ j,(τ j).val=U)
    (clos : HostEdge g) (hClos : clos.val=conePathClosure xs)
    (r : Call Root g os B) (hF : (physicalCall r).focus={clos.val}) (hP : r.parent=none)
    (hSup : supportedFocus r) (q : ℕ) (s : ℝ)
    (D : Set (EffectiveScopedBase g os B ban)) (hD : nativeClosureBankKeys ban clos⊆D)
    (x : EffectiveScopedBase g os B ban→ℝ) :
    nativeEffectivePathRead ban q r s (clippedNativePrefixTape D x)=nativeEffectivePathRead ban q r s x := by
  unfold nativeEffectivePathRead
  rw [actual_routed_closure_exact_outside_port hinit ban _ v xs hV hL τ hτ hBan clos hClos r hF hP hSup q s,
    actual_routed_closure_exact_outside_port hinit ban x v xs hV hL τ hτ hBan clos hClos r hF hP hSup q s]
  exact congrArg pathBoolWeight (same_private_port_clock_same_routed_bit ban _ _ clos q s
    (fun a=>clipped_native_prefix_clock_agrees D x (hD rfl)))

set_option maxHeartbeats 10000000 in
theorem bound_native_covariance_with_clipped_passive
    {K : Type*} [Fintype K] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (A C D : Set K) (hSep : Disjoint A (C∪D))
    (F G H : (K→ℝ)→ℝ)
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H)
    (bF : ∀ x,F x∈Icc (0:ℝ) 1) (bG : ∀ x,G x∈Icc (0:ℝ) 1) (bH : ∀ x,H x∈Icc (0:ℝ) 1)
    (hRetain : ∀ x,H (clippedNativePrefixTape (C∪D) x)=H x) :
    let P : Measure (K→ℝ) := PriorityClockLaw.clockMeasure ν
    |(∫ x,F x*(G x*H x) ∂P)-(∫ x,F x ∂P)*(∫ x,G x*H x ∂P)| ≤
      2*((P {x | F x≠F (clippedNativePrefixTape A x)}).toReal+
        (P {x | G x≠G (clippedNativePrefixTape C x)}).toReal) := by
  intro P
  let : IsProbabilityMeasure P := by unfold P PriorityClockLaw.clockMeasure; infer_instance
  let F' (x : K→ℝ) := F (clippedNativePrefixTape A x)
  let G' (x : K→ℝ) := G (clippedNativePrefixTape C x)
  let W (x : K→ℝ) := G' x*H x
  let V (x : K→ℝ) := G x*H x
  have hClip (S : Set K) : Measurable (clippedNativePrefixTape S) := by
    have hEq : clippedNativePrefixTape S=
        (fun x : K→ℝ=>nativePrefixFill S (fun i : S=>x i.val)) :=
      funext (native_clipped_prefix_is_restrict_then_fill S)
    rw [hEq]
    exact (native_prefix_fill_measurable S).comp (Measurable.of_eval fun j=>measurable_pi_apply j.val)
  have hF' : Measurable F' := hF.comp (hClip A)
  have hG' : Measurable G' := hG.comp (hClip C)
  have hW : Measurable W := hG'.mul hH
  have hV : Measurable V := hG.mul hH
  have hKeep (x : K→ℝ) : W (clippedNativePrefixTape (C∪D) x)=W x := by
    unfold W G'
    rw [clipped_native_subset_idem (Set.subset_union_left (s:=C) (t:=D)),hRetain]
  have hCov := native_clipped_prefix_integral_product A (C∪D) hSep ν F W hF hW
  simp_rw [hKeep] at hCov
  change (∫ x,F' x*W x ∂P)=(∫ x,F' x ∂P)*(∫ x,W x ∂P) at hCov
  have hBound := effective_bounded_covariance_mismatch P F V F' W hF hV hF' hW bF
    (fun x => ⟨mul_nonneg (bG x).1 (bH x).1,
      (mul_le_of_le_one_left (bH x).1 (bG x).2).trans (bH x).2⟩)
    (fun x=>bF (clippedNativePrefixTape A x))
    (fun x=>⟨mul_nonneg (bG (clippedNativePrefixTape C x)).1 (bH x).1,
      (mul_le_of_le_one_left (bH x).1 (bG (clippedNativePrefixTape C x)).2).trans (bH x).2⟩)
  rw [hCov,sub_self,sub_zero] at hBound
  have hM : P {x | V x≠W x}≤P {x | G x≠G' x} := by
    apply measure_mono
    intro x hx he
    apply hx
    change G x*H x=G' x*H x
    rw [he]
  exact hBound.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (ENNReal.toReal_mono (measure_ne_top P _) hM) _) (by norm_num))

end
end JSP960.TrueFourCycle
