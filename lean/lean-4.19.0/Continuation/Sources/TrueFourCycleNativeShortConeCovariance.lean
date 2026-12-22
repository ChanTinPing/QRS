module

public import TrueFourCycleNativePreStableConeCovariance
public import TrueFourCycleNativeEffectivePortDepthTail
public import TrueFourCycleNativeDeclaredBraceTelescope
public import TrueFourCycleEffectivePassivePathCovariance
@[expose] public section

/-! Short open cone: ordered native active/passive readout compared with
the **heterogeneous** measured effective path, after summing its pivots.
The independent passive factor is extracted only from the packed law. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L m dOrd : ℕ}

def effectivePassiveConeMoment
    (μ : Fin L→Measure ℝ) (ν : EffectivePathLifeKey L→Measure ℝ)
    (ρ : Measure ℝ) (t s u : ℝ) : ℝ :=
  let P := (Measure.pi μ).prod (Measure.pi ν)
  (∫ y,pathBoolWeight (decide (u<y)) ∂ρ) *
    (∑ k : Fin (L+1),∑ l : Fin (L+1),((-1:ℝ)^k.val*(-1:ℝ)^l.val)*
      ((P (EffectiveJointProbeEvent k.val l.val t s)).toReal -
        (P (EffectiveLeftProbeEvent k.val t)).toReal*(P (EffectiveRightProbeEvent l.val s)).toReal))

theorem effective_passive_alive_measurable (u : ℝ) :
    Measurable (fun y : ℝ=>pathBoolWeight (decide (u<y))) := by
  have h : (fun y : ℝ=>pathBoolWeight (decide (u<y))) = effectiveProbeEventWeight (Ioi u) := by
    funext y
    by_cases hy : u<y <;> simp [pathBoolWeight,effectiveProbeEventWeight,hy]
  rw [h]
  exact effective_event_weight_measurable measurableSet_Ioi

theorem effective_mapped_passive_cone_moment
    {X : Type*} [MeasurableSpace X] (P : Measure X)
    (μ : Fin L→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t s u : ℝ)
    (pack : X→EffectiveProbeTape L×ℝ)
    (hpack : MeasurePreserving pack P (((Measure.pi μ).prod (Measure.pi ν)).prod ρ)) :
    let F (x : X) := effectivePathLeftRead t (pack x).1
    let G (x : X) := effectivePathRightRead s (pack x).1
    let H (x : X) := pathBoolWeight (decide (u<(pack x).2))
    (∫ x,F x*(G x*H x) ∂P)-(∫ x,F x ∂P)*(∫ x,G x*H x ∂P) =
      effectivePassiveConeMoment μ ν ρ t s u := by
  dsimp only
  let h (y : ℝ) := pathBoolWeight (decide (u<y))
  let f := effectivePathLeftRead (L:=L) t
  let g := effectivePathRightRead (L:=L) s
  let Q := (Measure.pi μ).prod (Measure.pi ν)
  have hh : Measurable h := effective_passive_alive_measurable u
  have hf : Measurable f := effective_left_read_measurable t
  have hg : Measurable g := effective_right_read_measurable s
  have hTriple := effective_integral_under_measure_preserving hpack
    (fun z=>f z.1*g z.1*h z.2) (((hf.mul hg).comp measurable_fst).mul (hh.comp measurable_snd))
  have hProduct := effective_integral_under_measure_preserving hpack
    (fun z=>g z.1*h z.2) ((hg.comp measurable_fst).mul (hh.comp measurable_snd))
  have hLeft := effective_integral_under_measure_preserving hpack
    (fun z=>f z.1) (hf.comp measurable_fst)
  have hLeft' : (∫ z : EffectiveProbeTape L×ℝ,f z.1 ∂Q.prod ρ)=∫ z,f z ∂Q := by
    simpa using integral_prod_mul (μ:=Q) (ν:=ρ) f (fun _=>(1:ℝ))
  rw [hLeft'] at hLeft
  have hR₁ : (∫ y : EffectiveProbeTape L×ℝ,f y.1*g y.1*h y.2 ∂Q.prod ρ) =
      (∫ x,f x*g x ∂Q)*(∫ y,h y ∂ρ) :=
    integral_prod_mul (μ:=Q) (ν:=ρ) (fun a=>f a*g a) h
  have hR₂ : (∫ y : EffectiveProbeTape L×ℝ,g y.1*h y.2 ∂Q.prod ρ) =
      (∫ x,g x ∂Q)*(∫ y,h y ∂ρ) := integral_prod_mul (μ:=Q) (ν:=ρ) g h
  have hTriple' := hTriple.trans hR₁
  have hProduct' := hProduct.trans hR₂
  change (∫ x,f (pack x).1*(g (pack x).1*h (pack x).2) ∂P)-
    (∫ x,f (pack x).1 ∂P)*(∫ x,g (pack x).1*h (pack x).2 ∂P)=_
  have hAssoc : (∫ x,f (pack x).1*(g (pack x).1*h (pack x).2) ∂P) =
      ∫ x,f (pack x).1*g (pack x).1*h (pack x).2 ∂P := by simp_rw [mul_assoc]
  rw [hAssoc,hTriple',hLeft,hProduct']
  unfold effectivePassiveConeMoment
  have hCov := effective_finite_path_covariance_expansion t s μ ν
  change _-(∫ x,f x ∂Q)*((∫ x,g x ∂Q)*(∫ y,h y ∂ρ)) =
    (∫ y,h y ∂ρ)*_ 
  rw [←hCov]
  ring

def nativeEffectiveConeDepthBad (ban : Finset Offer) (a : ℕ)
    (sp : Fin (L+1)→HostEdge g) (ri : Fin L→HostEdge g) (clos : HostEdge g) :
    Set (EffectiveScopedBase g os B ban→ℝ) :=
  {x | ∃ e,nativeUsedConePort sp ri clos e ∧
    RawReach (effectivePortClock ban x e) catalog nextCall a (outsideSingleCall ban B e) 2}

theorem native_cone_depth_bad_measure_le
    (ban : Finset Offer) (D : ℕ)
    (hV : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (hX : ∀ e,((physicalCatalog g (trimOffers os ban).toFinset hV).offers e).card≤D)
    (a : ℕ) (sp : Fin (L+1)→HostEdge g) (ri : Fin L→HostEdge g) (clos : HostEdge g) :
    (PriorityClockLaw.clockMeasure clockMeasure) (nativeEffectiveConeDepthBad (os:=os) (B:=B) ban a sp ri clos)≤
      (((2*L+2)*(3*D)^a : ℕ):ℝ≥0∞)*(a.factorial:ℝ≥0∞)⁻¹ := by
  classical
  let e : Fin (2*L+2) ≃ ((Fin (L+1)⊕Fin L)⊕Unit) :=
    Fintype.equivOfCardEq (by simp; omega)
  let p : Fin (2*L+2)→HostEdge g := Sum.elim (nativePathPort sp ri) (fun _=>clos) ∘ e
  have hT := actual_effective_ports_private_raw_tail (B:=B) ban D hV hX p a
  apply (measure_mono _).trans hT
  rintro x ⟨f,hf,hReach⟩
  have hex : ∃ i,p i=f := by
    rcases hf with ⟨i,rfl⟩|⟨i,rfl⟩|rfl
    · exact ⟨e.symm (.inl (.inl i)),by simp [p,nativePathPort]⟩
    · exact ⟨e.symm (.inl (.inr i)),by simp [p,nativePathPort]⟩
    · exact ⟨e.symm (.inr ()),by simp [p]⟩
  obtain ⟨i,hi⟩ := hex
  exact ⟨i,by simpa only [hi] using hReach⟩

set_option maxHeartbeats 22000000 in
theorem actual_short_cone_pivots_compare_effective [Fintype Root]
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i) (hL : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hτi : Function.Injective τ) (hBan : ∀ U∈os,U∈ban↔∃ j,(τ j).val=U)
    (sp : Fin (L+1)→HostEdge g) (ri : Fin L→HostEdge g)
    (hSp : ∀ i,(sp i).val=coneSpoke v xs i) (hRi : ∀ i,(ri i).val=coneRim xs i)
    (clos : HostEdge g) (hC : clos.val=conePathClosure xs)
    (r : Fin 3→Call Root g os B)
    (hF₀ : (physicalCall (r 0)).focus={coneSpoke v xs 0})
    (hF₁ : (physicalCall (r 1)).focus={coneSpoke v xs (Fin.last L)})
    (hF₂ : (physicalCall (r 2)).focus={clos.val})
    (hP : ∀ i,(r i).parent=none) (hSup : ∀ i,supportedFocus (r i))
    (d q : ℕ) (hq : d+1+L≤q) (t : Fin 3→ℝ) (ht : ∀ i,t i≤1)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin dOrd) :
    let W : Measure (ScopeKeys g os B ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let P : Measure ( (EffectiveScopedBase g os B ban→ℝ)) := PriorityClockLaw.clockMeasure clockMeasure
    let ν (i : EffectivePathLifeKey L) :=
      nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d (nativePathPort sp ri i)
    let ρ := nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d clos
    |(1/2:ℝ)*(∑ u : EffectiveScopedBase g os B ban,
      ∫ x,declaredEffectiveCoreBrace ban phys localOrd q r t u x ∂W) -
      effectivePassiveConeMoment (fun _=>clockMeasure) ν ρ (t 0) (t 1) (t 2)| ≤
      4*(P (nativeEffectiveConeDepthBad (os:=os) (B:=B) ban (d+1) sp ri clos)).toReal := by
  classical
  intro W P ν ρ
  let I := EffectiveScopedBase g os B ban
  let bad := nativeEffectiveConeDepthBad (os:=os) (B:=B) ban (d+1) sp ri clos
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : IsProbabilityMeasure P := by unfold P PriorityClockLaw.clockMeasure; infer_instance
  let pack := nativeEffectiveConePortPack (B:=B) ban d τ sp ri clos
  have hpack := native_effective_cone_port_pack_preserves (B:=B) ban d τ sp ri clos hτi
    (native_path_port_injective v xs hV sp ri hSp hRi)
    (native_closure_separate_from_every_path_port v xs hV hL sp ri hSp hRi clos hC)
  let F (x : I→ℝ) := nativeEffectivePathRead ban q (r 0) (t 0) x
  let G (x : I→ℝ) := nativeEffectivePathRead ban q (r 1) (t 1) x
  let H (x : I→ℝ) := nativeEffectivePathRead ban q (r 2) (t 2) x
  let F' (x : I→ℝ) := effectivePathLeftRead (t 0) (pack x).1
  let G' (x : I→ℝ) := effectivePathRightRead (t 1) (pack x).1
  let H' (x : I→ℝ) := pathBoolWeight (decide (t 2<(pack x).2))
  have hEq : ∀ᵐ x ∂P,x∉bad→F x=F' x∧G x=G' x∧H x=H' x := by
    filter_upwards [native_effective_cone_pack_bits_off_raw_depth_failure hinit ban v xs hV hL τ hτ hBan
      sp ri hSp hRi clos hC r hF₀ hF₁ hF₂ hP hSup d q hq t ht] with x hx hBad
    exact hx (fun e he hReach=>hBad ⟨e,he,hReach⟩)
  have hf : Measurable F := native_effective_path_read_measurable ban q (r 0) (t 0)
  have hg : Measurable G := native_effective_path_read_measurable ban q (r 1) (t 1)
  have hh : Measurable H := native_effective_path_read_measurable ban q (r 2) (t 2)
  have hf' : Measurable F' := (effective_left_read_measurable _).comp (measurable_fst.comp hpack.measurable)
  have hg' : Measurable G' := (effective_right_read_measurable _).comp (measurable_fst.comp hpack.measurable)
  have hh' : Measurable H' := (effective_passive_alive_measurable (t 2)).comp
    (measurable_snd.comp hpack.measurable)
  have bf : ∀ x,F x∈Icc (0:ℝ) 1 := native_effective_path_read_unit ban q (r 0) (t 0)
  have bg : ∀ x,G x∈Icc (0:ℝ) 1 := native_effective_path_read_unit ban q (r 1) (t 1)
  have bh : ∀ x,H x∈Icc (0:ℝ) 1 := native_effective_path_read_unit ban q (r 2) (t 2)
  have bf' : ∀ x,F' x∈Icc (0:ℝ) 1 := by
    intro x; unfold F' effectivePathLeftRead pathBoolWeight; dsimp only; split <;> simp
  have bg' : ∀ x,G' x∈Icc (0:ℝ) 1 := by
    intro x; unfold G' effectivePathRightRead pathBoolWeight; dsimp only; split <;> simp
  have bh' : ∀ x,H' x∈Icc (0:ℝ) 1 := by
    intro x; unfold H' pathBoolWeight; split <;> simp
  have hBundle {a b : ℝ} (ha : a∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) : a*b∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ha.1 hb.1,((mul_le_of_le_one_left hb.1 ha.2).trans hb.2)⟩
  have hMis := effective_bounded_covariance_mismatch P F (fun x=>G x*H x)
    F' (fun x=>G' x*H' x) hf (hg.mul hh) hf' (hg'.mul hh') bf
      (fun x=>hBundle (bg x) (bh x)) bf' (fun x=>hBundle (bg' x) (bh' x))
  have hSmallF : P {x|F x≠F' x}≤P bad := by
    apply measure_mono_ae
    filter_upwards [hEq] with x hx hMiss
    change F x≠F' x at hMiss
    by_cases hb : x∈bad
    · exact hb
    · exact False.elim (hMiss (hx hb).1)
  have hSmallGH : P {x|G x*H x≠G' x*H' x}≤P bad := by
    apply measure_mono_ae
    filter_upwards [hEq] with x hx hMiss
    change G x*H x≠G' x*H' x at hMiss
    by_cases hb : x∈bad
    · exact hb
    · exact False.elim (hMiss (by rw [(hx hb).2.1,(hx hb).2.2]))
  have hTe := declared_effective_brace_sum_is_native_covariance ban phys localOrd q r t
  have hPe := effective_mapped_passive_cone_moment P (fun _=>clockMeasure) ν ρ
    (t 0) (t 1) (t 2) pack hpack
  rw [hTe]
  change |((∫ x,F x*(G x*H x) ∂P)-(∫ x,F x ∂P)*(∫ x,G x*H x ∂P)) -
    effectivePassiveConeMoment (fun _=>clockMeasure) ν ρ (t 0) (t 1) (t 2)|≤_
  rw [←hPe]
  have hSF := ENNReal.toReal_mono (measure_ne_top P bad) hSmallF
  have hSGH := ENNReal.toReal_mono (measure_ne_top P bad) hSmallGH
  exact hMis.trans (by change _ ≤4*(P bad).toReal; linarith)

end
end JSP960.TrueFourCycle
