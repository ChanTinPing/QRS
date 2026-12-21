module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeCfgLaw
public import TrueFourCycleEffectiveSignedResourceProxyPathFullPassiveTrimRelative
public import TrueFourCycleEffectiveSignedResourceProxyPathNativePassivePacked
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookSingleSurvival.Actual
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 5500000 in
/-- One literal native physical core versus the same ordered word
in the common finite law. All distinct named marks stay on the
same product. Only the passive closing factor is an independent
coordinate. It can be evaluated at the physical zero horizon. -/
theorem effective_proxy_native_word_complete_rebase_relative
    {Root : Type*} {g : Graph} {os : List Offer} {B q n row L v : ℕ}
    {xs : Fin (L+1)↪ℕ} {ban : Finset Offer} {κ : ℝ}
    (y : NativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
      (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ))
    (u : GraphVertex g) (hu : u.val=v)
    (p : Fin (L+1)↪effectivePhysicalSpoke g u)
    (hp : ∀ j,offEndpoint u.val (p j).1.1=xs j)
    (P : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (P e)]
    (d : ℕ) {t s w δ : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1)
    (hw : w∈Icc (0:ℝ) 1) (hδ : 0≤δ)
    (hRel : ∀ port z,z∈Icc (0:ℝ) 1 →
      |offLifetimeTail (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d port) z -
        offLifetimeTail (P port) z|≤δ*offLifetimeTail (P port) z)
    (hPow : (1+δ)^(Fintype.card (EffectivePathLifeKey L))≤2) :
    let μ := fun _ : Fin L=>clockMeasure
    let A := fun j=>nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d
      (nativePathPort y.spoke y.rim j)
    let R := effectiveLabelPathLifetimes p (fun e=>P e.1) (effectiveProxyFullRimLaw g u P)
    let e := P y.e₂
    let x := offLifetimeTail e w
    let C := Fintype.card (EffectivePathLifeKey L)
    let K := 2*(C:ℝ)*δ*(1+δ)+2*δ
    let ε := 2*(C:ℝ)*δ
    |effectivePassiveConeMoment μ A
        (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d y.e₂) t s w -
        x*effectiveProxyPathCovariance μ R t s|≤
      x*(((1+δ)*K+δ)*effectiveProxyPositiveMainBill μ R t s+
        ((1+δ)*(ε*(2+ε))+δ)*effectiveProxyIndepOverlapBill μ R t s) := by
  intro μ A R e x C K ε
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : ∀ j,IsProbabilityMeasure (μ j) := fun _=>by unfold μ;infer_instance
  letI : ∀ j,IsProbabilityMeasure (A j) := fun j=>by
    unfold A nativeEffectivePortLifeLaw PriorityClockLaw.clockMeasure
    exact isProbabilityMeasure_map
      (measurable_effective_port_life_on_block ban (nativePathPort y.spoke y.rim j) d).aemeasurable
  have hR : (fun j=>P (nativePathPort y.spoke y.rim j))=R :=
    effective_proxy_native_cfg_law_eq y u hu p hp P
  letI : ∀ j,IsProbabilityMeasure (R j) := fun j=>by
    rw [←hR]
    exact inferInstanceAs (IsProbabilityMeasure (P (nativePathPort y.spoke y.rim j)))
  let ρ := nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d y.e₂
  letI : IsProbabilityMeasure ρ := by
    unfold ρ nativeEffectivePortLifeLaw PriorityClockLaw.clockMeasure
    exact isProbabilityMeasure_map (measurable_effective_port_life_on_block ban y.e₂ d).aemeasurable
  have hTail : (∫ z,pathBoolWeight (decide (w<z)) ∂ρ)=offLifetimeTail ρ w := by
    have hZ : (fun z : ℝ=>pathBoolWeight (decide (w<z)))=
        (Ioi w).indicator (fun _=>(1:ℝ)) := by
      funext z
      by_cases H : w<z <;> simp [pathBoolWeight,H,Set.indicator]
    rw [hZ,integral_indicator measurableSet_Ioi,integral_const]
    simp [offLifetimeTail,Measure.real]
  have hO : effectivePassiveConeMoment μ A ρ t s w =
      offLifetimeTail ρ w*effectiveProxyPathCovariance μ A t s := by
    unfold effectivePassiveConeMoment effectiveProxyPathCovariance
    dsimp only
    rw [hTail,←effective_finite_path_covariance_expansion t s μ A]
  have hMark : ∀ᵐ z ∂Measure.pi μ,∀ j,z j∈Icc (0:ℝ) 1 :=
    (iid_clock_coordinates_unit (I:=Fin L)).mono (fun _ h j=>⟨(h j).1.le,(h j).2⟩)
  have hRelative (j) (z : ℝ) (hz : z∈Icc (0:ℝ) 1) :
      |offLifetimeTail (A j) z-offLifetimeTail (R j) z|≤δ*offLifetimeTail (R j) z := by
    rw [←hR]
    exact hRel (nativePathPort y.spoke y.rim j) z hz
  rw [hO]
  exact effective_proxy_full_word_passive_rebase_relative μ hMark A R ht hs hδ hRelative hPow
    (effective_lifetime_tail_bounds ρ w).1
    (effective_lifetime_tail_bounds (P y.e₂) w).1 (hRel y.e₂ w hw)

#print axioms effective_proxy_native_word_complete_rebase_relative
end
end JSP960.TrueFourCycle
