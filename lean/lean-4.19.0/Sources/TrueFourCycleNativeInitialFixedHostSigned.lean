module

public import TrueFourCycleNativeInitialSignedGuard
@[expose] public section

/-! Fixed-host signed initial brace estimate with the actual retained
raw guard. The absolute sum pays no separate cardinality of pivots. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L d : ℕ}

set_option maxHeartbeats 2400000 in
theorem fixed_host_actual_stopped_initial_signed_integral_sum [Fintype Root]
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hLength : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (num : EffectiveScopedBase g os B ban≃Fin d) (q : ℕ) (hRoom : q+q≤B)
    (e₀ e₁ e₂ : HostEdge g)
    (hE₀ : e₀.val=coneSpoke v vs 0)
    (hE₁ : e₁.val=coneSpoke v vs (Fin.last L))
    (hE₂ : e₂.val=conePathClosure vs)
    (r₀ r₁ r₂ : Root) (t₀ t₁ t₂ : ℝ)
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (Dmax : ℕ) (hDm : 0<Dmax)
    (hWidth : ∀ e,((physicalCatalog g (trimOffers os ban).toFinset hw).offers e).card≤Dmax)
    (D : ℝ) (hD : 65536≤D)
    (hC : let C := physicalCatalog g (trimOffers os ban).toFinset hw
      ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p s≤2*benchmark D s)
    (hS : ∀ (e : HostEdge g) (s : ℝ),s∈Icc (0:ℝ) 1 →
      (callMass (rootCall (os:=trimOffers os ban) (L:=B) e {e}) (q+1) s).toReal≤2*benchmark D s) :
    let a : Call Root g os B := rootCall r₀ {e₀}
    let b : Call Root g os B := rootCall r₁ {e₁}
    let c : Call Root g os B := rootCall r₂ {e₂}
    let clean := actualEffectiveInitialGuard ban q a b t₀ t₁
    let μ : Measure (ScopeKeys g os B ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let f (i : Fin d) := fun x=>activePassiveBrace i (routedBraceScore ban num q a t₀)
      (routedBraceScore ban num q b t₁) (routedBraceScore ban num q c t₂) (ordinalMasterTape num x)
    let α := 48*paidWindowMass D 1
    (∑ i,|∫ x,clean.indicator (f i) x ∂μ|) ≤
      ∑ k : Fin (q+1),(4*5^L*(3*L+2)*(3*Dmax)^k.val : ℕ) *
        (D^3*((L+k.val+1:ℕ):ℝ)^3*(α^(L+k.val)/((L+k.val).factorial:ℝ))) := by
  classical
  intro a b c clean μ f α
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  have hF (i : Fin d) : Measurable (f i) :=
    (measurable_activePassiveBrace i _ _ _ (measurable_routedBraceScore ..)
      (measurable_routedBraceScore ..) (measurable_routedBraceScore ..)).comp
        (measurable_pi_lambda _ (fun _=>measurable_pi_apply _))
  have hB (e : Call Root g os B) (t : ℝ) (y : Fin d→ℝ) :
      routedBraceScore ban num q e t y=0 ∨ routedBraceScore ban num q e t y=1 := by
    unfold routedBraceScore
    cases routedBraceBit ban num q e t y <;> simp [pathBoolWeight]
  have hOne (i : Fin d) (x : ScopeKeys g os B ban Bool→ℝ) : |f i x|≤1 :=
    active_passive_brace_abs_one i _ _ _ _ (hB a t₀) (hB b t₁) (hB c t₂)
  have h := fixed_host_actual_stopped_initial_brace_mass_sum hinit ban v vs hv hLength τ hτ hBan
    num q hRoom e₀ e₁ e₂ hE₀ hE₁ hE₂ r₀ r₁ r₂ t₀ t₁ t₂ hw Dmax hDm hWidth D hD hC hS
  refine le_trans (Finset.sum_le_sum (fun i _=>abs_integral_guarded_bit_by_support μ clean
    (measurableSet_actualEffectiveInitialGuard ..) (f i) (hF i) (hOne i))) ?_
  simpa only [clean,f,μ,α,actualEffectiveInitialGuard,Set.setOf_and,Set.inter_assoc,a,b,c] using h

end
end JSP960.TrueFourCycle
