module

public import TrueFourCycleNativeGeometryLateScopeKernel
@[expose] public section

/-! The remaining entire private lanes project to independent
cavity tapes, even with different selectors per lane. Only the
logical origin labels must be distinct; they may choose the same
physical triangle or priority replica after the cut. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
variable {J W : Type*} [Fintype J] [Fintype W]

def clockCurryEquiv : (J×W→ℝ) ≃ᵐ (J→W→ℝ) where
  toEquiv := Equiv.curry J W ℝ
  measurable_toFun := measurable_pi_lambda _ (fun j=>measurable_pi_lambda _ (fun w=>measurable_pi_apply (j,w)))
  measurable_invFun := measurable_pi_lambda _ (fun p=>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))

theorem curry_product_clock_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (clockCurryEquiv (J:=J) (W:=W))
      (PriorityClockLaw.clockMeasure μ) (Measure.pi (fun _ : J =>
        (PriorityClockLaw.clockMeasure μ : Measure (W→ℝ)))) := by
  letI : ∀ _ : J, SigmaFinite (PriorityClockLaw.clockMeasure μ : Measure (W→ℝ)) :=
    fun _=>by unfold PriorityClockLaw.clockMeasure; infer_instance
  let e := clockCurryEquiv (J:=J) (W:=W)
  apply MeasurePreserving.symm e.symm
  refine ⟨e.symm.measurable,?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hS)]
  have hEq : e.symm ⁻¹' (univ.pi S)=
      univ.pi (fun j : J=>univ.pi (fun w : W=>S (j,w))) := by
    ext x
    simp only [mem_preimage,mem_univ_pi]
    exact ⟨fun h j w=>h (j,w),fun h p=>h p.1 p.2⟩
  rw [hEq]
  unfold PriorityClockLaw.clockMeasure
  rw [Measure.pi_pi (fun _ : J=>Measure.pi (fun _ : W=>μ)),Fintype.prod_prod_type]
  simp only [Measure.pi_pi]

variable {Root Rep : Type*} [Fintype Rep] {g : Graph} {os : List Offer} {B : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

theorem projected_late_complete_private_tapes_are_product
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ban : Finset Offer) (late : Finset (HostEdge g))
    (e : J↪HostEdge g) (he : ∀ j,e j∈late) (rep : J→Offer→Rep) :
    let W := Address Unit g (trimOffers os ban) B
    let Scope := {q : ScopeKeys g os B ban Rep // q∉outsideLateScopes ban late}
    let key (j : J) (a : W) : Scope :=
      ⟨(.inr (e j,a),rep j a.2.val),by
        classical simp [outsideLateScopes,he j]⟩
    MeasurePreserving (fun x : Scope→ℝ =>fun j a=>x (key j a))
      (PriorityClockLaw.clockMeasure μ) (Measure.pi (fun _ : J =>
        (PriorityClockLaw.clockMeasure μ : Measure (W→ℝ)))) := by
  classical
  intro W Scope key
  let k : J×W↪Scope := ⟨fun p=>key p.1 p.2,by
    intro p q h
    have hK := congrArg (fun a : Scope=>a.val.1) h
    have heq : (e p.1,p.2)=(e q.1,q.2) := Sum.inr.inj hK
    exact Prod.ext (e.injective (congrArg Prod.fst heq)) (congrArg (fun z : HostEdge g×W=>z.2) heq)⟩
  exact (curry_product_clock_preserving μ).comp (clock_marginal_embedding μ k)

unset_option autoImplicit in
theorem clockPortPair_scope_injective
    {J G : Type*} (e : J→Bool→G) (hWithin : ∀ j,e j false≠e j true)
    (hBetween : ∀ i j,i≠j→∀ b c,e i b≠e j c) :
    Function.Injective (fun p : J×Bool=>e p.1 p.2) := by
  intro a b hab
  have he : a.1=b.1 := Classical.byContradiction (fun hn=>hBetween a.1 b.1 hn a.2 b.2 hab)
  refine Prod.ext he ?_
  cases ha : a.2 <;> cases hb : b.2
  · rfl
  · have h : e b.1 false=e b.1 true := by simpa only [he,ha,hb] using hab
    exact (hWithin b.1 h).elim
  · have h : e b.1 true=e b.1 false := by simpa only [he,ha,hb] using hab
    exact (hWithin b.1 h.symm).elim
  · rfl

end
end JSP960.TrueFourCycle

