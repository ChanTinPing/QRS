module

public import TrueFourCycleEffectiveRelativeDirectedCatalogue
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory Filter JSP960.BookPrivateCavity
open scoped Classical BigOperators Topology
noncomputable section
variable {E T : Type*} [DecidableEq T]

set_option maxHeartbeats 900000 in
theorem effective_private_depthHit_locality (C D : Catalog (E:=E) (T:=T)) (keep : E→Prop)
    (hOffers : ∀ e,keep e → C.offers e=D.offers e)
    (hChild : ∀ e,keep e → ∀ a∈C.offers e,
      keep (C.left e a) ∧ keep (C.right e a) ∧ C.left e a=D.left e a ∧ C.right e a=D.right e a)
    (n : ℕ) :
      ∀ e,keep e → ∀ a∈C.offers e,∀ s,C.depthHit n e a s=D.depthHit n e a s := by
  induction n with
  | zero => intro e he a ha s; rfl
  | succ n ih =>
    intro e he a ha s
    obtain ⟨hL,hR,hLc,hRc⟩ := hChild e he a ha
    have hOm (f : E) (hf : keep f) (x : ℝ) :
        C.omit (C.depthHit n) f a x=D.omit (D.depthHit n) f a x := by
      unfold Catalog.omit
      have hRo : (C.offers f).erase a=(D.offers f).erase a := congrArg (fun A : Finset T=>A.erase a) (hOffers f hf)
      refine Finset.prod_congr hRo ?_
      intro b hb
      rw [←hRo] at hb
      rw [ih f hf b (Finset.mem_of_mem_erase hb) x]
    simp only [Catalog.depthHit]
    apply congrArg (fun f : ℝ→ℝ=>∫ x in (0:ℝ)..s,f x)
    funext x
    rw [←hLc,←hRc,hOm _ hL,hOm _ hR]

theorem effective_private_finite_survival_locality (C D : Catalog (E:=E) (T:=T)) (keep : E→Prop)
    (hOffers : ∀ e,keep e → C.offers e=D.offers e)
    (hChild : ∀ e,keep e → ∀ a∈C.offers e,
      keep (C.left e a) ∧ keep (C.right e a) ∧ C.left e a=D.left e a ∧ C.right e a=D.right e a)
    (n : ℕ) (e : E) (he : keep e) (j : T) (s : ℝ) :
    C.survive (C.depthHit n) e s=D.survive (D.depthHit n) e s ∧
      C.omit (C.depthHit n) e j s=D.omit (D.depthHit n) e j s := by
  have h := effective_private_depthHit_locality C D keep hOffers hChild n e he
  constructor
  · exact Finset.prod_congr (hOffers e he) (fun a ha=>by rw [h a (hOffers e he ▸ ha)])
  · exact Finset.prod_congr (congrArg (fun A : Finset T=>A.erase j) (hOffers e he))
      (fun a ha=>by rw [h a (hOffers e he ▸ Finset.mem_of_mem_erase ha)])

theorem effective_private_limit_retained_locality [Fintype E] [Fintype T]
    (C D : Catalog (E:=E) (T:=T)) (keep : E→Prop)
    (hOffers : ∀ e,keep e → C.offers e=D.offers e)
    (hChild : ∀ e,keep e → ∀ a∈C.offers e,
      keep (C.left e a) ∧ keep (C.right e a) ∧ C.left e a=D.left e a ∧ C.right e a=D.right e a)
    (U V : C(ClockWindow, (E×T)→ℝ))
    (hU : Tendsto C.depthMap atTop (𝓝 U)) (hV : Tendsto D.depthMap atTop (𝓝 V))
    (e : E) (he : keep e) (a : T) (ha : a∈C.offers e) (t : ClockWindow) :
    U t (e,a)=V t (e,a) := by
  let ev : C(ClockWindow, (E×T)→ℝ)→ℝ := fun f=>f t (e,a)
  have hc : Continuous ev :=
    (continuous_apply (e,a)).comp (continuous_eval_const t)
  have h₁ := (hc.continuousAt.tendsto).comp hU
  have h₂ := (hc.continuousAt.tendsto).comp hV
  apply tendsto_nhds_unique h₁
  refine h₂.congr' (Eventually.of_forall (fun n=>?_))
  change D.depthHit n e a t=C.depthHit n e a t
  exact (effective_private_depthHit_locality C D keep hOffers hChild n e he a ha t).symm

#print axioms effective_private_limit_retained_locality
end
end JSP960.TrueFourCycle

