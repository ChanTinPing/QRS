module

public import TrueFourCycleEffectiveRelativeCoreVectorDrift
public import TrueFourCycleEffectiveRelativeCoreParentEnvelope
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators Topology
noncomputable section
variable {E T : Type*} [DecidableEq T] [Fintype E] [Fintype T]

set_option maxHeartbeats 1400000 in
theorem effective_core_vector_drift_bound (C D : Catalog (E:=E) (T:=T)) (J J' : E→T→ℝ→ℝ)
    (A : (E→ℝ)→L[ℝ](E→ℝ)) {h S s j δ x y : ℝ}
    (hh : 0<h) (hj : 0≤j) (hδ : 0≤δ) (hx : 0≤x) (hy : 0≤y) (hxy : x+y≤1)
    (hSub : ∀ e,D.offers e⊆C.offers e)
    (hRow : ∀ e,((C.offers e).card:ℝ)≤2*h)
    (hDel : ∀ e,(((C.offers e)\(D.offers e)).card:ℝ)≤j)
    (hA : ∀ z e,(A z) e= -∑ a∈C.offers e,h⁻¹*(z (C.left e a)+z (C.right e a)))
    (hw : ∀ e a,a∈C.offers e →
      let w := effectiveCoreVectorWeight C J h S s e a
      0≤w ∧ w≤2/h ∧ |w-h⁻¹|≤δ/h)
    (hz : ‖effectiveCoreVectorZ C D J J' h S s‖≤x)
    (hY : ‖effectiveCoreVectorY C D J J' h S s-(fun a=>effectiveCoreVectorZ C D J J' h S s a.1)‖≤y) :
    ‖effectiveCoreVectorDrift C D J J' h S s-A (effectiveCoreVectorZ C D J J' h S s)‖≤
      20*(j/h+(j/h+δ)*x+y+(x+y)^2) := by
  let z := effectiveCoreVectorZ C D J J' h S s
  let Z := effectiveCoreVectorY C D J J' h S s
  have hz₀ (e : E) : |z e|≤x := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm z e).trans hz
  have hZ₀ (e : E) (a : T) : |Z (e,a)-z e|≤y := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using
      (norm_le_pi_norm (Z-(fun a : E×T=>z a.1)) (e,a)).trans hY
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro e
  rw [Pi.sub_apply,Real.norm_eq_abs,hA]
  simp only [effectiveCoreVectorDrift,sub_neg_eq_add]
  exact effective_core_fixed_drift_envelope (C.offers e) (D.offers e) (hSub e)
    (effectiveCoreVectorWeight C J h S s e) (z e)
    (fun a=>z (C.left e a)) (fun a=>z (C.right e a)) (fun a=>Z (e,a))
    (fun a=>Z (C.left e a,a)) (fun a=>Z (C.right e a,a))
    hh hδ hj hx hy hxy (hRow e) (hDel e)
    (fun a ha=>(hw e a ha).1) (fun a ha=>(hw e a ha).2.1) (fun a ha=>(hw e a ha).2.2)
    (hz₀ e) (fun a _=>hz₀ _) (fun a _=>hz₀ _)
    (fun a _=>hZ₀ e a) (fun a _=>hZ₀ _ a) (fun a _=>hZ₀ _ a)

#print axioms effective_core_vector_drift_bound
end
end JSP960.TrueFourCycle
