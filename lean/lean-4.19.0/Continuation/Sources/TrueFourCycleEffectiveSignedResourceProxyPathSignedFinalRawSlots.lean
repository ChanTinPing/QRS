module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualGlobalFromSlotBills
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Absolute values may be taken per occupied slot *after* its signed
path series has been grouped. At that point there is no need to
replace its true omitted multiplier by the ordinary private read:
the actual positive box is enough, and the extra Q is retained. -/
theorem effective_proxy_signed_final_raw_slots
    {E T : Type*} [Fintype E] [DecidableEq E] [Fintype T] (e : T→Fin 3→E)
    {D u A B : ℝ} (hD : 0<D)
    (m : E→ℝ) (w Ψ C : T→Fin 3→ℝ)
    (hm : ∀ a,(Real.exp (-u) / (2:ℝ)) ≤ m a)
    (hw : ∀ q i,w q i∈Icc 0 (2*Real.exp (-u)))
    (hΨ : (∑ q,∑ i,|Ψ q i|)≤A*D*(Real.exp (-u))^2)
    (hC : (∑ q,∑ i,|C q i|)≤B*D*Real.exp (-u)) :
    (∑ a,|rawProxySlotRow e (fun q i=>(Real.exp (2*u)/D)*
      ((Ψ q i+w q i*C q i)/m (e q i))) a|)≤(2*A+4*B)*Real.exp u := by
  classical
  let Q := Real.exp (-u)
  let K := Real.exp (2*u)/D
  have hQ : 0<Q := Real.exp_pos _
  have hK : 0≤K := by unfold K;positivity
  have hp (a : E) : 0 < m a := (show 0<Q/2 by positivity).trans_le (hm a)
  have hPoint (q : T) (i : Fin 3) :
      |K*((Ψ q i+w q i*C q i)/m (e q i))| ≤
        K*((2/Q)*|Ψ q i|+4*|C q i|) := by
    have hW := hw q i
    have hInv : (m (e q i))⁻¹≤2/Q := by
      have H := inv_le_inv₀ (hp (e q i)) (show 0<Q/2 by positivity)
      exact (H.mpr (hm (e q i))).trans_eq (by field_simp [hQ.ne'])
    have hO : w q i*(m (e q i))⁻¹≤4 := by
      refine (mul_le_mul hW.2 hInv (inv_nonneg.mpr (hp (e q i)).le) (by positivity)).trans_eq ?_
      field_simp [hQ.ne']
      change 2 * Q * 2 = 4 * Q
      ring
    rw [abs_mul,abs_of_nonneg hK]
    apply mul_le_mul_of_nonneg_left _ hK
    rw [div_eq_mul_inv,add_mul]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg (inv_nonneg.mpr (hp (e q i)).le),abs_of_nonneg hW.1]
    have hInvΨ : |Ψ q i| * (m (e q i))⁻¹ ≤ (2 / Q) * |Ψ q i| :=
      (mul_le_mul_of_nonneg_left hInv (abs_nonneg (Ψ q i))).trans_eq (mul_comm _ _)
    exact add_le_add hInvΨ
      ((le_of_eq (by ring : w q i * |C q i| * (m (e q i))⁻¹ =
        (w q i * (m (e q i))⁻¹) * |C q i|)).trans (mul_le_mul_of_nonneg_right hO (abs_nonneg _)))
  let f (q : T) (i : Fin 3) := K*((Ψ q i+w q i*C q i)/m (e q i))
  have hFold :
      (∑ a,|rawProxySlotRow e f a|)≤∑ q,∑ i,|f q i| := by
    calc
      _ ≤ ∑ a,rawProxySlotRow e (fun q i=>|f q i|) a := by
        apply sum_le_sum
        intro a _
        exact abs_sum_le_sum_abs _ _
      _ = _ := by
        simpa only [one_mul] using raw_proxy_row_signed_fold e (fun q i=>|f q i|) (fun _=>1)
  calc
    _ ≤ ∑ q,∑ i,|f q i| := hFold
    _ ≤ ∑ q,∑ i,K*((2/Q)*|Ψ q i|+4*|C q i|) :=
      sum_le_sum fun q _=>sum_le_sum fun i _=>hPoint q i
    _ = K*((2/Q)*(∑ q,∑ i,|Ψ q i|)+4*(∑ q,∑ i,|C q i|)) := by
      simp only [mul_add,sum_add_distrib,mul_sum]
    _ ≤ K*((2/Q)*(A*D*Q^2)+4*(B*D*Q)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hΨ (by positivity))
          (mul_le_mul_of_nonneg_left hC (by norm_num))) hK
    _ = _ := by
      have H : Real.exp (2*u)*Q=Real.exp u := by
        unfold Q
        rw [←Real.exp_add,show 2*u + -u=u by ring]
      calc
        _ = (2*A+4*B)*(Real.exp (2*u)*Q) := by
          unfold K
          field_simp [hD.ne',hQ.ne']
          ring
        _ = _ := by rw [H]

#print axioms effective_proxy_signed_final_raw_slots
end
end JSP960.TrueFourCycle
