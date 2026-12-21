module

public import TrueFourCycleEffectiveRelativeCoreFixedGenerator
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section

theorem effective_core_fixed_drift_envelope {T : Type*} [DecidableEq T] (R D : Finset T)
    (hD : D⊆R) (w : T→ℝ) (z : ℝ) (u v A B C : T→ℝ) {h δ j x y : ℝ}
    (hh : 0<h) (hδ : 0≤δ) (hj : 0≤j) (hx : 0≤x) (hy : 0≤y) (hxy : x+y≤1)
    (hR : (R.card:ℝ)≤2*h) (hC : ((R\D).card:ℝ)≤j)
    (hw : ∀ a∈R,0≤w a) (hw₂ : ∀ a∈R,w a≤2/h)
    (hwδ : ∀ a∈R,|w a-h⁻¹|≤δ/h)
    (hz : |z|≤x) (hu : ∀ a∈R,|u a|≤x) (hv : ∀ a∈R,|v a|≤x)
    (hA : ∀ a∈D,|A a-z|≤y) (hB : ∀ a∈D,|B a-u a|≤y) (hCC : ∀ a∈D,|C a-v a|≤y) :
    let drift := (∑ a∈R \ D,w a*(1+z)) -
        ∑ a∈D,w a*((1+A a)*(1+B a)*(1+C a)-(1+z))
    |drift+(∑ a∈R,h⁻¹*(u a+v a))| ≤ 20*(j/h+(j/h+δ)*x+y+(x+y)^2) := by
  intro drift
  have hRow (L : Finset T) (hL : L⊆R) :
      ∑ a∈L,w a≤(L.card:ℝ)*(2/h) := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=L) (g:=fun _=>(2/h:ℝ)) (fun a ha=>hw₂ a (hL ha)))
  have hD' : (D.card:ℝ)≤2*h :=
    (by exact_mod_cast Finset.card_le_card hD : (D.card:ℝ)≤R.card).trans hR
  have hUpper := (hRow D hD).trans (mul_le_mul_of_nonneg_right hD' (by positivity))
  rw [show (2*h)*(2/h)=4 by field_simp;ring] at hUpper
  have hRemoved := (hRow (R\D) Finset.sdiff_subset).trans (mul_le_mul_of_nonneg_right hC (by positivity))
  rw [show j*(2/h)=2*(j/h) by ring] at hRemoved
  let S := ∑ a∈R\D,w a
  let L := ∑ a∈R,w a*(u a+v a)
  let L₀ := ∑ a∈R,h⁻¹*(u a+v a)
  have h₁ : |drift+L-S|≤3*(2*(j/h))*x+4*(3*y+4*(x+y)^2) := by
    simpa only [sub_neg_eq_add] using effective_core_row_drift_error R D hD w z u v A B C
      hx hy hxy hz hu hv hA hB hCC hw hRemoved hUpper
  have h₂ : |L₀-L|≤4*δ*x := by
    rw [abs_sub_comm]
    exact effective_core_fixed_signed_generator_error R w u v hh hδ hx hR hwδ hu hv
  have h₃ : |S|≤2*(j/h) := by
    rw [abs_of_nonneg (Finset.sum_nonneg (fun a ha=>hw a (Finset.mem_sdiff.mp ha).1))]
    exact hRemoved
  change |drift+L₀|≤_
  rw [show drift+L₀=(drift+L-S)+(L₀-L)+S by ring]
  refine (abs_add_le _ _).trans (((add_le_add (abs_add_le _ _) le_rfl).trans
    (add_le_add (add_le_add h₁ h₂) h₃)).trans ?_)
  nlinarith only [div_nonneg hj hh.le,mul_nonneg (div_nonneg hj hh.le) hx,mul_nonneg hδ hx,hy,sq_nonneg (x+y)]

#print axioms effective_core_fixed_drift_envelope
end
end JSP960.TrueFourCycle
