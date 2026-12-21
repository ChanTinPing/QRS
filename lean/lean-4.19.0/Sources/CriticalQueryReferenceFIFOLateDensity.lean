module

public import CriticalQueryReferenceFIFOLateHit
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def referenceLateMiss (R : Finset V) (K : ℕ) (x : Finset V→Bool) : Prop :=
  ∀ i,K ≤ i → i ≤ 2*K → referenceQueueCount R x i≠0

theorem reference_fifo_critical_density_late_nonhit (R : Finset V) (K : ℕ) (hk : 2*K≤R.card)
    (q δ : ℝ) (hp : 0<q) (hq : q<1) (hδ : 0≤δ)
    (hLow : 1/2≤q*(R.card:ℝ)) (hCal : q*(R.card:ℝ)≤1+δ) (hδK : 4*δ≤q*(K:ℝ)) :
    eventProb (bitField (E:=Finset V) q hp.le hq.le) (referenceLateMiss R K) ≤
      (K:ℝ)*Real.exp (-((K:ℝ)^3/(64*(R.card:ℝ)^2))) := by
  have hr : 0<(R.card:ℝ) := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le h]
  let θ := (K:ℝ)/(8*(R.card:ℝ))
  have hθ : 0≤θ := by dsimp [θ]; positivity
  have hhK : 2*(K:ℝ)≤R.card := by exact_mod_cast hk
  have hθ₁ : θ≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have H := reference_fifo_late_nonhit_actual R K hk q δ θ hp hq hδ hCal hθ hθ₁
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Real.exp_le_exp]
  have hGain : q*(K:ℝ)^2-2*(K:ℝ)*δ ≥ q*(K:ℝ)^2/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hδK (Nat.cast_nonneg (α:=ℝ) K)]
  have hEdge : q*(K:ℝ)^3/(32*(R.card:ℝ)) ≥ (K:ℝ)^3/(64*(R.card:ℝ)^2) := by
    rw [ge_iff_le]
    apply (le_div_iff₀ (show 0<32*(R.card:ℝ) by positivity)).mpr
    have hE : ((K:ℝ)^3/(64*(R.card:ℝ)^2))*(32*(R.card:ℝ))=(K:ℝ)^3/(2*(R.card:ℝ)) := by
      field_simp [hr.ne']; ring
    rw [hE]
    apply (div_le_iff₀ (by positivity)).mpr
    have H' := mul_le_mul_of_nonneg_right hLow (show 0≤2*(K:ℝ)^3 by positivity)
    nlinarith
  calc
    _ ≤ 2*(K:ℝ)*θ^2*q*(R.card:ℝ)-θ*(q*(K:ℝ)^2/2) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hGain hθ) _
    _ = -(q*(K:ℝ)^3/(32*(R.card:ℝ))) := by dsimp [θ]; field_simp; ring
    _ ≤ _ := neg_le_neg hEdge

theorem reference_fifo_critical_tf_late_nonhit (R : Finset V) (K : ℕ) (hk : 2*K≤R.card)
    (q δ C : ℝ) (hp : 0<q) (hq : q<1) (hδ : 0≤δ)
    (hLow : 1/2≤q*(R.card:ℝ)) (hCal : q*(R.card:ℝ)≤1+δ) (hδK : 4*δ≤q*(K:ℝ))
    (hR : 0<R.card) (hC : (R.card:ℝ)*q≤C) (hQ : q^3≤1/2)
    (hSmall : C^5/(R.card:ℝ)≤Real.exp (-(C^3)/3)/2) :
    let p := bitField (E:=Finset V) q hp.le hq.le
    eventProb p (fun x => erTriangleFree R x∧referenceLateMiss R K x) /
      eventProb p (erTriangleFree R) ≤
      2*Real.exp (C^3/3)*(K:ℝ)*Real.exp (-((K:ℝ)^3/(64*(R.card:ℝ)^2))) := by
  dsimp only
  let p := bitField (E:=Finset V) q hp.le hq.le
  let c₀ := Real.exp (-(C^3)/3)
  have ⟨hC₀,hE,_⟩ := er_veto_sparse_scalars R.card 0 q C hR hp.le hq.le hQ hC
  have hP := er_triangle_free_product_approx R q hp.le hq.le
  have hL : c₀/2≤eventProb p (erTriangleFree R) := by
    change c₀≤_ at hC₀
    change _≤c₀/2 at hSmall
    change |eventProb p (erTriangleFree R)-(1-q^3)^R.card.choose 3|≤_ at hP
    linarith only [hC₀,hSmall,hE,(abs_le.mp hP).1]
  have hc : 0<c₀/2 := by dsimp [c₀]; positivity
  have hn := eventProb_mono p (fun x => erTriangleFree R x∧referenceLateMiss R K x)
      (referenceLateMiss R K) (fun _ h => h.2)
  have hBound := hn.trans (reference_fifo_critical_density_late_nonhit R K hk q δ hp hq hδ hLow hCal hδK)
  calc
    _ ≤ ((K:ℝ)*Real.exp (-((K:ℝ)^3/(64*(R.card:ℝ)^2))))/(c₀/2) :=
      (div_le_div_of_nonneg_right hBound (hc.trans_le hL).le).trans
        (div_le_div_of_nonneg_left (by positivity) hc hL)
    _ = _ := by
      unfold c₀
      rw [show -(C^3)/3= -(C^3/3) by ring, Real.exp_neg (C^3/3)]
      field_simp
      ring

end
end JSP960.CriticalQuery.Reference
