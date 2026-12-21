module

public import Response.ERLower.SafeWords
public import Response.ERLower.LowScore
public import Response.ERLower.ProductVariance
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
@[expose] public section

/-! Average the vetoed score *under the true one-colour conditional
product*. No independence assertion is made about colour scores. -/

open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel

variable {X : Type} [Fintype X] {k n : ℕ}

theorem loss_quadratic {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    lossAtom x ≤ x+x^2 := by
  let F (x : ℝ) := x+x^2+log (1-x)
  let D (x : ℝ) := x*(1-2*x)/(1-x)
  have hD (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) : HasDerivAt F (D x) x := by
    have hh : 0 < 1-x := by linarith [hx.2]
    have a := (hasDerivAt_id' x).add ((hasDerivAt_id' x).pow 2)
    have b := (Real.hasDerivAt_log hh.ne').comp x
      ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x))
    convert a.add b using 1 <;> first | rfl | (unfold D; field_simp; ring)
  have hMon : MonotoneOn F (Set.Icc (0:ℝ) (1/2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hD t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have h := interior_subset ht
    exact div_nonneg (mul_nonneg h.1 (by linarith [h.2])) (by linarith [h.2])
  have he := hMon (show (0:ℝ) ∈ Set.Icc (0:ℝ) (1/2) from ⟨le_rfl,by norm_num⟩)
    (show x ∈ Set.Icc (0:ℝ) (1/2) from ⟨hx,hx'⟩) hx
  unfold F at he
  norm_num at he
  exact (neg_le_iff_add_nonneg).mpr (by linarith)

theorem safe_mass_lower (μ : Probe.Law X) (Q : X → Letter k) (a : Fin k)
    {σ : ℝ} (hσ : avg μ (fun x => ((Q x).p a)^2) ≤ σ) :
    1-4*σ ≤ probOf μ (fun x => (Q x).p a≤1/2) := by
  have h (x : X) : 1-4*((Q x).p a)^2 ≤ if (Q x).p a ≤ 1/2 then (1:ℝ) else 0 := by
    split
    · nlinarith only [sq_nonneg ((Q x).p a)]
    · rename_i he
      have hp : 1/2 < (Q x).p a := lt_of_not_ge he
      nlinarith only [sq_nonneg ((Q x).p a-1/2),hp]
  have e := Probe.mono μ h
  unfold probOf
  rw [avg_sub,avg_const,Probe.scale] at e
  linarith

theorem conditioned_loss_upper (μ : Probe.Law X) (Q : X → Letter k) (a : Fin k)
    {w σ : ℝ} (hp : avg μ (fun x => (Q x).p a) ≤ w)
    (hσ : avg μ (fun x => ((Q x).p a)^2) ≤ σ)
    (hs : 0 < probOf μ (fun x => (Q x).p a≤1/2)) :
    avg (restriction μ (fun x => (Q x).p a≤1/2) hs) (fun x => lossAtom ((Q x).p a)) ≤
      (w+σ)/probOf μ (fun x => (Q x).p a≤1/2) := by
  rw [restriction_read]
  apply div_le_div_of_nonneg_right _ hs.le
  have h (x : X) : (if (Q x).p a ≤ 1/2 then lossAtom ((Q x).p a) else 0) ≤
      (Q x).p a+((Q x).p a)^2 := by
    split
    · rename_i he
      exact loss_quadratic ((Q x).nn a) he
    · exact add_nonneg ((Q x).nn a) (sq_nonneg _)
  apply (Probe.mono μ h).trans
  rw [Probe.add]
  linarith

theorem clip_fraction (T c : ℝ) (hT : 0 < T) (hc : 0 ≤ c) :
    1-c/T ≤ clip (T+1-c) := by
  by_cases h : c≤T
  · have he : 1 ≤ T+1-c := by linarith
    simp only [clip,min_eq_left he,max_eq_right zero_le_one]
    have hh : 0 ≤ c/T := div_nonneg hc hT.le
    linarith
  · have he : 1 ≤ c/T := (le_div_iff₀ hT).mpr (by linarith)
    linarith [(clip_mem (T+1-c)).1]

theorem missedScore_avg (μ : Probe.Law X) (Q : X → Letter k) (a : Fin k)
    {T w σ : ℝ} (hT : 0 < T) (hp : avg μ (fun x => (Q x).p a) ≤ w)
    (hσ : avg μ (fun x => ((Q x).p a)^2) ≤ σ)
    (hs : 0 < probOf μ (fun x => (Q x).p a≤1/2)) :
    (probOf μ (fun x => (Q x).p a≤1/2))^n *
      (1-(n:ℝ)*(w+σ)/(T*probOf μ (fun x => (Q x).p a≤1/2))) ≤
      avg (iid μ (Fin n)) (fun p => missedScore T (Q ∘ p) a) := by
  let S := fun x : X => (Q x).p a≤1/2
  let α := probOf μ S
  let v := restriction μ S hs
  let q := fun x => lossAtom ((Q x).p a)
  have hP : (0:ℝ) < α := hs
  change α^n*(1-(n:ℝ)*(w+σ)/(T*α)) ≤ _
  have he : (fun p : Fin n → X => missedScore T (Q ∘ p) a) =
      (fun p => if ∀ i,S (p i) then clip (T+1-∑ i,q (p i)) else 0) := by
    funext p
    by_cases e : ∀ i,S (p i)
    · have h : ∀ i,(Q (p i)).p a ≤ 1/2 := e
      simp only [missedScore,Function.comp_apply,ite_eq_left e,ite_eq_left h,q]
    · have h : ¬ ∀ i,(Q (p i)).p a ≤ 1/2 := e
      simp only [missedScore,Function.comp_apply,ite_eq_right e,ite_eq_right h]
  rw [he]
  have hr := restriction_dependent (I:=Fin n) μ S hs
    (fun p : Fin n → X => clip (T+1-∑ i,q (p i)))
  simp only [Fintype.card_fin] at hr
  have hr' : avg (iid μ (Fin n)) (fun p =>
      if ∀ i,S (p i) then clip (T+1-∑ i,q (p i)) else 0) =
      α^n * avg (iid v (Fin n)) (fun x => clip (T+1-∑ i,q (x i))) := by
    refine Eq.trans ?_ hr
    apply congrArg (avg (iid μ (Fin n)))
    funext x
    by_cases h : ∀ i,S (x i)
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
  rw [hr']
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hP.le _)
  change 1-(n:ℝ)*(w+σ)/(T*α) ≤
    avg (iid v (Fin n)) (fun x => clip (T+1-∑ i,q (x i)))
  have h1 (x : Fin n → X) : 1-(∑ i,q (x i))/T ≤ clip (T+1-∑ i,q (x i)) := by
    apply clip_fraction _ _ hT
    apply sum_nonneg
    intro i _
    unfold q lossAtom
    have ex := (Q (x i)).le a
    by_cases he : (Q (x i)).p a = 1
    · simp [he]
    have hh : 0 < 1-(Q (x i)).p a := sub_pos.mpr (lt_of_le_of_ne ex he)
    exact neg_nonneg.mpr (log_nonpos hh.le (by linarith [(Q (x i)).nn a]))
  refine le_trans ?_ (Probe.mono _ h1)
  have h2 := conditioned_loss_upper μ Q a hp hσ hs
  rw [avg_sub,avg_const]
  have hdv : avg (iid v (Fin n)) (fun x => (∑ i,q (x i))/T) =
      avg (iid v (Fin n)) (fun x => ∑ i,q (x i))*T⁻¹ := by
    simp only [div_eq_mul_inv,scale_right]
  rw [hdv]
  have h3 : avg (iid v (Fin n)) (fun x => ∑ i,q (x i)) = (n:ℝ)*avg v q := by
    unfold avg at *
    simp only [mul_sum]
    rw [sum_comm]
    have he (i : Fin n) : (∑ z,(iid v (Fin n)).w z*q (z i)) = ∑ z,v.w z*q z :=
      avg_iid_coordinate v i q
    simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [Finset.mul_sum]
  rw [h3]
  have he : (n:ℝ)*(w+σ)/(T*α) = ((n:ℝ)*((w+σ)/α))*T⁻¹ := by
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]
    ring
  rw [he]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n))
    (inv_nonneg.mpr hT.le)
  exact sub_le_sub_left hh 1

end Response.ERLower

#print axioms Response.ERLower.missedScore_avg
