module

public import CriticalQueryTrueResidualForestNativeCorePlantedParentMean
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
open scoped Classical
noncomputable section

theorem forest_planted_mean_four_term_square (m dX D q q0 μ L u j : ℝ)
    (hm : 0≤m) (hmX : m≤dX) (hL : dX-m≤L) (hQ : 0≤q0)
    (hR : |q-q0|≤u) (hμ : |q0*D-μ|≤j) :
    (m*q-μ)^2≤4*((dX*u)^2+(q0*(dX-D))^2+(q0*L)^2+j^2) := by
  have hD0 : 0≤dX := hm.trans hmX
  have hL0 : 0≤L := (sub_nonneg.mpr hmX).trans hL
  have hu : 0≤u := (abs_nonneg _).trans hR
  have hj : 0≤j := (abs_nonneg _).trans hμ
  have e : m*q-μ=m*(q-q0)+q0*(dX-D)-q0*(dX-m)+(q0*D-μ) := by ring
  have he (a b c d : ℝ) : (a+b+c+d)^2≤4*(a^2+b^2+c^2+d^2) := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (b-c),
      sq_nonneg (b-d),sq_nonneg (c-d)]
  have h1 : |m*(q-q0)|≤dX*u := by
    rw [abs_mul,abs_of_nonneg hm]
    exact mul_le_mul hmX hR (abs_nonneg _) hD0
  have h2 : |-q0*(dX-m)|≤q0*L := by
    rw [abs_mul,abs_neg,abs_of_nonneg hQ,abs_of_nonneg (sub_nonneg.mpr hmX)]
    exact mul_le_mul_of_nonneg_left hL hQ
  have h1' : (m*(q-q0))^2≤(dX*u)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h2' : (q0*(dX-m))^2≤(q0*L)^2 := by
    rw [←sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    simpa only [neg_mul,abs_neg] using h2
  have h3 : (q0*D-μ)^2≤j^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hμ 2
  rw [e]
  have H := he (m*(q-q0)) (q0*(dX-D)) (-q0*(dX-m)) (q0*D-μ)
  rw [neg_mul,neg_sq] at H
  exact H.trans (by linarith only [h1',h2',h3])

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_planted_fifo_hsq_uniform_plus_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (T₀ : CanonicalCursor V) (a : List (Arrival (V:=V))) (x : V) (old : List V)
    (hPop : (canonicalHistory G T₀ a).state.queue.current=x::old)
    (k W : ℕ) (hk : (canonicalHistory G T₀ a).quota=k+1)
    (hPos : k+1<(canonicalHistory G T₀ a).state.unseen.card)
    (hLess : (hostHits G x (canonicalHistory G T₀ a).state.unseen).card <
      (canonicalHistory G T₀ a).state.unseen.card)
    (hW : (hostHits G x (canonicalHistory G T₀ a).state.unseen).card≤W+2)
    (μ h : ℝ) (hμ : 0≤μ) (h0 : 0<h)
    (hMean : h≤((hostHits G x (canonicalHistory G T₀ a).state.unseen).card:ℝ)*
      (((k:ℝ)+1)/(canonicalHistory G T₀ a).state.unseen.card)) (hμh : h≤μ)
    (q0 qMax d D nMin B u j : ℝ) (hq0 : 0≤q0) (hD : 0<D) (hnMin : 0<nMin)
    (hdu : degreeReal G x≤d) (hj : |q0*D-μ|≤j)
    (hLoss : let T := canonicalHistory G T₀ a
      degreeReal G x-((hostHits G x T.state.unseen).card:ℝ)≤B)
    (hd₀ : let T := canonicalHistory G T₀ a
      ((hostHits G x T.state.unseen).card:ℝ)≤degreeReal G x)
    (hRate : let T := canonicalHistory G T₀ a
      |((k:ℝ)+1)/T.state.unseen.card-q0|≤u ∧ ((k:ℝ)+1)/T.state.unseen.card≤qMax)
    (hSize : let T := canonicalHistory G T₀ a
      nMin≤(T.state.unseen.card:ℝ)-((hostHits G x T.state.unseen).card:ℝ)) :
    hsq (mapLaw (trueComponentKernel G T₀ a) (forestPlantedArrivalCount W))
      (mapLaw (forestPlantedCountReference W μ hμ) some)≤
      (8*d/nMin+4*d*qMax^2+(2/h)*((d*u)^2+(q0*B)^2+j^2))+
        (2/h)*(q0*D)^2*(degreeReal G x/D-1)^2 := by
  let T := canonicalHistory G T₀ a
  let m := ((hostHits G x T.state.unseen).card:ℝ)
  let q := ((k:ℝ)+1)/T.state.unseen.card
  have hm : 0≤m := by positivity
  have he : (q0*(degreeReal G x-D))^2=(q0*D)^2*(degreeReal G x/D-1)^2 := by
    field_simp
    ring
  have hB := forest_planted_mean_four_term_square m (degreeReal G x) D q q0 μ B u j
    hm hd₀ hLoss hq0 hRate.1 hj
  rw [he] at hB
  have hu : 0≤u := (abs_nonneg _).trans hRate.1
  have hq : 0≤q := by unfold q; positivity
  have hd : 0≤d := (hm.trans hd₀).trans hdu
  have hD2 := pow_le_pow_left₀ (mul_nonneg ((hm.trans hd₀)) hu)
    (mul_le_mul_of_nonneg_right hdu hu) 2
  have hSize' : m/((T.state.unseen.card:ℝ)-m)≤d/nMin := by
    exact div_le_div₀ hd (hd₀.trans hdu) hnMin hSize
  have hQ2 : m*q^2≤d*qMax^2 :=
    mul_le_mul (hd₀.trans hdu) (pow_le_pow_left₀ hq hRate.2 2) (by positivity) hd
  have hf := forest_planted_fifo_forward_hsq G T₀ a x old hPop k W hk hPos hLess hW μ h hμ h0 hMean hμh
  refine hf.trans ?_
  change 8*(m/((T.state.unseen.card:ℝ)-m))+4*m*q^2+(m*q-μ)^2/(2*h)≤_
  have hB' := div_le_div_of_nonneg_right hB (show 0≤2*h by positivity)
  have hD' := mul_le_mul_of_nonneg_left hD2 (show 0≤2/h by positivity)
  have hEq (z : ℝ) : 4*z/(2*h)=(2/h)*z := by field_simp; ring
  rw [hEq,mul_add,mul_add,mul_add] at hB'
  have hsum := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hSize' (by norm_num : (0:ℝ)≤8))
    (mul_le_mul_of_nonneg_left hQ2 (by norm_num : (0:ℝ)≤4))) hB'
  rw [mul_assoc (4:ℝ) m]
  refine hsum.trans ?_
  calc
    _ ≤ 8*(d/nMin)+4*(d*qMax^2)+((2/h)*(d*u)^2+
      (2/h)*((q0*D)^2*(degreeReal G x/D-1)^2)+(2/h)*(q0*B)^2+(2/h)*j^2) := by linarith only [hD']
    _ = _ := by ring

#print axioms forest_planted_fifo_hsq_uniform_plus_degree
#print axioms forest_planted_mean_four_term_square
end
end JSP960.CriticalQuery.FixedSample
