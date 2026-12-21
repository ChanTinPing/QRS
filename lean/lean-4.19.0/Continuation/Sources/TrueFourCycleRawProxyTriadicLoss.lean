module

-- Unverified source: raw-to-proxy finite triadic signed transport.
public import TrueFourCycleTriadicL1Comparison
public import TrueFourCycleRawProxyWeightedGateFold
@[expose] public section

/-! All three coordinates of a physical triangle lose the same gate
product. Its admissible L1 sign test is bounded using the reference
factors and the true accept-by-time row only; no absolute product
Lipschitz estimate in the large true factors is taken. -/
namespace JSP960.TrueFourCycle
open Finset Set
open scoped BigOperators
noncomputable section

theorem raw_proxy_reference_pair_bound {q w y z : ℝ}
    (hq : q∈Icc (0:ℝ) 1) (hw : w∈Icc (0:ℝ) 1)
    (_hy : 0≤y) (hz : 0≤z) (hy' : y≤2*q+w) (hz' : z≤2*q+w) :
    y*z≤4*q^2+5*w := by
  have hP : y*z≤(2*q+w)*(2*q+w) :=
    mul_le_mul hy' hz' hz (by linarith only [hq.1,hw.1])
  have hQ := mul_le_mul_of_nonneg_right hq.2 hw.1
  have hW := mul_le_mul_of_nonneg_right hw.2 hw.1
  nlinarith only [hP,hQ,hW]

theorem raw_proxy_true_shifts_row_signed
    {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (f : T→Fin 3→I) (r z : I→ℝ) (g : T→Fin 3→ℝ) (w : T→ℝ) (σ : I→Bool)
    {q D : ℝ} (hq : q∈Icc (0:ℝ) 1)
    (hr : ∀ a,0≤r a) (hz : ∀ a,0≤z a) (hz' : ∀ a,z a≤2*q)
    (hw : ∀ T,w T∈Icc (0:ℝ) 1)
    (hg : ∀ T i,0≤g T i) (hg' : ∀ T i,g T i≤w T)
    (hs : ∀ a,0≤triadicSide (σ a)*(r a-z a))
    (hRow : ∀ a,rawProxyWeightedRow f (fun _=>1) a≤2*D)
    (hAcc : ∀ a,rawProxyWeightedRow f w a≤1) :
    let x := fun T i=>r (f T i)+g T i
    let y := fun T i=>z (f T i)+g T i
    (∑ T,-(x T 0*x T 1*x T 2-y T 0*y T 1*y T 2)*
      (triadicSide (σ (f T 0))+triadicSide (σ (f T 1))+triadicSide (σ (f T 2))))≤
      (8*D*q^2+5)*(∑ a,|r a-z a|) := by
  intro x y
  let X := ∑ a,|r a-z a|
  have hX (T : T) (i : Fin 3) : 0≤x T i := add_nonneg (hr _) (hg T i)
  have hY (T : T) (i : Fin 3) : 0≤y T i := add_nonneg (hz _) (hg T i)
  have hδ (T : T) (i : Fin 3) : x T i-y T i=r (f T i)-z (f T i) := by unfold x y; ring
  have hPair (T : T) (i j : Fin 3) : y T i*y T j≤4*q^2+5*w T :=
    raw_proxy_reference_pair_bound hq (hw T) (hY T i) (hY T j)
      (add_le_add (hz' _) (hg' T i)) (add_le_add (hz' _) (hg' T j))
  have hPt (T : T) :
      -(x T 0*x T 1*x T 2-y T 0*y T 1*y T 2)*
        (triadicSide (σ (f T 0))+triadicSide (σ (f T 1))+triadicSide (σ (f T 2)))≤
        ∑ i,(4*q^2+5*w T)*|r (f T i)-z (f T i)| := by
    have h := triadic_reference_only_L1 (x T 0) (x T 1) (x T 2)
      (y T 0) (y T 1) (y T 2) (hX T 0) (hX T 1) (hX T 2) (hY T 0) (hY T 1) (hY T 2)
      (σ (f T 0)) (σ (f T 1)) (σ (f T 2))
      (by rw [hδ]; exact hs _) (by rw [hδ]; exact hs _) (by rw [hδ]; exact hs _)
    simp only [hδ] at h
    rw [Fin.sum_univ_three]
    exact h.trans (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right (hPair T 1 2) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hPair T 0 2) (abs_nonneg _)))
      (mul_le_mul_of_nonneg_right (hPair T 0 1) (abs_nonneg _)))
  have h₀ : (∑ T,∑ i,(1:ℝ)*|r (f T i)-z (f T i)|)≤2*D*X := by
    rw [raw_proxy_weighted_incidence_sum f (fun _ : T=>(1:ℝ)) (fun a : I=>|r a-z a|)]
    unfold X
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_right (hRow a) (abs_nonneg (r a-z a)))
  have h₁ : (∑ T,∑ i,w T*|r (f T i)-z (f T i)|)≤X := by
    rw [raw_proxy_weighted_incidence_sum f w (fun a : I=>|r a-z a|)]
    exact Finset.sum_le_sum (fun a _=>
      (mul_le_mul_of_nonneg_right (hAcc a) (abs_nonneg (r a-z a))).trans_eq (one_mul _))
  calc
    _ ≤ ∑ T,∑ i,(4*q^2+5*w T)*|r (f T i)-z (f T i)| := Finset.sum_le_sum (fun T _=>hPt T)
    _ = (4*q^2)*(∑ T,∑ i,(1:ℝ)*|r (f T i)-z (f T i)|)+
        5*(∑ T,∑ i,w T*|r (f T i)-z (f T i)|) := by
      simp only [add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc,one_mul]
    _ ≤ (4*q^2)*(2*D*X)+5*X := add_le_add
      (mul_le_mul_of_nonneg_left h₀ (by positivity)) (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    _ = _ := by unfold X; ring

#print axioms raw_proxy_true_shifts_row_signed
end
end JSP960.TrueFourCycle
