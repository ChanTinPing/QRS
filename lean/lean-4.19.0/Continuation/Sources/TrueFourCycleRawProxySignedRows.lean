module

-- Unverified source: finite actual-to-proxy derivative and full incidence fold.
public import TrueFourCycleRawProxySourceDrift
public import TrueFourCycleRawProxyRightSign
@[expose] public section

/-! The sign is chosen for the *difference of the two full marginals*
at the current physical time. It is reused at each occurrence of a
resource in a triangle. In particular the three copies of the common
gate loss must be combined before using the reference-only inequality. -/
namespace JSP960.TrueFourCycle
open Set Finset
open scoped BigOperators
noncomputable section
variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]

def rawProxySlotRow (f : T→Fin 3→I) (F : T→Fin 3→ℝ) (a : I) : ℝ :=
  ∑ j ∈ (Finset.univ : Finset (T×Fin 3)).filter (fun j=>f j.1 j.2=a), F j.1 j.2

theorem raw_proxy_row_signed_fold (f : T→Fin 3→I) (F : T→Fin 3→ℝ) (σ : I→ℝ) :
    (∑ a,σ a*rawProxySlotRow f F a) = ∑ j,∑ i,σ (f j i)*F j i := by
  let k (z : T×Fin 3) := f z.1 z.2
  let G (z : T×Fin 3) := σ (k z)*F z.1 z.2
  have hRow (a : I) : σ a*rawProxySlotRow f F a =
      ∑ z ∈ (Finset.univ : Finset (T×Fin 3)).filter (fun z=>k z=a),G z := by
    unfold rawProxySlotRow
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    have hd : k z=a := (Finset.mem_filter.mp hz).2
    show σ a*F z.1 z.2=σ (k z)*F z.1 z.2
    rw [hd]
  simp only [hRow]
  rw [Finset.sum_fiberwise Finset.univ k G]
  change (∑ z : T×Fin 3,σ (f z.1 z.2)*F z.1 z.2) = _
  exact Fintype.sum_prod_type _

def rawProxyTriple (L : T→Fin 3→ℝ) (j : T) : ℝ :=
  L j 0*L j 1*L j 2

theorem raw_proxy_physical_l1_right_drift
    (f : T→Fin 3→I) (r z : ℝ→I→ℝ) (L M C E : T→Fin 3→ℝ)
    (w : T→ℝ) {t q D : ℝ} (hD : 0<D) (hq : q∈Icc (0:ℝ) 1)
    (hr : ∀ a,0≤r t a) (hz : ∀ a,z t a∈Icc (0:ℝ) (2*q))
    (hL : ∀ j i, r t (f j i)≤L j i ∧ L j i≤r t (f j i)+w j)
    (hM : ∀ j i,M j i∈Icc (0:ℝ) (2*q))
    (hw : ∀ j,w j∈Icc (0:ℝ) 1)
    (hDrow : ∀ a,rawProxyWeightedRow f (fun _=>1) a≤2*D)
    (hWrow : ∀ a,rawProxyWeightedRow f w a≤1)
    (hC₀ : ∀ j i,|C j i|≤D⁻¹) (hC₁ : ∀ j i,|C j i|≤3*q^2)
    (hEq : ∀ a,HasDerivAt (fun s=>r s a-z s a)
      (rawProxySlotRow f (fun j i => -(rawProxyTriple L j-rawProxyTriple M j+
                                 E j i+C j i*(L j i-M j i))) a) t) :
    let δ := fun a=>r t a-z t a
    let G := fun j i=>L j i-r t (f j i)-(M j i-z t (f j i))
    let X := ∑ a,|δ a|
    let W := ∑ j,∑ i,|G j i|
    let Ww := ∑ j,∑ i,w j*|G j i|
    ∃ v,HasDerivWithinAt (fun s=>∑ a,|r s a-z s a|) v (Ici t) t ∧
      v≤(8*D*q^2+11)*X+21*q^2*W+15*Ww+∑ j,∑ i,|E j i| := by
  classical
  intro δ G X W Ww
  let F j i := -(rawProxyTriple L j-rawProxyTriple M j+E j i+C j i*(L j i-M j i))
  choose σ hσ hσd using fun a=>raw_proxy_right_derivative_signed_bit (hEq a).hasDerivWithinAt
  have hS (b : Bool) : rawProxySignedBit b=triadicSide b := rfl
  simp only [hS] at hσ hσd
  refine ⟨∑ a,triadicSide (σ a)*rawProxySlotRow f F a,HasDerivWithinAt.fun_sum (fun a _=>hσd a),?_⟩
  rw [raw_proxy_row_signed_fold]
  let g j i := L j i-r t (f j i)
  let Y j i := z t (f j i)+g j i
  have hg₀ (j : T) (i : Fin 3) : 0≤g j i := sub_nonneg.mpr (hL j i).1
  have hg₁ (j : T) (i : Fin 3) : g j i≤w j := by
    unfold g
    linarith only [(hL j i).2]
  have hL' (j : T) (i : Fin 3) : r t (f j i)+g j i=L j i := by unfold g; ring
  have hY (j : T) (i : Fin 3) : Y j i∈Icc (0:ℝ) (2*q+w j) :=
    ⟨add_nonneg (hz _).1 (hg₀ j i),add_le_add (hz _).2 (hg₁ j i)⟩
  have hM' (j : T) (i : Fin 3) : M j i∈Icc (0:ℝ) (2*q+w j) :=
    ⟨(hM j i).1,(hM j i).2.trans (le_add_of_nonneg_right (hw j).1)⟩
  have hG (j : T) (i : Fin 3) : Y j i-M j i=G j i := by unfold Y g G; ring
  have hDiff (j : T) (i : Fin 3) : L j i-M j i=δ (f j i)+G j i := by unfold δ G; ring
  let B j := triadicSide (σ (f j 0))+triadicSide (σ (f j 1))+triadicSide (σ (f j 2))
  have H₁ : (∑ j,-(rawProxyTriple L j-rawProxyTriple Y j)*B j) ≤ (8*D*q^2+5)*X := by
    simpa only [B,rawProxyTriple,hL',Y,X,δ] using
      raw_proxy_true_shifts_row_signed f (r t) (z t) g w σ hq hr
        (fun a=>(hz a).1) (fun a=>(hz a).2) hw hg₀ hg₁ hσ hDrow hWrow
  have H₂ : (∑ j,-(rawProxyTriple Y j-rawProxyTriple M j)*B j) ≤ 12*q^2*W+15*Ww := by
    simpa only [B,rawProxyTriple,hG,W,Ww] using
      raw_proxy_total_gate_shift_drift Y M w (fun j i=>σ (f j i)) hq hw hY hM'
  have H₃ : (∑ j,∑ i,-(E j i+C j i*(δ (f j i)+G j i))*triadicSide (σ (f j i))) ≤
      2*X+3*q^2*W+∑ j,∑ i,|E j i| := by
    simpa only [X,W] using raw_proxy_neutral_and_error_drift f δ G C E σ hD hq.1 hDrow hC₀ hC₁
  have hSum :
      (∑ j,∑ i,triadicSide (σ (f j i))*F j i) =
        (∑ j,-(rawProxyTriple L j-rawProxyTriple Y j)*B j)+
        (∑ j,-(rawProxyTriple Y j-rawProxyTriple M j)*B j)+
        ∑ j,∑ i,-(E j i+C j i*(δ (f j i)+G j i))*triadicSide (σ (f j i)) := by
    simp only [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    simp only [F,B,hDiff]
    ring
  rw [hSum]
  have hW : 0≤q^2*W := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun j _=>
    Finset.sum_nonneg (fun i _=>abs_nonneg (G j i))))
  have hX : 0≤X := Finset.sum_nonneg (fun a _=>abs_nonneg (δ a))
  linarith only [H₁,H₂,H₃,hW,hX]

#print axioms raw_proxy_physical_l1_right_drift
end
end JSP960.TrueFourCycle
