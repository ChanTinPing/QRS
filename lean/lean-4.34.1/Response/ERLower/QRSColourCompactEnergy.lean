module

public import Response.ERLower.QRSColourCompactChart
public import Response.ERLower.QRSColourCompact
@[expose] public section

open scoped Classical BigOperators
open Finset Real
noncomputable section
namespace Response.ERLower.QRSColour

variable {T A : Type} [TopologicalSpace T] [CompactSpace T] [Fintype A]

def compactPower (D : C(T×T,ℝ) →L[ℝ] ℝ) (Z G : C(T×T,ℝ))
    (hG : ∀ z,G z<1) (m : ℕ) := D (Z^m*inverseMap G hG)

def compactSeries (D : C(T×T,ℝ) →L[ℝ] ℝ) (Z G : C(T×T,ℝ))
    (hG : ∀ z,G z<1) (j : ℕ) :=
  compactPower D Z G hG (j+2)/(((j:ℝ)+1)*((j:ℝ)+2))

def gramCharge (D : C(T×T,ℝ) →L[ℝ] ℝ) (Z G : C(T×T,ℝ)) (hG : ∀ z,G z<1) :=
  D (entropyChart Z*inverseMap G hG)

theorem compact_square_geometric (δ : C(T,ℝ) →L[ℝ] ℝ) (D : C(T×T,ℝ) →L[ℝ] ℝ)
    (htens : rankOneLaw δ D) (K : ℝ) (p : C(T,ℝ)) (P : A → C(T,ℝ)) (m : ℕ)
    (r : ℝ) (hr0 : 0≤r) (hr : r<1)
    (hg : ∀ z, 0≤geometricArg K p z ∧ geometricArg K p z≤r)
    (hz : ∀ z, 0≤compactDot P z ∧ compactDot P z≤1) :
    HasSum (compactSquareLayer δ K p P m)
      (compactPower D (compactDot P) (geometricArg K p) (fun z => (hg z).2.trans_lt hr) m) := by
  have H := (compact_reciprocal_series K p P m r hr0 hr hg hz).map D.toAddMonoidHom D.continuous
  apply H.congr_fun
  intro t
  change compactSquareLayer δ K p P m t = D ((compactDot P)^m*(geometricArg K p)^t)
  have he (w : Fin m → A) :
      D (pairTensor (compactMixedTerm p P t w) (compactMixedTerm p P t w)) =
        δ (compactMixedTerm p P t w)*δ (compactMixedTerm p P t w) := htens _ _
  simp only [compact_tensor_expansion,map_smul,map_sum,compactSquareLayer,he,smul_eq_mul,pow_two]

theorem compact_gram_entropy_series (D : C(T×T,ℝ) →L[ℝ] ℝ) (Z G : C(T×T,ℝ))
    (r : ℝ) (hr : r<1) (hg : ∀ z,0≤G z ∧ G z≤r) (hz : ∀ z,0≤Z z ∧ Z z≤1) :
    HasSum (compactSeries D Z G (fun z => (hg z).2.trans_lt hr))
      (gramCharge D Z G (fun z => (hg z).2.trans_lt hr)) := by
  let U := inverseMap G (fun z => (hg z).2.trans_lt hr)
  have hU (z : T×T) : 0≤U z ∧ U z≤(1-r)⁻¹ := by
    have hG : 0<1-G z := sub_pos.mpr ((hg z).2.trans_lt hr)
    exact ⟨inv_nonneg.mpr hG.le, inv_anti₀ (sub_pos.mpr hr) (sub_le_sub_left (hg z).2 _)⟩
  have H := (compact_entropy_series Z U (inv_nonneg.mpr (sub_pos.mpr hr).le) hU hz).map
    D.toAddMonoidHom D.continuous
  apply H.congr_fun
  intro j
  change compactSeries D Z G _ j = D ((1/(((j:ℝ)+1)*((j:ℝ)+2))) • (Z^(j+2)*U))
  simp only [compactSeries,compactPower,U,map_smul,smul_eq_mul,div_eq_mul_inv,one_mul]
  ring

theorem compact_gram_controls (δ : C(T,ℝ) →L[ℝ] ℝ) (D : C(T×T,ℝ) →L[ℝ] ℝ)
    (htens : rankOneLaw δ D) (K : ℝ) (hK : 0≤K) (p : C(T,ℝ)) (P : A → C(T,ℝ))
    (r : ℝ) (hr0 : 0≤r) (hr : r<1)
    (hg : ∀ z, 0≤geometricArg K p z ∧ geometricArg K p z≤r)
    (hz : ∀ z, 0≤compactDot P z ∧ compactDot P z≤1) (j t : ℕ) :
    compactSquareLayer δ K p P (j+2) t/(((j:ℝ)+1)*((j:ℝ)+2)) ≤
      gramCharge D (compactDot P) (geometricArg K p) (fun z => (hg z).2.trans_lt hr) := by
  have H (m : ℕ) := compact_square_geometric δ D htens K p P m r hr0 hr hg hz
  have HH := compact_gram_entropy_series D (compactDot P) (geometricArg K p) r hr hg hz
  have hs (m t : ℕ) : 0≤compactSquareLayer δ K p P m t :=
    mul_nonneg (pow_nonneg hK _) (sum_nonneg (fun _ _ => sq_nonneg _))
  have hp (m : ℕ) : 0≤compactPower D (compactDot P) (geometricArg K p)
      (fun z => (hg z).2.trans_lt hr) m := (H m).nonneg (hs m)
  have h := HH.summable.le_tsum j (fun u _ => div_nonneg (hp _) (by positivity))
  rw [HH.tsum_eq] at h
  apply le_trans _ h
  unfold compactSeries
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← (H (j+2)).tsum_eq]
  exact (H (j+2)).summable.le_tsum t (fun u _ => hs _ u)

theorem compact_gram_strict_moment (δ : C(T,ℝ) →L[ℝ] ℝ) (D : C(T×T,ℝ) →L[ℝ] ℝ)
    (htens : rankOneLaw δ D) (K : ℝ) (hK : 0<K) (p : C(T,ℝ)) (P : A → C(T,ℝ))
    (r : ℝ) (hr0 : 0≤r) (hr : r<1)
    (hg : ∀ z, 0≤geometricArg K p z ∧ geometricArg K p z≤r)
    (hz : ∀ z, 0≤compactDot P z ∧ compactDot P z≤1)
    {j t : ℕ} {w : Fin (j+2) → A} (hn : δ (compactMixedTerm p P t w)≠0) :
    0<gramCharge D (compactDot P) (geometricArg K p) (fun z => (hg z).2.trans_lt hr) := by
  apply lt_of_lt_of_le _ (compact_gram_controls δ D htens K hK.le p P r hr0 hr hg hz j t)
  unfold compactSquareLayer
  have hh : (δ (compactMixedTerm p P t w))^2 ≤
      ∑ q : Fin (j+2) → A,(δ (compactMixedTerm p P t q))^2 :=
    single_le_sum (f:=fun q : Fin (j+2) → A => (δ (compactMixedTerm p P t q))^2)
      (fun x _ => sq_nonneg _) (mem_univ w)
  exact div_pos (mul_pos (pow_pos hK _) ((sq_pos_of_ne_zero hn).trans_le hh)) (by positivity)

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.compact_gram_strict_moment