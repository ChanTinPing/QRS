module

public import SATDotNorthInteger
@[expose] public section

/-! Convert one outward integer snapshot to the actual real prune check.
The new endpoints are only data; there is no search algorithm in these
hypotheses. Unchanged endpoints require only their old interval bounds. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite
open Set Finset Real

variable {I : Type} [Fintype I]

structure IntegerStep (A : I→I→ℤ) (p n v : I→ℤ) (G b H Y C : ℤ)
    (L U l u : I→ℤ) : Prop where
  lower_within : ∀ i, L i≤l i ∧ l i≤U i
  upper_within : ∀ i, L i≤u i ∧ u i≤U i
  lower_ok : ∀ i, l i=L i ∨ ∃ m : ℤ, n i≤m ∧
    (n i)^2+l i*Y≤m^2 ∧ slopeNum G b (n i) m*(H*Y*C)≤
      intGradLow A L U p H Y C i*slopeDen G Y (v i) m
  upper_ok : ∀ i, u i=U i ∨ ∃ m : ℤ, n i≤m ∧
    m^2≤(n i)^2+u i*Y ∧ intGradHigh A L U p H Y C i*slopeDen G Y (v i) m≤
      slopeNum G b (n i) m*(H*Y*C)

private theorem decode_le {Y a b : ℤ} (hY : 0<Y) (h : a≤b) : decodeZ Y a≤decodeZ Y b := by
  have hd : (0:ℝ)<Y := by exact_mod_cast hY
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) hd.le

private theorem decode_pos {Y a : ℤ} (hY : 0<Y) (h : 0<a) : 0<decodeZ Y a :=
  div_pos (by exact_mod_cast h) (by exact_mod_cast hY)

private theorem state_sqrt_ge {Y n z : ℤ} (hY : 0<Y) (hn : 0<n) (hz : 0≤z) :
    decodeZ Y n≤√((decodeZ Y n)^2+decodeZ Y z) := by
  have hh : 0≤decodeZ Y z := by simpa only [decodeZ,Int.cast_zero,zero_div] using decode_le hY hz
  exact (le_sqrt (decode_pos hY hn).le (by positivity)).2 (le_add_of_nonneg_right hh)

private theorem check_sqrt_upper {Y n z m : ℤ} (hY : 0<Y) (hm : 0≤m)
    (hs : n^2+z*Y≤m^2) : √((decodeZ Y n)^2+decodeZ Y z) ≤ decodeZ Y m := by
  have hY' : (0:ℝ)<Y := by exact_mod_cast hY
  have hs' : (n:ℝ)^2+(z:ℝ)*Y≤(m:ℝ)^2 := by exact_mod_cast hs
  refine sqrt_le_iff.mpr ⟨div_nonneg (by exact_mod_cast hm) hY'.le,?_⟩
  unfold decodeZ
  have h := div_le_div_of_nonneg_right hs' (sq_nonneg (Y:ℝ))
  convert h using 1 <;> field_simp [hY'.ne']

private theorem check_sqrt_lower {Y n z m : ℤ} (hY : 0<Y) (hm : 0≤m)
    (hs : m^2≤n^2+z*Y) : decodeZ Y m≤√((decodeZ Y n)^2+decodeZ Y z) := by
  have hY' : (0:ℝ)<Y := by exact_mod_cast hY
  have hs' : (m:ℝ)^2≤(n:ℝ)^2+(z:ℝ)*Y := by exact_mod_cast hs
  have h : (decodeZ Y m)^2≤(decodeZ Y n)^2+decodeZ Y z := by
    unfold decodeZ
    have h := div_le_div_of_nonneg_right hs' (sq_nonneg (Y:ℝ))
    convert h using 1 <;> field_simp [hY'.ne']
  exact (le_sqrt (div_nonneg (by exact_mod_cast hm) hY'.le) ((sq_nonneg _).trans h)).2 h

theorem IntegerStep.to_checked {A : I→I→ℤ} {p n v L U l u : I→ℤ} {G b H Y C : ℤ}
    (hG : 0<G) (hH : 0<H) (hY : 0<Y) (hC : 0<C)
    (hr : 1/2<1-decodeZ G b) (hr' : 1-decodeZ G b≤1)
    (hn : ∀ i,0<n i) (hv : ∀ i,0<v i) (hL : ∀ i,0≤L i)
    (h : IntegerStep A p n v G b H Y C L U l u) :
    CheckedPrune (fun j k=>decodeZ H (A j k)) (fun j=>decodeZ C (p j)) (fun j=>1/(v j:ℝ))
      (fun j=>decodeZ Y (n j)) (1-decodeZ G b) (intWindow Y L U) (intWindow Y l u) := by
  have hD : 0<H*Y*C := mul_pos (mul_pos hH hY) hC
  have hD' : (0:ℝ)<((H*Y*C:ℤ):ℝ) := by exact_mod_cast hD
  refine ⟨fun i=>⟨decode_le hY (h.lower_within i).1,decode_le hY (h.lower_within i).2⟩,
    fun i=>⟨decode_le hY (h.upper_within i).1,decode_le hY (h.upper_within i).2⟩,?_,?_⟩
  · intro i
    rcases h.lower_ok i with he|⟨m,hm₀,hs,hg⟩
    · exact Or.inl (congrArg (decodeZ Y) he)
    right
    rw [(int_grad_decode hH hY hC A L U p i).1]
    have hm := (hn i).trans_le hm₀
    have he : (0:ℝ)<(slopeDen G Y (v i) m:ℝ) := by
      have hh : 0<slopeDen G Y (v i) m := by
        unfold slopeDen
        exact mul_pos (mul_pos (mul_pos (mul_pos (by decide) (hv i)) hY) hG) hm
      exact_mod_cast hh
    have hz : 0≤l i := (hL i).trans (h.lower_within i).1
    have hU := check_sqrt_upper hY hm.le hs
    have hR := (lossSlope_strictOn hr hr' (decode_pos hY (hn i))).monotoneOn
      (state_sqrt_ge hY (hn i) hz) (decode_le hY hm₀) hU
    have hPay : (1/(v i:ℝ))*lossSlope (1-decodeZ G b) (decodeZ Y m) (decodeZ Y (n i))≤
        decodeZ (H*Y*C) (intGradLow A L U p H Y C i) := by
      rw [← decode_slope hG hY (hv i) hm,decodeZ]
      apply (div_le_div_iff₀ he hD').2
      exact_mod_cast hg
    exact (mul_le_mul_of_nonneg_left hR (div_nonneg zero_le_one (by exact_mod_cast (hv i).le))).trans hPay
  · intro i
    rcases h.upper_ok i with he|⟨m,hm₀,hs,hg⟩
    · exact Or.inl (congrArg (decodeZ Y) he)
    right
    rw [(int_grad_decode hH hY hC A L U p i).2]
    have hm := (hn i).trans_le hm₀
    have he : (0:ℝ)<(slopeDen G Y (v i) m:ℝ) := by
      have hh : 0<slopeDen G Y (v i) m := by
        unfold slopeDen
        exact mul_pos (mul_pos (mul_pos (mul_pos (by decide) (hv i)) hY) hG) hm
      exact_mod_cast hh
    have hz : 0≤u i := (hL i).trans (h.upper_within i).1
    have hU := check_sqrt_lower hY hm.le hs
    have hR := (lossSlope_strictOn hr hr' (decode_pos hY (hn i))).monotoneOn
      (decode_le hY hm₀) (state_sqrt_ge hY (hn i) hz) hU
    have hPay : decodeZ (H*Y*C) (intGradHigh A L U p H Y C i)≤
        (1/(v i:ℝ))*lossSlope (1-decodeZ G b) (decodeZ Y m) (decodeZ Y (n i)) := by
      rw [← decode_slope hG hY (hv i) hm,decodeZ]
      apply (div_le_div_iff₀ hD' he).2
      exact_mod_cast hg
    exact hPay.trans (mul_le_mul_of_nonneg_left hR (div_nonneg zero_le_one (by exact_mod_cast (hv i).le)))

#print axioms IntegerStep.to_checked
end Response.SATSign.Middle.NorthFinite
