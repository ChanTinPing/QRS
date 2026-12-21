module

public import SATReverseInvMoments
@[expose] public section

/-! Origin endpoint for the actual two signed fractional warning maps.
We do not assume integrability of the inverse of the field itself. -/
noncomputable section
open scoped Topology
open Filter Set
namespace Response.SATModel.ReverseReport

def markN (x b V : ℝ) : ℝ := 1-x*b*V
def positiveOrigin (U V C b x : ℝ) : ℝ :=
  (b*(1-U)*(1-V)/(markN x b V)^2)^2 / ((U+x*b*C)/(markN x b V))
def negativeOrigin (V b x : ℝ) : ℝ :=
  (-b*V*(1-V)/(markN x b V)^2)^2 / (((1-x*b)*V)/(markN x b V))

theorem markN_floor {x b V : ℝ}
    (hx : x ∈ Icc 0 1) (hb : b ∈ Ico 0 1) (hv : V ∈ Icc 0 1) :
    1-b ≤ markN x b V := by
  unfold markN
  exact sub_le_sub_left
    ((mul_le_of_le_one_right (mul_nonneg hx.1 hb.1) hv.2).trans
      (mul_le_of_le_one_left hb.1 hx.2)) 1

theorem positiveOrigin_scaled_le {U V C b x : ℝ}
    (hu : U ∈ Icc 0 1) (hv : V ∈ Ico 0 1) (hb : b ∈ Ico 0 1)
    (hx : x ∈ Ioc 0 1) (hC : C=1-U-V) (hc : 0<C) :
    x*positiveOrigin U V C b x ≤ b/(1-b)^3 := by
  by_cases hB : b=0
  · simp [positiveOrigin,hB]
  have hb0 : 0<b := lt_of_le_of_ne hb.1 (Ne.symm hB)
  let N := markN x b V
  have hNb : 1-b ≤ N := markN_floor ⟨hx.1.le,hx.2⟩ hb ⟨hv.1,hv.2.le⟩
  have hn : 0<N := (sub_pos.mpr hb.2).trans_le hNb
  have hxb : x*b≤1 := (mul_le_of_le_one_left hb.1 hx.2).trans hb.2.le
  have hLow : x*b*(1-V) ≤ U+x*b*C := by
    rw [hC]
    have hm := mul_le_of_le_one_left hu.1 hxb
    nlinarith only [hm]
  have hp : 0<U+x*b*C := add_pos_of_nonneg_of_pos hu.1 (mul_pos (mul_pos hx.1 hb0) hc)
  have hs : x*positiveOrigin U V C b x =
      x*(b*(1-U)*(1-V))^2 / (N^3*(U+x*b*C)) := by
    unfold positiveOrigin
    have hn' : markN x b V ≠ 0 := hn.ne'
    dsimp [N]
    field_simp [hn',hp.ne']
  rw [hs]
  have hA : (1-U)^2 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hu.2) (sub_le_self 1 hu.1)
  have hB' : (1-V)^2 ≤ (1-V) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv.2.le) hv.1]
  have hNum : x*(b*(1-U)*(1-V))^2 ≤ x*b*b*(1-V) := by
    have h₀ := mul_le_mul hA hB' (sq_nonneg _) zero_le_one
    have ht := mul_le_mul_of_nonneg_left h₀ (mul_nonneg hx.1.le (sq_nonneg b))
    nlinarith only [ht]
  have hBase : x*(b*(1-U)*(1-V))^2 ≤ b*(U+x*b*C) :=
    hNum.trans (by nlinarith only [mul_le_mul_of_nonneg_left hLow hb.1])
  refine ((div_le_iff₀ (mul_pos (pow_pos hn 3) hp)).mpr ?_ :
      x*(b*(1-U)*(1-V))^2/(N^3*(U+x*b*C)) ≤ b/N^3).trans ?_
  · rw [show b/N^3*(N^3*(U+x*b*C))=b*(U+x*b*C) by field_simp [hn.ne']]
    exact hBase
  · exact div_le_div_of_nonneg_left hb.1 (pow_pos (sub_pos.mpr hb.2) _) (pow_le_pow_left₀ (sub_nonneg.mpr hb.2.le) hNb _)

theorem negativeOrigin_le {V b x : ℝ} (hv : V ∈ Icc 0 1) (hb : b ∈ Ico 0 1)
    (hx : x ∈ Icc 0 1) :
    negativeOrigin V b x ≤ b^2/(1-b)^4 := by
  by_cases hV : V=0
  · rw [hV]
    have he : negativeOrigin 0 b x = 0 := by simp [negativeOrigin]
    exact he.trans_le (div_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr hb.2.le) _))
  have hv0 : 0<V := lt_of_le_of_ne hv.1 (Ne.symm hV)
  let N := markN x b V
  let M := 1-x*b
  have hNb : 1-b ≤ N := markN_floor hx hb hv
  have hMb : 1-b ≤ M := sub_le_sub_left (mul_le_of_le_one_left hb.1 hx.2) _
  have hn := (sub_pos.mpr hb.2).trans_le hNb
  have hm := (sub_pos.mpr hb.2).trans_le hMb
  have hEq : negativeOrigin V b x = b^2*V*(1-V)^2/(M*N^3) := by
    change (-b*V*(1-V)/N^2)^2 / ((M*V)/N) = _
    field_simp [hn.ne',hm.ne',hv0.ne']
  rw [hEq]
  have hlim : V*(1-V)^2 ≤ 1 :=
    (mul_le_of_le_one_right hv.1 (pow_le_one₀ (sub_nonneg.mpr hv.2) (sub_le_self 1 hv.1))).trans hv.2
  have hN : b^2*V*(1-V)^2 ≤ b^2 := by
    have ht := mul_le_mul_of_nonneg_left hlim (sq_nonneg b)
    nlinarith only [ht]
  have hD : (1-b)^4 ≤ M*N^3 := by
    rw [show (1-b)^4=(1-b)*(1-b)^3 by ring]
    exact mul_le_mul hMb (pow_le_pow_left₀ (sub_nonneg.mpr hb.2.le) hNb _) (pow_nonneg (sub_nonneg.mpr hb.2.le) _) hm.le
  exact (div_le_div_of_nonneg_right hN (mul_nonneg hm.le (pow_nonneg hn.le _))).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (sub_pos.mpr hb.2) _) hD)

theorem positiveOrigin_scaled_limit {U V C b : ℝ}
    (hv : V ∈ Ico 0 1) (hb : b ∈ Ico 0 1) (hC : C=1-U-V) :
    Tendsto (fun x => x*positiveOrigin U V C b x) (𝓝[>] (0:ℝ))
      (𝓝 (if U=0 then b*(1-V) else 0)) := by
  have hN : Continuous (fun x => markN x b V) := by unfold markN; fun_prop
  have hN0 : markN 0 b V ≠ 0 := by simp [markN]
  by_cases hU : U=0
  · rw [ite_eq_left hU]
    by_cases hB : b=0
    · rw [hB,zero_mul]
      simp [positiveOrigin]
    · have hBC : 0<b := lt_of_le_of_ne hb.1 (Ne.symm hB)
      have hV : 0<1-V := sub_pos.mpr hv.2
      have hO : Tendsto (fun x => b*(1-V)/(markN x b V)^3)
          (𝓝[>] (0:ℝ)) (𝓝 (b*(1-V))) := by
        have hd : ContinuousAt (fun x : ℝ => (markN x b V)^3) 0 :=
          (hN.continuousAt (x := 0)).pow 3
        have hnz : (fun x : ℝ => (markN x b V)^3) 0 ≠ 0 := pow_ne_zero 3 hN0
        have hf : ContinuousAt (fun x : ℝ => b*(1-V)/(markN x b V)^3) 0 :=
          continuousAt_const.div hd hnz
        simpa [markN] using hf.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
      refine hO.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with x hx
      have hn := (sub_pos.mpr hb.2).trans_le (markN_floor ⟨hx.1.le,hx.2.le⟩ hb ⟨hv.1,hv.2.le⟩)
      rw [hU] at hC
      simp only [sub_zero] at hC
      rw [hU,hC]
      unfold positiveOrigin
      field_simp [hn.ne',hx.1.ne',hBC.ne',hV.ne']
      ring
  · rw [ite_eq_right hU]
    have hn : ContinuousAt (fun x => (b*(1-U)*(1-V)/(markN x b V)^2)^2) 0 :=
      (continuousAt_const.div ((hN.continuousAt (x:=0)).pow 2) (pow_ne_zero _ hN0)).pow 2
    have hu' : ContinuousAt (fun x : ℝ => U+x*b*C) 0 := by fun_prop
    have hd : ContinuousAt (fun x => (U+x*b*C)/markN x b V) 0 :=
      hu'.div hN.continuousAt hN0
    have hd0 : (U+0*b*C)/markN 0 b V ≠ 0 := by simpa [markN] using hU
    have hp : ContinuousAt (fun x => positiveOrigin U V C b x) 0 := hn.div hd hd0
    have hf : ContinuousAt (fun x : ℝ => x*positiveOrigin U V C b x) 0 :=
      continuous_id.continuousAt.mul hp
    simpa only [zero_mul] using hf.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))

theorem negativeOrigin_scaled_limit {V b : ℝ} (hv : V ∈ Icc 0 1) (hb : b ∈ Ico 0 1) :
    Tendsto (fun x => x*negativeOrigin V b x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine squeeze_zero' (g := fun x => x*(b^2/(1-b)^4)) ?_ ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with x hx
    have hN := (sub_pos.mpr hb.2).trans_le (markN_floor ⟨hx.1.le,hx.2.le⟩ hb hv)
    have hm : 0≤1-x*b :=
      sub_nonneg.mpr ((mul_le_of_le_one_left hb.1 hx.2.le).trans hb.2.le)
    exact mul_nonneg hx.1.le (div_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg hm hv.1) hN.le))
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with x hx
    exact mul_le_mul_of_nonneg_left (negativeOrigin_le hv hb ⟨hx.1.le,hx.2.le⟩) hx.1.le
  · simpa using ((continuous_id.continuousAt (x:=(0:ℝ))).mul_const
      (b^2/(1-b)^4)).continuousWithinAt.tendsto (s:=Ioi (0:ℝ))

theorem two_end_weight {S T : ℝ → ℝ} {q q' C : ℝ}
    (hqq : q<q') (hq' : 0≤q') (hC : 0≤C)
    (hS : ∀ x ∈ Ioo (0:ℝ) 1, S x≤q/(1-x))
    {d : ℝ}
    (h0 : ∀ x ∈ Ioo (0:ℝ) 1, x<d → T x≤q'/x)
    (h1 : ∀ x ∈ Ioo (0:ℝ) 1, d≤x → T x≤C) :
    ∃ η : ℝ,0<η ∧ ∀ x ∈ Ioo (0:ℝ) 1,
      S x+η*T x≤q'*((1-x)⁻¹+η/x) := by
  let η := (q'-q)/(C+1)
  have hη : 0<η := div_pos (sub_pos.mpr hqq) (by positivity)
  refine ⟨η,hη,?_⟩
  intro x hx
  by_cases hl : x<d
  · calc
      _ ≤ q/(1-x)+η*(q'/x) := add_le_add (hS x hx) (mul_le_mul_of_nonneg_left (h0 x hx hl) hη.le)
      _ ≤ q'/(1-x)+η*(q'/x) :=
        add_le_add (div_le_div_of_nonneg_right hqq.le (sub_nonneg.mpr hx.2.le)) le_rfl
      _ = _ := by ring
  · have hηC : η*C ≤ q'-q := by
      have hh : η*(C+1)=q'-q := by
        unfold η
        rw [div_mul_cancel₀ _ (by positivity)]
      nlinarith only [hh,hη.le]
    have hH : 1≤(1-x)⁻¹ := (one_le_inv₀ (sub_pos.mpr hx.2)).mpr (sub_le_self 1 hx.1.le)
    have h := add_le_add (hS x hx) (mul_le_mul_of_nonneg_left (h1 x hx (le_of_not_gt hl)) hη.le)
    have hE := mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr hqq.le)
    have hN : 0≤q'*(η/x) := mul_nonneg hq' (div_nonneg hη.le hx.1.le)
    rw [div_eq_mul_inv] at h
    linarith only [h,hηC,hE,hN,show q'*((1-x)⁻¹+η/x)=q'*(1-x)⁻¹+q'*(η/x) by ring]

#print axioms positiveOrigin_scaled_le
#print axioms negativeOrigin_le
#print axioms positiveOrigin_scaled_limit
#print axioms negativeOrigin_scaled_limit
#print axioms two_end_weight
end Response.SATModel.ReverseReport
