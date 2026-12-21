module

public import Response.SATSign.FaceGrid
@[expose] public section

namespace Response.SATSign
open Set

/-! The integer loop's mathematical contract. Witness proposal, including
clipping to an original cap, is separate from feasibility of the final
box. -/


theorem faceRadical_sound {E X Q b n p v q : ℤ}
    (hE : 0<E) (hX : 0<X) (hQ : 0<Q) (hscale : X*Q=E^2)
    (hb : 0≤b) (hb' : 2*b<E) (hn : 0<n) (hp : 0≤p) (hv : 0≤v) (hq : 0<q) :
    (faceRadical E b n p v q Q).Holds X
      (lossInverse ((b:ℝ)/E) ((n:ℝ)/E) (((p*v:ℤ):ℝ)/((q:ℝ)*(E:ℝ)^2))) := by
  have hEr : 0<(E:ℝ) := by exact_mod_cast hE
  have hQr : 0<(q:ℝ) := by exact_mod_cast hq
  have h₁ : 0≤(E-b)*n := mul_nonneg (by omega) hn.le
  have he : (E-b)*n ≤ (replyIntercept E b n p v q).lo := by
    unfold replyIntercept
    exact le_add_of_nonneg_right (Int.ediv_nonneg (mul_nonneg hp hv) hq.le)
  apply lossInverse_grid hE hX hQ hscale hb hb'
  · exact h₁.trans he
  · have hc := pow_le_pow_left₀ h₁ he 2
    have hd : ((E-2*b)*n)^2 = ((E-b)*n)^2-b*(2*E-3*b)*n^2 := by ring
    exact (show 0≤((E-b)*n)^2-b*(2*E-3*b)*n^2 from hd ▸ sq_nonneg _).trans
      (sub_le_sub_right hc _)
  · convert replyIntercept_sound (E:=E) (b:=b) (n:=n) (p:=p) (v:=v) hq using 2
    field_simp [hEr.ne',hQr.ne']

noncomputable def realReply (E p v q : ℤ) : ℝ :=
  ((p*v : ℤ):ℝ)/(q*(E:ℝ)^2)



theorem lossDeriv_of_le_inverse {b n r y : ℝ} (hb : 0≤b) (hb' : b<1/2)
    (hn : 0<n) (hr : 0≤r) (hy : 0≤y) (hy' : y≤lossInverse b n r) :
    deriv (loss b n) y≤r := by
  obtain ⟨_,hs⟩ := lossInverse_spec hb hb' hn hr
  rw [← hs]
  exact (loss_deriv_strictMono hb hb' hn (l:=0) (u:=lossInverse b n r) le_rfl).monotoneOn
    ⟨hy,hy'⟩ ⟨hy.trans hy',le_rfl⟩ hy'

theorem lossDeriv_of_inverse_le {b n r y : ℝ} (hb : 0≤b) (hb' : b<1/2)
    (hn : 0<n) (hr : 0≤r) (hy' : lossInverse b n r≤y) :
    r≤deriv (loss b n) y := by
  obtain ⟨hl,hs⟩ := lossInverse_spec hb hb' hn hr
  rw [← hs]
  exact (loss_deriv_strictMono hb hb' hn (l:=0) (u:=y) le_rfl).monotoneOn
    ⟨hl,hy'⟩ ⟨hl.trans hy',le_rfl⟩ hy'

theorem faceShrinkLo_sound {E X Q b n p v q old cap : ℤ}
    (hE : 0<E) (hX : 0<X) (hQ : 0<Q) (hscale : X*Q=E^2)
    (hb : 0≤b) (hb' : 2*b<E) (hn : 0<n) (hp : 0≤p) (hq : 0<q) (hOld : 0≤old) :
    let new := faceShrinkLo E b n p v q Q old cap
    old≤new ∧ (old=new ∨
      deriv (loss ((b:ℝ)/E) ((n:ℝ)/E)) ((new:ℝ)/X)≤realReply E p v q) := by
  unfold faceShrinkLo
  split_ifs with hv
  · constructor
    · exact le_max_left _ _
    · by_cases he : old ≤ min cap (faceRadical E b n p v q Q).lo
      · rw [max_eq_right he]
        refine Or.inr (lossDeriv_of_le_inverse ?_ ?_ ?_ ?_ ?_ ?_)
        · positivity
        · have h : 0<(E:ℝ) := by exact_mod_cast hE
          apply (div_lt_iff₀ h).2
          have h' : 2*(b:ℝ)<(E:ℝ) := by exact_mod_cast hb'
          linarith
        · positivity
        · unfold realReply
          positivity
        · have hh := hOld.trans he
          positivity
        · have h : 0<(X:ℝ) := by exact_mod_cast hX
          apply (div_le_iff₀ h).2
          have hL : ((min cap (faceRadical E b n p v q Q).lo : ℤ):ℝ)
              ≤ ((faceRadical E b n p v q Q).lo : ℝ) := by exact_mod_cast min_le_right cap _
          rw [mul_comm]
          exact hL.trans (faceRadical_sound hE hX hQ hscale hb hb' hn hp hv.le hq).1
      · exact Or.inl (max_eq_left (le_of_not_ge he)).symm
  · exact ⟨le_rfl,Or.inl rfl⟩

theorem faceShrinkHi_sound {E X Q b n p v q old : ℤ}
    (hE : 0<E) (hX : 0<X) (hQ : 0<Q) (hscale : X*Q=E^2)
    (hb : 0≤b) (hb' : 2*b<E) (hn : 0<n) (hp : 0≤p) (hq : 0<q) (hOld : 0≤old) :
    let new := faceShrinkHi E b n p v q Q old
    new≤old ∧ (old=new ∨
      realReply E p v q ≤ deriv (loss ((b:ℝ)/E) ((n:ℝ)/E)) ((new:ℝ)/X)) := by
  unfold faceShrinkHi
  split_ifs with hv
  · constructor
    · exact min_le_left _ _
    · by_cases he : old ≤ (faceRadical E b n p v q Q).hi
      · exact Or.inl (min_eq_left he).symm
      · rw [min_eq_right (le_of_not_ge he)]
        refine Or.inr (lossDeriv_of_inverse_le ?_ ?_ ?_ ?_ ?_)
        · positivity
        · have h : 0<(E:ℝ) := by exact_mod_cast hE
          apply (div_lt_iff₀ h).2
          have h' : 2*(b:ℝ)<(E:ℝ) := by exact_mod_cast hb'
          linarith
        · positivity
        · unfold realReply
          positivity
        · have h : 0<(X:ℝ) := by exact_mod_cast hX
          apply (le_div_iff₀ h).2
          rw [mul_comm]
          exact (faceRadical_sound hE hX hQ hscale hb hb' hn hp hv.le hq).2
  · refine ⟨hOld,Or.inr ?_⟩
    simp only [Int.cast_zero,zero_div,lossDeriv_zero (by positivity : (0:ℝ)<(n:ℝ)/E)]
    unfold realReply
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast mul_nonpos_of_nonneg_of_nonpos hp (le_of_not_gt hv)) (by positivity)

end Response.SATSign
