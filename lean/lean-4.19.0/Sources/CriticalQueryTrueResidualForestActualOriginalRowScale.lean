module

public import CriticalQueryTrueResidualForestActualOriginalDensityScales
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

theorem forest_original_row_center_scale (R k D B K d p σ ts tr : ℝ)
    (hR : 8≤R) (hk : 0≤k) (hkU : k≤2*R)
    (hD : 0≤D) (hDU : D≤2*R) (hB : 0≤B) (hK : 0≤K)
    (hd : 0≤d) (hdU : d≤2*R) (hpU : p≤2/R)
    (hσ : 0≤σ) (hs : 0≤ts) :
    let N := R^2
    let N₀ := N-(D+1)
    let es := k*(2*((D+1)/(N-k))^2+(D+1)*k/(N*(N-k)))+k/N*(σ+1)
    let er := k*(2*(D/(N₀-k))^2+D*k/(N₀*(N₀-k)))+
      (k/N₀)*(σ+(B+1))+d*(K/N₀+k*(D+1)/(N*N₀))
    tr+K*(B+1)+D*er+σ+p*(ts+K*(D+1)+N*es)
      ≤ tr+2*ts/R+13*σ+1400*(1+B+K*(B+1)) := by
  dsimp only
  let N := R^2
  let N₀ := N-(D+1)
  let es := k*(2*((D+1)/(N-k))^2+(D+1)*k/(N*(N-k)))+k/N*(σ+1)
  let er := k*(2*(D/(N₀-k))^2+D*k/(N₀*(N₀-k)))+
    (k/N₀)*(σ+(B+1))+d*(K/N₀+k*(D+1)/(N*N₀))
  have r0 : 0<R := by linarith only [hR]
  have hN : 0<N := by unfold N; positivity
  have hD3 : D+1≤3*R := by linarith only [hDU,hR]
  have hNc : R^2/2≤N-k := by unfold N; nlinarith only [hkU,mul_le_mul_of_nonneg_right hR r0.le]
  have hN0 : R^2/2≤N₀ := by unfold N₀ N; nlinarith only [hD3,mul_le_mul_of_nonneg_right hR r0.le]
  have hNJ : R^2/4≤N₀-k := by
    unfold N₀ N
    nlinarith only [hkU,hD3,mul_le_mul_of_nonneg_right hR r0.le]
  have hnC : 0<N-k := (by positivity : 0<R^2/2).trans_le hNc
  have hn0 : 0<N₀ := (by positivity : 0<R^2/2).trans_le hN0
  have hnJ : 0<N₀-k := (by positivity : 0<R^2/4).trans_le hNJ
  have hq : k/N≤2/R := (div_le_div_of_nonneg_right hkU hN.le).trans_eq (by unfold N; field_simp; ring)
  have hq0 : k/N₀≤4/R := ((div_le_div_of_nonneg_right hkU hn0.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hN0)).trans_eq (by field_simp; ring)
  have hZs : (D+1)/(N-k)≤6/R := ((div_le_div_of_nonneg_right hD3 hnC.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hNc)).trans_eq (by field_simp; ring)
  have hZr : D/(N₀-k)≤8/R := ((div_le_div_of_nonneg_right hDU hnJ.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hNJ)).trans_eq (by field_simp; ring)
  have hSquare (q u H : ℝ) (hqn : 0≤q) (hqu : q≤u/R) (hHn : 0≤H) (hHu : H≤u/R)
      (hu : 0≤u) :
      k*(2*q^2+q*H)≤6*u^2/R := by
    have hq2 := pow_le_pow_left₀ hqn hqu 2
    have hqH := mul_le_mul hqu hHu hHn (by positivity)
    exact (mul_le_mul hkU (add_le_add (mul_le_mul_of_nonneg_left hq2 (by norm_num)) hqH)
      (by positivity) (by positivity)).trans_eq (by field_simp; ring)
  have hS : es≤(218+2*σ)/R := by
    have hZ : (D+1)*k/(N*(N-k))=((D+1)/(N-k))*(k/N) := by rw [div_mul_div_comm,mul_comm (N-k) N]
    have h := hSquare ((D+1)/(N-k)) 6 (k/N) (by positivity) hZs (by positivity)
      (hq.trans (div_le_div_of_nonneg_right (by norm_num) r0.le)) (by norm_num)
    unfold es
    rw [hZ]
    exact (add_le_add h (mul_le_mul_of_nonneg_right hq (show 0≤σ+1 by positivity))).trans_eq (by ring)
  have hRr : er≤(412+4*σ+4*B+4*K)/R := by
    have hZ : D*k/(N₀*(N₀-k))=(D/(N₀-k))*(k/N₀) := by rw [div_mul_div_comm,mul_comm (N₀-k) N₀]
    have h := hSquare (D/(N₀-k)) 8 (k/N₀) (by positivity) hZr (by positivity)
      (hq0.trans (div_le_div_of_nonneg_right (by norm_num) r0.le)) (by norm_num)
    have hKterm : K/N₀≤2*K/R^2 :=
      (div_le_div_of_nonneg_left hK (by positivity) hN0).trans_eq (by field_simp; ring)
    have hDterm : k*(D+1)/(N*N₀)≤12/R^2 := by
      rw [show k*(D+1)/(N*N₀)=(k/N₀)*((D+1)/N) by rw [div_mul_div_comm,mul_comm N₀ N,mul_comm k (D+1)]]
      have hDt : (D+1)/N≤3/R := (div_le_div_of_nonneg_right hD3 hN.le).trans_eq (by unfold N; field_simp; ring)
      exact (mul_le_mul hq0 hDt (by positivity) (by positivity)).trans_eq (by ring)
    have hT : d*(K/N₀+k*(D+1)/(N*N₀))≤(4*K+24)/R :=
      (mul_le_mul hdU (add_le_add hKterm hDterm) (by positivity) (by positivity)).trans_eq (by field_simp; ring)
    unfold er
    rw [hZ]
    exact (add_le_add (add_le_add h (mul_le_mul_of_nonneg_right hq0 (by positivity))) hT).trans_eq (by ring)
  have hE1 : D*er≤2*(412+4*σ+4*B+4*K) := by
    have hEr : 0≤er := by unfold er; positivity
    exact (mul_le_mul hDU hRr hEr (by positivity)).trans_eq (by field_simp; ring)
  have hE2 : p*(ts+K*(D+1)+N*es)≤2*ts/R+6*K+2*(218+2*σ) := by
    have hEs : 0≤es := by unfold es; positivity
    have hZ : ts+K*(D+1)+N*es≤ts+K*(3*R)+N*((218+2*σ)/R) :=
      add_le_add (add_le_add (le_refl ts) (mul_le_mul_of_nonneg_left hD3 hK))
        (mul_le_mul_of_nonneg_left hS hN.le)
    exact (mul_le_mul hpU hZ (by positivity) (by positivity)).trans_eq (by unfold N; field_simp; ring)
  have hQ : 0≤K*B := mul_nonneg hK hB
  change tr+K*(B+1)+D*er+σ+p*(ts+K*(D+1)+N*es)≤_
  have hh := add_le_add (add_le_add_right (add_le_add_left hE1 (tr+K*(B+1))) σ) hE2
  exact hh.trans (by nlinarith only [hQ,hB,hK])

#print axioms forest_original_row_center_scale
end
end JSP960.CriticalQuery.FixedSample
