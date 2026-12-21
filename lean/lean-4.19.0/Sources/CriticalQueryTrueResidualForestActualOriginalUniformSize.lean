module

public import CriticalQueryTrueResidualForestActualOriginalSize
public import CriticalQueryTrueResidualForestActualOriginalAnchorBudget
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable
open scoped Topology Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

theorem forest_original_base_size_bias (R k D σ : ℝ) (hR : 8≤R)
    (hk : 0≤k) (hkU : k≤2*R) (hD : 0≤D) (hDU : D≤2*R) (hσ : 0≤σ) :
    k*(2*((D+1)/(R^2-k))^2+(D+1)*k/(R^2*(R^2-k)))+k/R^2*(σ+1)≤(218+2*σ)/R := by
  let N := R^2
  let es := k*(2*((D+1)/(N-k))^2+(D+1)*k/(N*(N-k)))+k/N*(σ+1)
  have r0 : 0<R := by linarith only [hR]
  have hN : 0<N := by unfold N; positivity
  have hD3 : D+1≤3*R := by linarith only [hDU,hR]
  have hNc : R^2/2≤N-k := by unfold N; nlinarith only [hkU,mul_le_mul_of_nonneg_right hR r0.le]
  have hnC : 0<N-k := (by positivity : 0<R^2/2).trans_le hNc
  have hq : k/N≤2/R := (div_le_div_of_nonneg_right hkU hN.le).trans_eq (by unfold N; field_simp; ring)
  have hZs : (D+1)/(N-k)≤6/R := ((div_le_div_of_nonneg_right hD3 hnC.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hNc)).trans_eq (by field_simp; ring)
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

  exact hS

theorem forest_uniform_original_size_tail
    (G : SimpleGraph X) [DecidableRel G.Adj] (V : Finset X) (k D : ℕ) (R M σ : ℝ)
    (hR : 20000≤R) (hV : (V.card:ℝ)=R^2) (hk : (k:ℝ)≤2*R)
    (hD : (D:ℝ)≤2*R) (hDeg : ∀ x∈V,(V.filter (G.Adj x)).card≤D)
    (hM : 0≤M) (hM' : M≤3*R/4) (hσ : 0≤σ) (hσ' : σ≤R/400)
    (hCorr : ∀ y∈V,|((V.filter (G.Adj y)).card:ℝ)-M|≤σ) :
    sliceMean V k (fun S=>if ((residualClosedHole G V S).card:ℝ)<(V.card:ℝ)/8 then (1:ℝ) else 0)≤
      2*Real.exp (-R/131072) := by
  have hR0 : 0<R := by linarith only [hR]
  have hRoom : (k:ℝ)+2*((D:ℝ)+1)<(V.card:ℝ) := by
    rw [hV]
    nlinarith only [hk,hD,hR,mul_le_mul_of_nonneg_right hR hR0.le]
  have hRoom' : k+2*(D+1)<V.card := by exact_mod_cast hRoom
  have hB := forest_original_base_size_bias R k D σ (by linarith only [hR])
    (Nat.cast_nonneg _) hk (Nat.cast_nonneg _) hD hσ
  have hB' : (218+2*σ)/R≤1/40 := by
    apply (div_le_iff₀ hR0).mpr
    linarith only [hR,hσ']
  refine forest_original_base_size_good G V k D (by omega) (by omega) hDeg R M σ
    (by linarith only [hR]) hV hk hD hM hM' hCorr ?_
  unfold forestHoleSizeCenterBudget
  rw [hV]
  exact hB.trans hB'

#print axioms forest_uniform_original_size_tail
end
end JSP960.CriticalQuery.FixedSample
