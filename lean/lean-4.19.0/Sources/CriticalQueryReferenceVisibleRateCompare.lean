module

public import CriticalQueryReferenceCategoricalBatch
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable Poissonization
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem reference_one_sub_bern_power (q : ℝ) (k : ℕ) (hq : 0≤q) (hq₁ : q≤1) :
    1-(1-q)^k≤(k:ℝ)*q := by
  have H := one_sub_prod_le (univ : Finset (Fin k)) (fun _ => 1-q)
    (fun _ _ => ⟨sub_nonneg.mpr hq₁,sub_le_self _ hq⟩)
  simpa [prod_const,sum_const,nsmul_eq_mul] using H

omit [DecidableEq J] in
theorem reference_mark_rate_depletion_bill
    (a b : Option J→ℝ) (slot : J→ℝ) (hslot : ∀ j,0≤slot j)
    (r m q : ℝ) (L : ℕ) (hm : 0≤m) (hmr : m≤r) (hq : 0≤q) (hq₁ : q≤1)
    (hSlot : (∑ j,slot j)≤L)
    (ha : ∀ j,a (some j)=m*q^2*(1-q)^(L-1)*slot j)
    (hb : ∀ j,b (some j)=r*q^2*slot j)
    (hTot : (∑ j,a j)=(∑ j,b j)) :
    (∑ j,|a j-b j|)≤2*((r-m)*q^2*(L:ℝ)+m*q^3*(L:ℝ)^2) := by
  let D := r-m+m*(1-(1-q)^(L-1))
  have hpow : (1-q)^(L-1)≤1 := pow_le_one₀ (sub_nonneg.mpr hq₁) (sub_le_self _ hq)
  have hD : 0≤D := add_nonneg (sub_nonneg.mpr hmr) (mul_nonneg hm (sub_nonneg.mpr hpow))
  have hRate (j : J) : b (some j)-a (some j)=q^2*D*slot j := by rw [ha,hb]; unfold D; ring
  have hMarked (j : J) : |a (some j)-b (some j)|=q^2*D*slot j := by
    rw [abs_sub_comm,hRate,abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hD) (hslot j))]
  have hUn : a none-b none=∑ j,(b (some j)-a (some j)) := by
    rw [Fintype.sum_option,Fintype.sum_option] at hTot
    rw [sum_sub_distrib]
    linarith
  simp_rw [hRate,←mul_sum] at hUn
  rw [Fintype.sum_option,hUn,abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg q) hD) (sum_nonneg (fun j _ => hslot j))),
    show (∑ j : J,|a (some j)-b (some j)|)=q^2*D*(∑ j,slot j) by simp_rw [hMarked,mul_sum]]
  have hB := reference_one_sub_bern_power q (L-1) hq hq₁
  have hL : ((L-1:ℕ):ℝ)≤(L:ℝ) := by exact_mod_cast Nat.sub_le L 1
  have hBB := hB.trans (mul_le_mul_of_nonneg_right hL hq)
  have hD' : D≤r-m+m*((L:ℝ)*q) := add_le_add_right (mul_le_mul_of_nonneg_left hBB hm) _
  have hNon : 0≤(r-m)+m*((L:ℝ)*q) := add_nonneg (sub_nonneg.mpr hmr) (mul_nonneg hm (mul_nonneg (Nat.cast_nonneg _) hq))
  have hProd := mul_le_mul (mul_le_mul_of_nonneg_left hD' (sq_nonneg q)) hSlot
    (sum_nonneg (fun j _ => hslot j)) (mul_nonneg (sq_nonneg q) hNon)
  nlinarith

theorem reference_mark_poisson_ideal_rate_compare
    (a b : Option J→ℝ) (an : ∀ j,0≤a j) (bn : ∀ j,0≤b j)
    (slot : J→ℝ) (hslot : ∀ j,0≤slot j) (r m q : ℝ) (L W : ℕ)
    (hm : 0≤m) (hmr : m≤r) (hq : 0≤q) (hq₁ : q≤1)
    (hSlot : (∑ j,slot j)≤L)
    (ha : ∀ j,a (some j)=m*q^2*(1-q)^(L-1)*slot j)
    (hb : ∀ j,b (some j)=r*q^2*slot j)
    (hTot : (∑ j,a j)=(∑ j,b j)) :
    hsq (poiColors a an W) (poiColors b bn W)≤2*((r-m)*q^2*(L:ℝ)+m*q^3*(L:ℝ)^2) := by
  apply (pi_hsq_le _ _).trans
  exact (sum_le_sum (fun i _ => window_hsq_le_abs (a i) (b i) (an i) (bn i) (W+2))).trans
    (reference_mark_rate_depletion_bill a b slot hslot r m q L hm hmr hq hq₁ hSlot ha hb hTot)

end
end JSP960.CriticalQuery.Reference
