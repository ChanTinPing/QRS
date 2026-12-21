module

public import Response.SATSign.FaceTailJensen
public import Response.SATSign.InverseBudget
public import Response.SATSign.SchurPrior
@[expose] public section

namespace Response.SATSign
open Response.ER (Law UnitInterval)
open Response.SATModel (moment invMoment)
open Response.SAT (Regular independent)
open MeasureTheory Finset

noncomputable def pairOdds (p : UnitInterval × UnitInterval) : ℝ :=
  (p.1.val*p.2.val)/(1-p.1.val*p.2.val)

theorem pairOdds_int {ρ : Law} (hρ : Regular ρ) :
    Integrable pairOdds (independent ρ ρ) ∧
    (∫ p,pairOdds p ∂independent ρ ρ)=pairInv ρ-1 := by
  let f := fun p : UnitInterval × UnitInterval=>(Response.SAT.stay p)⁻¹-1
  have hi : Integrable f (independent ρ ρ) := (pairInv_integrable hρ).sub (integrable_const _)
  have he : pairOdds =ᵐ[independent ρ ρ] f := by
    have hp : ∀ᵐ p : UnitInterval × UnitInterval ∂independent ρ ρ,p.1.val<1 :=
      Measure.quasiMeasurePreserving_fst.ae hρ.1
    filter_upwards [hp] with p hp
    have h := (mul_le_of_le_one_right p.1.property.1 p.2.property.2).trans_lt hp
    unfold f pairOdds Response.SAT.stay
    field_simp [ne_of_gt (sub_pos.mpr h)]
    <;> ring
  refine ⟨hi.congr he.symm,?_⟩
  rw [integral_congr_ae he]
  unfold f pairInv
  rw [integral_sub (pairInv_integrable hρ) (integrable_const _),integral_const,probReal_univ,one_smul]

def first32Hi (k : Fin 32) : ℤ := (Schur.boundAt k.val).2.hi

theorem first32Hi_data (k : Fin 32) :
    Schur.boundAt k.val∈orbitLimits ∧ (Schur.boundAt k.val).1=k.val+1 ∧ 0≤first32Hi k := by
  decide +kernel +revert

theorem first32Hi_odds_data :
    100*((∑ k : Fin 32,(first32Hi k)^2)+2*first32Hi ⟨31,by decide⟩*orbitScale)≤41*orbitScale^2 := by
  decide +kernel

theorem first32Hi_moment {ρ : Law} (hρ : InOrbitLimits ρ) (k : Fin 32) :
    moment ρ (k.val+1)≤(first32Hi k:ℝ)/(orbitScale:ℝ) := by
  obtain ⟨hm,hi,_⟩ := first32Hi_data k
  have h := hρ _ hm
  unfold Box.Holds at h
  rw [hi] at h
  have hs : 0<(orbitScale:ℝ) := by norm_num [orbitScale]
  exact (le_div_iff₀ hs).2 (by simpa [first32Hi,mul_comm] using h.2)

/-- The selected law needs only the first 32 consecutive moment bounds:
the unchanged inverse cap pays for all higher orders at once. -/
theorem pairOdds_le_selected {ρ : Law} (hρ : Regular ρ ∧ invMoment ρ≤5)
    (hbox : InOrbitLimits ρ) :
    (∫ p,pairOdds p ∂independent ρ ρ)≤41/100 := by
  rw [(pairOdds_int hρ.1).2,pairInv_series hρ.1]
  have hs := (true_squared_tail hρ 0).1
  have hs0 : Summable (fun j=>(moment ρ j)^2) := (summable_nat_add_iff 1).mp
    (by simpa only [zero_add] using hs)
  have H := hs0.sum_add_tsum_nat_add 33
  rw [sum_range_succ'] at H
  simp only [moment_zero,one_pow] at H
  have ht := (true_squared_tail hρ 32).2
  have ht' : (∑' i : ℕ,(moment ρ (i+33))^2)≤2*moment ρ 32 := by
    have hh : (∑ i∈range 32,moment ρ (i+1))≥0 :=
      sum_nonneg fun i _=>(Response.SATModel.moment_mem ρ (i+1)).1
    have hm := (Response.SATModel.moment_mem ρ 32).1
    simp_rw [show ∀ j : ℕ,32+j+1=j+33 by intro; omega] at ht
    nlinarith only [ht,mul_nonneg hh hm]
  have h32 : moment ρ 32≤(first32Hi ⟨31,by decide⟩:ℝ)/(orbitScale:ℝ) :=
    first32Hi_moment hbox (31 : Fin 32)
  have hx : (∑ i∈range 32,(moment ρ (i+1))^2) ≤
      ∑ k : Fin 32,((first32Hi k:ℝ)/(orbitScale:ℝ))^2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_le_sum fun k _=>pow_le_pow_left₀ (Response.SATModel.moment_mem ρ (k.val+1)).1
      (first32Hi_moment hbox k) 2
  have hC : (∑ k : Fin 32,((first32Hi k:ℝ)/(orbitScale:ℝ))^2)+
      2*((first32Hi ⟨31,by decide⟩:ℝ)/(orbitScale:ℝ))≤41/100 := by
    have h := first32Hi_odds_data
    have hc : (100:ℝ)*((∑ k : Fin 32,(first32Hi k:ℝ)^2)+
      2*(first32Hi ⟨31,by decide⟩:ℝ)*(orbitScale:ℝ))≤41*(orbitScale:ℝ)^2 := by exact_mod_cast h
    have hd : 0<(orbitScale:ℝ) := by norm_num [orbitScale]
    have hsum : (∑ k : Fin 32,((first32Hi k:ℝ)/(orbitScale:ℝ))^2) =
        (∑ k : Fin 32,(first32Hi k:ℝ)^2)/(orbitScale:ℝ)^2 := by
      simp_rw [div_pow,div_eq_mul_inv]
      rw [sum_mul]
    rw [hsum,show (∑ k : Fin 32,(first32Hi k:ℝ)^2)/(orbitScale:ℝ)^2+
       2*((first32Hi ⟨31,by decide⟩:ℝ)/(orbitScale:ℝ))=
        ((∑ k : Fin 32,(first32Hi k:ℝ)^2)+2*(first32Hi ⟨31,by decide⟩:ℝ)*(orbitScale:ℝ))/(orbitScale:ℝ)^2 by
      field_simp [hd.ne']]
    apply (div_le_iff₀ (sq_pos_of_pos hd)).2
    linarith only [hc]
  linarith only [H,ht',h32,hx,hC]

end Response.SATSign
