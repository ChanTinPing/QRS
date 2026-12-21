module

public import CriticalQueryTrueResidualForestNativeCoreMass
public import CriticalQueryTrueResidualForestNativeRingDecay
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_core_size_weighted_intensity_upper (G : SimpleGraph V) (S : Finset (Finset V))
    (hG : ∀ D∈S,forestCycleSupport G D) (M : ℕ) (hM : ∀ D∈S,D.card≤M)
    (q nu T : ℝ) (hq : 0≤q) (hν : 0≤nu) (hν1 : nu<1) (hT : 0≤T)
    (hTrace : ∀ m≥2,q^(m+1)*forestWalkTrace univ (forestAdjMatrix G) (m+1)≤T*nu^(m+1)) :
    ∑ D∈S,(D.card:ℝ)^2*q^D.card≤T/(1-nu)^2 := by
  have hCard (D : Finset V) (hD : D∈S) : 3≤D.card := by
    obtain ⟨m,hm,g,hg,hA,hU⟩ := hG D hD
    rw [←hU,card_image_of_injective _ hg,card_univ,Fintype.card_fin]
    exact hm
  rw [←sum_fiberwise_of_maps_to (s:=S) (t:=range M) (g:=fun D=>D.card-1)
    (fun D hD=>mem_range.mpr (by change D.card-1<M; have := hCard D hD; have := hM D hD; omega))]
  have hf (m : ℕ) :
      (∑ D∈S.filter (fun D=>D.card-1=m),(D.card:ℝ)^2*q^D.card)≤T*(((m:ℝ)+1)*nu^m) := by
    have he : S.filter (fun D=>D.card-1=m)=S.filter (fun D=>D.card=m+1) := by
      ext D
      simp only [mem_filter]
      constructor
      · rintro ⟨hD,h⟩
        exact ⟨hD,by have := hCard D hD; omega⟩
      · rintro ⟨hD,h⟩
        exact ⟨hD,by omega⟩
    rw [he]
    by_cases hm : 2≤m
    · have hC := forest_cycle_support_count_trace G S hG m
      have hP := mul_le_mul_of_nonneg_left hC (pow_nonneg hq (m+1))
      have hQ := (hP.trans (hTrace m hm))
      rw [sum_congr rfl (fun D hD=>by rw [(mem_filter.mp hD).2]),sum_const,nsmul_eq_mul]
      have hνpow := pow_le_pow_of_le_one hν hν1.le (show m≤m+1 by omega)
      have H := mul_le_mul_of_nonneg_left hQ (show 0≤((m+1:ℕ):ℝ) by positivity)
      have H' := mul_le_mul_of_nonneg_left hνpow (show 0≤T*((m:ℝ)+1) by positivity)
      push_cast at H ⊢
      nlinarith only [H,H']
    · have he : S.filter (fun D=>D.card=m+1)=∅ := by
        ext D
        simp only [not_mem_empty,iff_false,mem_filter]
        intro h
        have := hCard D h.1
        omega
      rw [he,sum_empty]
      positivity
  refine (sum_le_sum (fun j _=>hf j)).trans ?_
  rw [←mul_sum]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left
    (forest_geom_linear_finite nu hν hν1 M) hT

omit [Fintype V] [DecidableEq V] in
theorem forest_core_overlap_exponent_bound (S : Finset (Finset V))
    (q a K : ℝ) (hq : 0≤q) (hq1 : q≤1/2) (ha : 0≤a)
    (hD : ∀ D∈S,0<D.card)
    (hSmall : ∀D∈S,2*(D.card:ℝ)^2*a≤1/2)
    (hK : ∑ D∈S,(D.card:ℝ)^2*q^D.card≤K) :
    (∑ D∈S,(q^D.card/(1-q^D.card))*((2*(D.card:ℝ)^2*a)/(1-2*(D.card:ℝ)^2*a)))≤
      8*a*K := by
  have h (D : Finset V) (hD' : D∈S) :
      (q^D.card/(1-q^D.card))*((2*(D.card:ℝ)^2*a)/(1-2*(D.card:ℝ)^2*a))≤
        (8*a)*((D.card:ℝ)^2*q^D.card) := by
    have hp : q^D.card≤1/2 :=
      ((pow_le_pow_of_le_one hq (hq1.trans (by norm_num)) (hD D hD')).trans_eq (pow_one q)).trans hq1
    have hA : q^D.card/(1-q^D.card)≤2*q^D.card := by
      apply (div_le_iff₀ (by linarith only [hp])).mpr
      have H := mul_le_mul_of_nonneg_left hp (show 0≤2*q^D.card by positivity)
      nlinarith only [H]
    let W := 2*(D.card:ℝ)^2*a
    have hw : 0≤W := by unfold W; positivity
    have hw1 : W≤1/2 := hSmall D hD'
    have hu : W/(1-W)≤2*W := by
      apply (div_le_iff₀ (by linarith only [hw1])).mpr
      have H := mul_le_mul_of_nonneg_left hw1 (show 0≤2*W by positivity)
      nlinarith only [H]
    exact (mul_le_mul hA hu (div_nonneg hw (sub_nonneg.mpr (hw1.trans (by norm_num))))
      (mul_nonneg (by norm_num) (pow_nonneg hq _))).trans_eq (by unfold W; ring)
  refine (sum_le_sum h).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left hK (by positivity)

#print axioms forest_core_size_weighted_intensity_upper
#print axioms forest_core_overlap_exponent_bound
end
end JSP960.CriticalQuery.FixedSample
