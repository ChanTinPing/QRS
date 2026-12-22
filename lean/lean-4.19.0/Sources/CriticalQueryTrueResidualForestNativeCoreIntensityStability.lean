module

public import CriticalQueryTrueResidualForestNativeCoreBridgeSlice
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem forest_core_removed_intensity (S : Finset (Finset V)) (Z : Finset V) (q R : ℝ)
    (hq : 0≤q) (hR : ∀ x∈Z,forestBridgeRootWeight S q x≤R) :
    (∑ F∈S,q^F.card)-(∑ F∈S.filter (fun F=>Disjoint F Z),q^F.card)≤(Z.card:ℝ)*R := by
  classical
  have hsplit := sum_filter_add_sum_filter_not S (fun F : Finset V=>Disjoint F Z) (fun F=>q^F.card)
  rw [←hsplit,add_sub_cancel_left]
  calc
    _ ≤ ∑ F∈S,∑ x∈Z,q^F.card*(if x∈F then 1 else 0) := by
      rw [sum_filter]
      apply sum_le_sum
      intro F _
      by_cases hF : Disjoint F Z
      · rw [ite_eq_right (not_not.mpr hF)]
        exact sum_nonneg fun x _=>mul_nonneg (pow_nonneg hq _) (by split <;> positivity)
      · rw [ite_eq_left hF]
        obtain ⟨x,hx,hz⟩ := not_disjoint_iff.mp hF
        have H := single_le_sum (f:=fun y=>q^F.card*(if y∈F then (1:ℝ) else 0))
          (fun y _=>mul_nonneg (pow_nonneg hq _) (by split <;> positivity)) hz
        simpa [hx] using H
    _ = ∑ x∈Z,forestBridgeRootWeight S q x := by rw [sum_comm]; rfl
    _ ≤ ∑ _x∈Z,R := sum_le_sum hR
    _ = _ := by simp

theorem forest_actual_core_removed_intensity (G : SimpleGraph V) (K : Finset ℕ) (M : ℕ)
    (hK : ∀j∈K,3≤j∧j≤M) (Z : Finset V) (q lam nu B : ℝ) (φ : V→ℝ)
    (hq : 0≤q) (hl : 0<lam) (hν : nu=q*lam) (hν₁ : nu<1) (hB : 0≤B) (hφ : ∀x,φ x≠0)
    (hRet : ∀ x j,3≤j → forestKernelIterate univ (forestPerronTransition (forestAdjMatrix G) lam φ)
      (forestPointAtom x) j x≤B) :
    let S := forestCoreCatalogLengths G K
    (∑ F∈S,q^F.card)-(∑ F∈S.filter (fun F=>Disjoint F Z),q^F.card)≤(Z.card:ℝ)*B/(1-nu) := by
  dsimp only
  refine (forest_core_removed_intensity _ Z q _ hq (fun x _=>?_)).trans_eq (by rw [mul_div_assoc])
  exact forest_root_weight_from_return G K M hK q lam nu B φ hq hl hν hν₁ hB hφ x (hRet x)

omit [Fintype V] [DecidableEq V] in
theorem forest_core_density_shift (S : Finset (Finset V)) (a b z T : ℝ)
    (ha : 0≤a) (hb : 0≤b) (haz : a≤z) (hbz : b≤z) (hz : 0<z)
    (hWeighted : ∑ F∈S,(F.card:ℝ)*z^F.card≤T) :
    |(∑ F∈S,a^F.card)-(∑ F∈S,b^F.card)|≤(|a-b|/z)*T := by
  have h (F : Finset V) :
      |a^F.card-b^F.card|≤(|a-b|/z)*((F.card:ℝ)*z^F.card) := by
    by_cases hF : F.card=0
    · simp [hF]
    have e : F.card-1+1=F.card := by omega
    have H := forest_pow_relative_lipschitz a b z ha hb haz hbz (F.card-1)
    rw [e] at H
    have he : ((F.card-1:ℕ):ℝ)+1 = F.card := by exact_mod_cast e
    rw [he] at H
    refine H.trans_eq ?_
    rw [show z^F.card=z^(F.card-1)*z from (congrArg (z^·) e).symm.trans (pow_succ z _)]
    field_simp
  rw [←sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun F _=>h F).trans ?_)
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left hWeighted (by positivity)

theorem forest_core_first_length_intensity (G : SimpleGraph V) (K : Finset ℕ) (M : ℕ)
    (hK : ∀j∈K,3≤j∧j≤M)
    (q nu T : ℝ) (hq : 0≤q) (hν : 0≤nu) (hν₁ : nu<1) (hT : 0≤T)
    (hTrace : ∀ j≥2,q^(j+1)*forestWalkTrace univ (forestAdjMatrix G) (j+1)≤T*nu^(j+1)) :
    ∑ F∈forestCoreCatalogLengths G K,(F.card:ℝ)*q^F.card≤T/(1-nu) := by
  classical
  let S := forestCoreCatalogLengths G K
  let I := (range M).filter fun j=>j+1∈K
  have hF (F : Finset V) (hF : F∈S) := (hK _ (mem_filter.mp hF).2.1)
  have hmap (F : Finset V) (hF' : F∈S) : F.card-1∈I := by
    have H := hF F hF'
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      by rw [show F.card-1+1=F.card by omega]; exact (mem_filter.mp hF').2.1⟩
  have hc (F : Finset V) (hF : F∈S) : forestCycleSupport G F := by
    obtain ⟨m,hm,e,hA,_,he⟩ := (mem_filter.mp hF).2.2
    exact ⟨m,hm,e,e.injective,hA,he⟩
  change (∑ F∈S,(F.card:ℝ)*q^F.card)≤_
  rw [←sum_fiberwise_of_maps_to (s:=S) (t:=I) (g:=fun F=>F.card-1) hmap]
  have hb (j : ℕ) (hj : j∈I) :
      (∑ F∈S.filter (fun F=>F.card-1=j),(F.card:ℝ)*q^F.card)≤T*nu^j := by
    have hj2 : 2≤j := by have := (hK _ (mem_filter.mp hj).2).1; omega
    have h : S.filter (fun F=>F.card-1=j)=S.filter (fun F=>F.card=j+1) := by
      ext F
      simp only [mem_filter]
      constructor
      · rintro ⟨hS,he⟩
        have := (hF F hS).1
        exact ⟨hS,by omega⟩
      · rintro ⟨hS,he⟩
        exact ⟨hS,by omega⟩
    rw [h,sum_congr rfl (fun F hF=>by rw [(mem_filter.mp hF).2]),sum_const,nsmul_eq_mul]
    have H := forest_cycle_support_count_trace G S hc j
    have hp := mul_le_mul_of_nonneg_right H (pow_nonneg hq (j+1))
    have hTj : forestWalkTrace univ (forestAdjMatrix G) (j+1)*q^(j+1)≤T*nu^(j+1) := by
      rw [mul_comm (forestWalkTrace univ (forestAdjMatrix G) (j+1))]
      exact hTrace j hj2
    have he := hp.trans hTj
    have he' := he.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hν hν₁.le (show j≤j+1 by omega)) hT)
    convert he' using 1
    ring
  refine (sum_le_sum hb).trans ?_
  rw [←mul_sum]
  have hi : I⊆range M := filter_subset _ _
  have H := (sum_le_sum_of_subset_of_nonneg hi (fun j _ _=>pow_nonneg hν j)).trans
    (forest_cycle_geometric_sum nu hν hν₁ M)
  exact (mul_le_mul_of_nonneg_left H hT).trans_eq (by ring)

#print axioms forest_core_first_length_intensity
#print axioms forest_core_density_shift
#print axioms forest_actual_core_removed_intensity
end
end JSP960.CriticalQuery.FixedSample
