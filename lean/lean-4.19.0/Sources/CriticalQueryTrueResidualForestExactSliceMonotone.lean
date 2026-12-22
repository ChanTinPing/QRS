module

public import CriticalQueryTrueResidualForestBernoulliSliceMixture
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

theorem forest_slice_mean_unselected_first (U : Finset X) (k : ℕ) (hk : k+1≤U.card)
    (f : Finset X→ℝ) :
    sliceMean U k f=(∑ v∈U,sliceMean (U.erase v) k f)/(U.card:ℝ) := by
  let K : ℝ := ((U.card-1).choose k:ℝ)
  let A := U.powersetCard k
  let N : ℝ := U.card
  let L : ℝ := (U.card-k:ℕ)
  have hK : 0<K := by unfold K; exact_mod_cast Nat.choose_pos (by omega)
  have hA : 0<(A.card:ℝ) := by
    unfold A
    rw [card_powersetCard]
    exact_mod_cast Nat.choose_pos (by omega)
  have hN : 0<N := by unfold N; exact_mod_cast (by omega : 0<U.card)
  have hL : 0<L := by unfold L; exact_mod_cast (by omega : 0<U.card-k)
  have hR (g : Finset X→ℝ) : (∑ v∈U,∑ T∈(U.erase v).powersetCard k,g T) =
      L*(∑ T∈A,g T) := by
    have hset (v : X) : (U.erase v).powersetCard k=A.filter (fun S=>v∉S) := by
      ext S
      simp only [A,mem_powersetCard,mem_filter]
      constructor
      · rintro ⟨hs,hc⟩
        exact ⟨⟨hs.trans (erase_subset _ _),hc⟩,fun h=>notMem_erase v U (hs h)⟩
      · rintro ⟨⟨hs,hc⟩,hn⟩
        exact ⟨fun t ht=>mem_erase.mpr ⟨fun h=>hn (h▸ht),hs ht⟩,hc⟩
    simp_rw [hset,sum_filter]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro T hT
    have he : U.filter (fun x=>x∉T)=U\T := by ext x; simp
    rw [←sum_filter,he,sum_const,nsmul_eq_mul,card_sdiff_of_subset (mem_powersetCard.mp hT).1,
      (mem_powersetCard.mp hT).2]
  have hDen : N*K=L*(A.card:ℝ) := by
    have HH := hR (fun _=>1)
    have hh (v : X) (hv : v∈U) : (∑ _T∈(U.erase v).powersetCard k,(1:ℝ))=K := by
      rw [sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_erase_of_mem hv]
    rw [sum_congr rfl hh,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at HH
    simpa only [N,mul_one] using HH
  unfold sliceMean
  change (∑ T∈A,f T)/(A.card:ℝ)=
    (∑ v∈U,(∑ T∈(U.erase v).powersetCard k,f T)/(((U.erase v).powersetCard k).card:ℝ))/N
  have he (v : X) (hv : v∈U) : (((U.erase v).powersetCard k).card:ℝ)=K := by
    rw [card_powersetCard,card_erase_of_mem hv]
  have he' : (∑ v∈U,(∑ T∈(U.erase v).powersetCard k,f T)/(((U.erase v).powersetCard k).card:ℝ))=
      (∑ v∈U,(∑ T∈(U.erase v).powersetCard k,f T)/K) := sum_congr rfl (fun v hv=>by rw [he v hv])
  rw [he',←sum_div,hR,div_div,mul_comm K N,hDen]
  field_simp [hA.ne',hL.ne']

theorem forest_slice_antitone_cardinality (U : Finset X) (f : Finset X→ℝ)
    (hf : ∀ A B,A⊆B→f B≤f A) (k m : ℕ) (hkm : k≤m) (hm : m≤U.card) :
    sliceMean U m f≤sliceMean U k f := by
  have hStep (j : ℕ) (hj : j+1≤U.card) : sliceMean U (j+1) f≤sliceMean U j f := by
    rw [forest_slice_mean_reveal U j hj f,forest_slice_mean_unselected_first U j hj f]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro v hv
    apply sliceMean_mono
    intro T
    exact hf T (insert v T) (subset_insert _ _)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hkm
  subst m
  induction j with
  | zero => simp
  | succ j ih =>
    exact (hStep (k+j) (by omega)).trans (ih (by omega) (by omega))

#print axioms forest_slice_antitone_cardinality
end
end JSP960.CriticalQuery.FixedSample
