module

public import CriticalQueryMaximalMarkCoupling
@[expose] public section

/-! Exact integer lift for a single physical host row. Conditional on the
number of discoveries, their *set* is uniformly distributed among the
fresh neighbors. No independence of latent host labels is claimed. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem true_read_subset_atom_formula (U B H : Finset V) (k : ℕ)
    (hk : k≤U.card) (hBU : B⊆U) (hHB : H⊆B)
    (hK : H.card≤k) (hR : k-H.card≤(U\B).card) :
    (trueReadSubset U k hk B).mass H=
      (((U\B).powersetCard (k-H.card)).card:ℝ)/(U.powersetCard k).card := by
  let P := retainedSliceLaw U k hk
  have he (f : Finset V→ℝ) : pathMean P f=sliceMean U k f := pathMean_sliceLaw U k hk f
  have hb : (trueReadSubset U k hk B).mass H=
      pathMean P (fun S=>if S∩B=H then 1 else 0) := by
    change (∑ S,if S∩B=H then P.mass S else 0)=_
    unfold pathMean
    simp only [mul_ite,mul_one,mul_zero]
  rw [hb,he]
  have hs := sliceMean_batch U B H k hBU hHB hK hk hR (fun _=>(1:ℝ))
  change sliceMean U k (fun S=>if S∩B=H then 1 else 0)=
    (((U\B).powersetCard (k-H.card)).card:ℝ)/(U.powersetCard k).card*sliceMean (U\B) (k-H.card) (fun _=>1) at hs
  rw [←pathMean_sliceLaw _ _ hR, show pathMean (retainedSliceLaw (U\B) (k-H.card) hR) (fun _=>1)=1 from by
    simp only [pathMean,mul_one,(retainedSliceLaw (U\B) (k-H.card) hR).total],mul_one] at hs
  exact hs

theorem true_read_subset_atom_zero (U B H : Finset V) (k : ℕ)
    (hk : k≤U.card) (hHB : ¬H⊆B) : (trueReadSubset U k hk B).mass H=0 := by
  unfold trueReadSubset mapLaw pushMass
  simp only
  have he (S : Finset V) : S∩B≠H := fun h=>hHB (h ▸ inter_subset_right)
  simp only [ite_eq_right (he _),sum_const_zero]

theorem true_read_exact_count_factor (U B : Finset V) (k m : ℕ)
    (hk : k≤U.card) (hBU : B⊆U) (hmB : m≤B.card) (hmk : m≤k) (hR : k-m≤(U\B).card)
    (f : Finset V→ℝ) :
    pathMean (trueReadSubset U k hk B) (fun H=>if H.card=m then f H else 0) =
      (((B.powersetCard m).card:ℝ)*(((U\B).powersetCard (k-m)).card:ℝ)/(U.powersetCard k).card)*
        pathMean (retainedSliceLaw B m hmB) f := by
  let c : ℝ := (((U\B).powersetCard (k-m)).card:ℝ)/(U.powersetCard k).card
  have he (H : Finset V) :
      (trueReadSubset U k hk B).mass H*(if H.card=m then f H else 0) =
        if H∈B.powersetCard m then c*f H else 0 := by
    by_cases h : H.card=m
    · by_cases hS : H⊆B
      · have ha := true_read_subset_atom_formula U B H k hk hBU hS
          (h.trans_le hmk) (by rw [h]; exact hR)
        rw [h] at ha
        rw [ite_eq_left h,ite_eq_left (mem_powersetCard.mpr ⟨hS,h⟩),ha]
      · rw [true_read_subset_atom_zero U B H k hk hS,zero_mul,ite_eq_right (fun hm=>hS (mem_powersetCard.mp hm).1)]
    · rw [ite_eq_right h,mul_zero,ite_eq_right (fun hm=>h (mem_powersetCard.mp hm).2)]
  unfold pathMean
  simp only [he,←sum_filter,filter_mem_eq_inter,univ_inter]
  rw [←mul_sum]
  simp only [retainedSliceLaw,ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter,←mul_sum]
  have hN : ((B.powersetCard m).card:ℝ)≠0 := by
    have hp : 0<(B.powersetCard m).card := by rw [card_powersetCard]; exact Nat.choose_pos hmB
    exact_mod_cast hp.ne'
  have hN' : ((B.card.choose m):ℝ)≠0 := by simpa only [card_powersetCard] using hN
  have hD : ((U.card.choose k):ℝ)≠0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  dsimp [c]
  simp only [card_powersetCard]
  field_simp [hN',hD]

#print axioms true_read_exact_count_factor
end
end JSP960.CriticalQuery.FixedSample
