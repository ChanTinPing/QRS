module

public import CriticalQueryTrueResidualForestRetainedCycleExact
public import CriticalQueryTrueResidualForestActualHoleMoment
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_slice_avoid_outside_roster (U Q : Finset V) (k : ℕ) (hQ : Q⊆U) :
    sliceMean U k (fun S=>if S⊆Q then 1 else 0)=
      (Q.card.choose k:ℝ)/(U.card.choose k:ℝ) := by
  classical
  unfold sliceMean
  have hF : (U.powersetCard k).filter (·⊆Q) = Q.powersetCard k := by
    ext S
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨h.1.trans hQ,h.2⟩,h.1⟩⟩
  rw [←sum_filter,hF,sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_powersetCard]

/-- Exact finite isolation of a specified induced vertex set T. First the
true fixed-size sample must include T; conditional on that inclusion, every
complementary selected vertex must lie in the closed-neighborhood hole. -/
theorem forest_fixed_sample_isolation_factor
    (G : SimpleGraph V) [DecidableRel G.Adj] (H T : Finset V) (k : ℕ)
    (hT : T⊆H) (hTk : T.card≤k) (hk : k≤H.card) :
    let Q := residualClosedHole G H T
    sliceMean H k (fun S=>if T⊆S ∧ S\T⊆Q then 1 else 0)=
      ((k.descFactorial T.card:ℕ):ℝ)/(H.card.descFactorial T.card:ℝ)*
        (Q.card.choose (k-T.card):ℝ)/((H.card-T.card).choose (k-T.card):ℝ) := by
  classical
  dsimp only
  let Q := residualClosedHole G H T
  let U := H\T
  have hu : U.card=H.card-T.card := card_sdiff_of_subset hT
  have hQ : Q⊆U := by
    intro x hx
    unfold Q residualClosedHole at hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun ht=>(mem_sdiff.mp hx).2 (mem_union_left _ ht)⟩
  have hKU : k-T.card≤U.card := by rw [hu]; omega
  have he (S : Finset V) : S∩T=T ↔ T⊆S := by rw [inter_comm,inter_eq_left]
  have hFun :
      (fun S : Finset V=>if T⊆S ∧ S\T⊆Q then (1:ℝ) else 0)=
      (fun S : Finset V=>if S∩T=T then (if S\T⊆Q then 1 else 0) else 0) := by
    funext S
    by_cases heS : S∩T=T
    · rw [ite_eq_left heS]
      by_cases hSQ : S\T⊆Q
      · rw [ite_eq_left ⟨(he S).mp heS,hSQ⟩,ite_eq_left hSQ]
      · rw [ite_eq_right (fun h=>hSQ h.2),ite_eq_right hSQ]
    · rw [ite_eq_right heS,ite_eq_right (fun h=>heS ((he S).mpr h.1))]
  have hNormal (f : Finset V→ℝ) := sliceMean_batch H T T k hT Subset.rfl hTk hk hKU f
  have hCard :
      ((U.powersetCard (k-T.card)).card:ℝ)/(H.powersetCard k).card=
        ((k.descFactorial T.card:ℕ):ℝ)/(H.card.descFactorial T.card:ℝ) := by
    have h := hNormal (fun _=>1)
    rw [sliceMean_one _ _ hKU,mul_one] at h
    rw [←h,←forest_slice_exact_retention H T k hT hTk hk]
    congr 1
    funext S
    by_cases heS : S∩T=T
    · rw [ite_eq_left heS,ite_eq_left ((he S).mp heS)]
    · rw [ite_eq_right heS,ite_eq_right (fun h=>heS ((he S).mpr h))]
  rw [hFun,hNormal (fun S=>if S⊆Q then 1 else 0),hCard,
    forest_slice_avoid_outside_roster U Q _ hQ,hu,mul_div_assoc]

end
end JSP960.CriticalQuery.FixedSample

