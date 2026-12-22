module

public import CriticalQueryOptimizedInterval
public import CriticalQueryTrueFIFOTranscript
public import Mathlib.Data.Fintype.Powerset
@[expose] public section

/-!
# Plug the real fixed-size posterior into the fully adaptive interval MGF
The emission is only the queried retained subset, never the latent
retained remainder. No future update is allowed to know unqueried labels.
Outside a predictable good window the increment is exactly zero.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V X I : Type*} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I]

def retainedSliceLaw (U : Finset V) (k : ℕ) (hk : k≤U.card) : FiniteLaw (Finset V) where
  mass S := if S∈U.powersetCard k then 1/((U.powersetCard k).card:ℝ) else 0
  nonneg _ := by split <;> positivity
  total := by
    rw [← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    have hp : 0<(U.powersetCard k).card := by rw [card_powersetCard]; exact Nat.choose_pos hk
    have hC : ((U.powersetCard k).card:ℝ)≠0 := by exact_mod_cast hp.ne'
    calc
      _ = ((U.powersetCard k).card:ℝ)/(U.powersetCard k).card := by ring
      _ = _ := div_self hC

theorem pathMean_sliceLaw (U : Finset V) (k : ℕ) (hk : k≤U.card) (f : Finset V→ℝ) :
    pathMean (retainedSliceLaw U k hk) f=sliceMean U k f := by
  unfold pathMean
  simp only [retainedSliceLaw,ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter]
  unfold sliceMean
  rw [← mul_sum]
  ring

theorem pathMean_mapLaw {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (p : FiniteLaw A) (a : A→B) (f : B→ℝ) :
    pathMean (mapLaw p a) f = pathMean p (f∘a) := by
  unfold pathMean
  simp only [mapLaw,pushMass,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [ite_mul,zero_mul,Function.comp_apply]
  rw [sum_ite_eq]
  simp

def trueReadSubset (U : Finset V) (k : ℕ) (hk : k≤U.card) (B : Finset V) :
    FiniteLaw (Finset V) := mapLaw (retainedSliceLaw U k hk) (fun S=>S∩B)

omit [Fintype V] in
theorem centeredScore_on_batch (h : V→ℝ) (xs : List V) (U S : Finset V) (k : ℕ) :
    centeredScore h xs U k (S∩xs.toFinset)=centeredScore h xs U k S := by
  unfold centeredScore rawScore
  congr 1
  congr 1
  apply List.map_congr_left
  intro x hx
  simp [indicator, List.mem_toFinset.mpr hx]

theorem true_batch_emission_mgf (U : Finset V) (k : ℕ) (hk : k≤U.card)
    (xs : List V) (hn : xs.Nodup) (he : ∀ z∈xs,z∈U) (hU : xs.length<U.card)
    (f : V→ℝ) (b θ v : ℝ) (hb : 0≤b) (hθ : |θ| * (2*b)≤1)
    (hf : ∀ z∈xs,|f z|≤b)
    (hv : (k:ℝ)*xs.length/((U.card-xs.length:ℕ):ℝ)≤v)
    (K : FiniteLaw X) (response : X→Finset V)
    (hK : (mapLaw K response).mass=(trueReadSubset U k hk xs.toFinset).mass) :
    pathMean K (fun x => Real.exp (θ*centeredScore f xs U k (response x)))≤
      Real.exp (4*θ^2*b^2*v) := by
  let score := fun S => Real.exp (θ*centeredScore f xs U k S)
  change pathMean K (score∘response) ≤ _
  rw [← pathMean_mapLaw,eqLaw_of_mass _ _ hK,trueReadSubset,pathMean_mapLaw]
  change pathMean (retainedSliceLaw U k hk) (fun S =>
    Real.exp (θ*centeredScore f xs U k (S∩xs.toFinset))) ≤ _
  simp only [centeredScore_on_batch]
  rw [pathMean_sliceLaw]
  apply (signed_batch_mgf f xs U k hn he hU hk b θ hb hθ hf).trans
  apply Real.exp_le_exp.mpr
  have he' := mul_le_mul_of_nonneg_left hv (show 0≤4*θ^2*b^2 by positivity)
  simpa [mul_div_assoc,mul_assoc] using he'

/-- With this deterministic guard, an impossible fine history, a root
restart, or early termination incurs zero contribution. The reference
rate is not used in the actual MGF; each history can have a different q. -/
theorem guarded_true_batch_mgf (K : List X→FiniteLaw X) (good : List X→Prop) [DecidablePred good]
    (U : List X→Finset V) (k : List X→ℕ) (xs : List X→List V)
    (f : V→ℝ) (response : X→Finset V) (b θ v : ℝ) (hb : 0≤b) (hv0 : 0≤v)
    (hθ : |θ| * (2*b)≤1)
    (local_data : ∀ h, good h→∃ hk : k h≤(U h).card,
      (xs h).Nodup ∧ (∀ z∈xs h,z∈U h) ∧ (xs h).length<(U h).card ∧
      (∀ z∈xs h,|f z|≤b) ∧ ((k h):ℝ)*(xs h).length/(((U h).card-(xs h).length:ℕ):ℝ)≤v ∧
        (mapLaw (K h) response).mass=(trueReadSubset (U h) (k h) hk (xs h).toFinset).mass)
    (h : List X) :
    pathMean (K h) (fun x => Real.exp (θ*(if good h then
      centeredScore f (xs h) (U h) (k h) (response x) else 0))) ≤ Real.exp (4*θ^2*b^2*v) := by
  by_cases hh : good h
  · obtain ⟨hk,hn,he,hs,hf,hv,hM⟩ := local_data h hh
    simpa only [hh,ite_true] using true_batch_emission_mgf (U h) (k h) hk (xs h)
      hn he hs f b θ v hb hθ hf hv (K h) response hM
  · simp only [hh,ite_false,mul_zero,Real.exp_zero,pathMean,mul_one,(K h).total]
    exact Real.one_le_exp (by positivity)

#print axioms true_batch_emission_mgf
#print axioms guarded_true_batch_mgf
end
end JSP960.CriticalQuery.FixedSample
