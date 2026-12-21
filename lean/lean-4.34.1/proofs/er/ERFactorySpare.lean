module

public import ERFactoryMargin
@[expose] public section

/-! Uniform positive slack from the missing mass at degree zero. -/
noncomputable section
namespace Response.ERLower
open Finset Filter Response.ER Response.ER.Profile Response.ER.Probe Response.Regular
open scoped Classical Topology

variable {K Z W : ℕ → Type}
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] [∀ i, Fintype (Z i)] [∀ i, Fintype (W i)]
    {M B H R : ℕ → ℕ} {k : ℕ} {d : ℝ}
    (q : ∀ i, K i → Probe.Law (Z i)) (blocks : ∀ i, K i → Z i → PairWord (W i) (B i))
    (slots : ∀ i, K i × Slots (B i) ≃ Slots (M i))
    (hd : 0 < d)
    (hDens : Tendsto (fun i => 2*(M i:ℝ)/host i) atTop (𝓝 d))
    (hMean : ∀ a : ℕ, 0 < a → Tendsto (fun i => factoryMean (q i) (blocks i) (host i) a)
      atTop (𝓝 (poissonMass d a)))
    (hScale : Tendsto (fun i => √((Fintype.card (K i) : ℝ) *
      (Fintype.card (W i) : ℝ)^2 / 2) / host i) atTop (𝓝 0))

omit [∀ i, DecidableEq (K i)] in
include hd hDens hMean slots in
theorem factory_spare :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      (∑ j, avg (q i j) (fun x => (factoryActive (blocks i j x):ℝ))) +
        c * host i ≤ host i := by
  let c := poissonMass d 0 / 4
  have pos : 0 < c := by unfold c poissonMass; positivity
  obtain ⟨A,hA⟩ := exists_nat_gt (d/c)
  have tail : d/((A:ℝ)+1) < c := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ pos] at hA
    linarith
  have sum : (∑ a ∈ Icc 1 A, poissonMass d a) + 4*c ≤ 1 := by
    have le := (mass_total hd.le).summable.sum_le_tsum (insert 0 (Icc 1 A))
      (fun a _ => by unfold poissonMass; positivity)
    rw [(mass_total hd.le).tsum_eq, sum_insert (by simp)] at le
    unfold c
    linarith
  have lim := (tendsto_finsetSum (Icc 1 A) fun a ha =>
    hMean a (mem_Icc.mp ha).1).add (hDens.div_const ((A:ℝ)+1))
  refine ⟨c,pos,?_⟩
  filter_upwards [lim.eventually (gt_mem_nhds (show (∑ a ∈ Icc 1 A, poissonMass d a) +
    d/((A:ℝ)+1) < 1-c by linarith))] with i hi
  have bound := (factory_active_mean (q i) (blocks i) (slots i) A (host i)).trans_lt hi
  rw [div_lt_iff₀ (by exact_mod_cast NeZero.pos (host i) : 0 < (host i:ℝ))] at bound
  linarith only [bound]

def assembled (i : ℕ) (z : K i → Z i) : PairWord (Fin (host i)) (M i) :=
  packedFactoryWord (slots i) (fun j => blocks i j (z j))

include hd hDens hMean hScale in
theorem factory_failure_zero :
    Tendsto (fun i => avg (tensor (q i)) (factoryBad (blocks i) (assembled blocks slots i)))
      atTop (𝓝 0) := by
  obtain ⟨c,pos,gap⟩ := factory_spare q blocks slots hd hDens hMean
  have lim := (hScale.div_const c).pow 2
  rw [zero_div,zero_pow (by decide : (2:ℕ) ≠ 0)] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun i => Probe.nonneg _ (fun z => ?_)) ?_
  · unfold factoryBad
    split <;> norm_num
  filter_upwards [gap] with i hi
  have hn : 0 < (host i:ℝ) := by exact_mod_cast NeZero.pos (host i)
  refine (factory_bad_of_margin (q i) (blocks i) (assembled blocks slots i)
    (fun z h => packedFactoryWord_fits (slots i) _ h) (mul_pos pos hn) hi).trans_eq ?_
  rw [div_pow,div_pow,Real.sq_sqrt (by positivity)]
  ring

include hd hDens hMean hScale in
theorem raw_of_assembled
    (Q : ∀ i, (K i → Z i) → Probe.Law (ObservedPairs (M i) (H i)))
    (hCost : Tendsto (fun i => avg (tensor (q i)) (fun z => Response.SATGraph.flatCost (Q i z)) /
      (host i:ℝ)) atTop (𝓝 0))
    (hBudget : Tendsto (fun i => ((R i:ℝ)+H i)/(host i:ℝ)) atTop (𝓝 0))
    (hColour : ∀ᶠ i : ℕ in atTop, 3/4 ≤ avg (tensor (q i)) (fun z =>
      avg (Q i z) (oldPairPossible k (R i) (assembled blocks slots i z)))) :
    RawRepair k d :=
  raw_of_macro_factory q blocks (assembled blocks slots) Q hd hDens hCost hBudget hColour hMean
    hScale (factory_failure_zero q blocks slots hd hDens hMean hScale)

#print axioms raw_of_assembled
end Response.ERLower
