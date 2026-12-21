module

public import FVChaosTransfer
public import Mathlib.Data.List.Induction
@[expose] public section

/-!
# Non-vanishing at all sites, including nonsymmetric disorder

The word means use the deterministic plus exterior. On every fixed word
the minus exterior is eventually its global reversal. The countable
simultaneous pair implication therefore excludes vanishing at any site.
-/

namespace FVChaos
open MeasureTheory Filter FVExterior BoundaryGap SpinReweight ChainBoundary Real
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}

private theorem reverse_word {L : ℕ} {z : ℤ} {w : List ℤ}
    (hw : ∀ i ∈ w, i ∈ Set.Ico z (z + L)) (x : SpinChain.Spin L) :
    word z (flip L x) w = (-1:ℝ)^w.length * word z x w := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    have hi := hw i (List.mem_cons_self ..)
    simp only [Set.mem_Ico] at hi
    have ht : bit z i (flip L x) = -bit z i x := by
      simp only [bit, ite_eq_left hi.1]
      exact flip_sign x ⟨(i-z).toNat, by omega⟩
    change bit z i (flip L x) * word z (flip L x) w =
      (-1:ℝ)^(w.length+1) * (bit z i x * word z x w)
    rw [ht, ih (fun a ha => hw a (List.mem_cons_of_mem i ha)), pow_succ]
    ring

theorem minus_word {L : ℕ} {z : ℤ} {w : List ℤ}
    (hw : ∀ i ∈ w, i ∈ Set.Ico z (z + L)) (β σ : ℝ) (d : Draw L) :
    moment β σ z d (-1) w = (-1:ℝ)^w.length * moment β σ z d 1 w := by
  unfold moment Covariance.mean
  rw [← Equiv.sum_comp (flip L) (fun x => law β σ (fun _ => 1) d x * word z x w),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [flip_law, reverse_word hw]
  change _ = (-1:ℝ)^w.length * (law β σ (fun _ => -1) d x * _)
  have h : ((-1:ℝ)^w.length)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination -(law β σ (fun _ => -1) d x * word z x w) * h

private theorem propagate {ω : Ω}
    (hp : ∀ (a b : ℤ) (w : List ℤ), ω ∈ vanishes β σ j w →
      ω ∈ vanishes β σ j (a :: b :: w)) {i : ℤ} (hi : ω ∈ vanishes β σ j [i])
    (w : List ℤ) : (-1:ℝ)^w.length = 1 ∨ ω ∈ vanishes β σ j w := by
  induction w using List.twoStepInduction with
  | nil => simp
  | singleton x =>
    have hc {L : ℕ} (z : ℤ) (u : SpinChain.Spin L) :
        word z u [x,i,i] = word z u [x] := by
      simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [← sq, ← sq_abs, bit_abs, one_pow, mul_one]
    right
    simpa only [vanishes, mean, moment, hc] using hp x i [i] hi
  | cons_cons a b w ih _ =>
    rcases ih with h|h
    · left
      simp only [List.length_cons, pow_succ, h]
      norm_num
    · exact Or.inr (hp a b w h)

theorem all_sites (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    (hb : 0 < β) (hj : Middle j)
    (hn : ¬ ∀ᵐ ω ∂μ ν, Tendsto (fun n => WeakUniqueness.contrast project β σ j n ω)
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ ν, ∀ i : ℤ, ¬ Tendsto (fun n => mean β σ j [i] n ω) atTop (𝓝 0) := by
  have h : ∀ᵐ ω ∂μ ν, ∀ (a b : ℤ) (w : List ℤ), ω ∈ vanishes β σ j w →
      ω ∈ vanishes β σ j (a :: b :: w) :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun w =>
      pair_transfer hi hm hv hb hj a b w
  filter_upwards [h, Local.nonmerging hj hn] with ω hp hw
  intro i hi'
  obtain ⟨w,hw,ht⟩ := hw
  apply ht
  have he : ∀ᶠ n in atTop, Local.test β σ j w n ω =
      (1 - (-1:ℝ)^w.length) * mean β σ j w n ω := by
    filter_upwards [hw] with n hh
    unfold Local.test delta mean
    rw [minus_word hh]
    ring
  rcases propagate hp (i := i) hi' w with hv'|hv'
  · apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    exact he.mono (fun _ h => by simp only [h,hv',sub_self,zero_mul])
  · have hz : Tendsto (fun n => mean β σ j w n ω) atTop (𝓝 0) := hv'
    simpa only [mul_zero] using (hz.const_mul (1 - (-1:ℝ)^w.length)).congr' (he.mono (fun _ h => h.symm))

end
end FVChaos
