module

public import QuantitativeHEA
@[expose] public section

/-! # Grouped hierarchical losses and the improved scale separation -/

namespace QuantitativeHEA
open HEA MeasureTheory Real SpinChain ChainOrder QuantitativeChain
noncomputable section

variable {n k l : ℕ} {β σ d : ℝ}

theorem faster_series (hs : 1/2 < σ) (hu : σ < 1) (hb : 0 < β) (n : ℕ) :
    1 - HEA.expect β σ n (fun z => |overlap z|) ≤
      ∑' j, Scales.term (2*β) (delta σ) (1-delta σ) j := by
  let : MeasurableSpace (Spin (size n)) := ⊤
  let : MeasurableSingletonClass (Spin (size n)) := ⟨fun _ => trivial⟩
  obtain ⟨ν,hν,H⟩ := distribution β σ n
  have hd : 0 < delta σ := by unfold delta; linarith
  have hd' : delta σ < 1 := by unfold delta; linarith
  have hc : 2*delta σ = 1-σ := by unfold delta; ring
  obtain ⟨m,N,hsize,hstep,_,hcost⟩ := HEA.path H hc hd hd' hb (le_refl n) (dvd_zero _)
    (by omega : 0 + size n ≤ size n)
  have hρ : 0 < 1-delta σ := by linarith
  have hρ' : 1-delta σ < 1 := by linarith
  have htot := hcost.trans (QuantitativeChain.path (by positivity : 0 < 2*β)
    hd hρ hρ' hsize hstep)
  change (∫ z, 1 - |overlap z| ∂ν) ≤ _ at htot
  rw [integral_sub (integrable_const _) Integrable.of_finite, H (fun z => |overlap z|),
    integral_const, probReal_univ, one_smul] at htot
  exact htot

private theorem regroup (f : ℕ → ℝ) (a b : ℕ) :
    (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f (i*b+j)) =
      ∑ m ∈ Finset.range (a*b), f m := by
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, Nat.succ_mul, Finset.sum_range_add, ih]

def groupedLoss (n k l : ℕ) (w : Replicas n) :=
  (∑ i ∈ Finset.range (size (n-k)),
    ((∑ j ∈ Finset.range (size (k-l)),
      |blockMean (site w) l (i * size (k-l) + j)|) / size (k-l)
        - |blockMean (site w) k i|)) / size (n-k)

theorem grouped_step (hl : l ≤ k) (hk : k ≤ n) (w : Replicas n) :
    groupedLoss n k l w = levelAbs n l w - levelAbs n k w := by
  have hh : size (n-k) * size (k-l) = size (n-l) := by
    unfold size
    rw [← pow_add,show n-k+(k-l) = n-l by omega]
  unfold groupedLoss levelAbs
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, regroup (fun m => |blockMean (site w) l m|),
    sub_div, ← hh, Nat.cast_mul]
  ring

def jump (d : ℝ) (k : ℕ) := ⌊(k:ℝ)*(1-d)⌋₊

theorem jump_lt (hd : 0 < d) (hu : d < 1) (hk : 0 < k) : jump d k < k := by
  have hle : (jump d k:ℝ) ≤ (k:ℝ)*(1-d) := Nat.floor_le (by positivity)
  exact_mod_cast (show (jump d k:ℝ) < k by nlinarith [show (0:ℝ) < k by positivity])

noncomputable def groupedTotal (d : ℝ) (w : Replicas n) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | t+1, k => groupedLoss n k (jump d k) w + groupedTotal d w t (jump d k)

theorem grouped_subtree (hd : 0 < d) (hu : d < 1) (w : Replicas n)
    {t : ℕ} (hk : k ≤ n) (ht : k ≤ t) :
    groupedTotal d w t k = levelAbs n 0 w - levelAbs n k w := by
  induction t generalizing k with
  | zero => simp [groupedTotal, show k=0 by omega]
  | succ t ih =>
    have h : jump d k ≤ k ∧ jump d k ≤ t := by
      by_cases hk0 : k=0
      · simp [hk0, jump]
      · have := jump_lt hd hu (show 0 < k by omega)
        omega
    rw [groupedTotal, grouped_step h.1 hk, ih (h.1.trans hk) h.2]
    ring

theorem grouped_telescope (hd : 0 < d) (hu : d < 1) (w : Replicas n) :
    groupedTotal d w n n = 1 - |overlap w| ∧
    groupedTotal d w n n = ∑ k ∈ Finset.range n, barLoss n k w := by
  have he : (∑ k ∈ Finset.range n, barLoss n k w) = levelAbs n 0 w - levelAbs n n w := by
    rw [← Finset.sum_range_sub' (fun k => levelAbs n k w) n]
    exact Finset.sum_congr rfl fun i hi => HEA.split i (Finset.mem_range.mp hi) w
  rw [grouped_subtree hd hu w le_rfl le_rfl, ← he, HEA.telescope]
  exact ⟨rfl,rfl⟩

end
end QuantitativeHEA
