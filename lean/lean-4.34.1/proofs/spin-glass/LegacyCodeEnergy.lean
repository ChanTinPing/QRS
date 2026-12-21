module

public import LegacyCodePriors
@[expose] public section

/-! # Linear Gaussian maximum and the exact log M entropy cost

The path increment comparison is available separately in LegacyCodeVariance.
Here the selected m independent bonds give the linear maximum directly.
Both orientations have identical energy, so their factor of two cancels
in the entropy bound for the symmetric prior.
-/

namespace LegacyCode.Design
open SpinChain PriorCode MeasureTheory FiniteField Real
noncomputable section

variable {L : ℕ} (D : Design L)

include D in
theorem indices : (Finset.univ : Finset (Index L)).Nonempty :=
  ⟨D.pick (fun _ => false),Finset.mem_univ _⟩

def maximum (per : Bool) (σ : ℝ) (g : Edge L → ℝ) :=
  Finset.univ.sup' D.indices (fun i => energy per σ g (D.word i))

theorem maximum_int (per : Bool) (σ : ℝ) :
    Integrable (D.maximum per σ) (std (Edge L)) := by
  have hi (i : Index L) :
      Integrable (fun g => energy per σ g (D.word i)) (std (Edge L)) := by
    simp_rw [energy_expand]
    exact integrable_finsetSum _ fun e _ =>
      ((integral_coordinate e).const_mul _).mul_const _
  have hs (s : Finset (Index L)) (h : s.Nonempty) :
      Integrable (fun g => s.sup' h (fun i => energy per σ g (D.word i))) (std (Edge L)) := by
    induction s using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty h).elim
    | @insert x s _ ih =>
      rcases s.eq_empty_or_nonempty with rfl|ht
      · simpa using hi x
      · simp_rw [Finset.sup'_insert ht]
        exact (hi x).sup (ih ht)
  exact hs _ D.indices

theorem maximum_lower (per : Bool) (σ : ℝ) :
    ((L/128:ℕ):ℝ)*gain ≤ ∫ g, D.maximum per σ g ∂std (Edge L) := by
  have h : 2*(L/128) ≤ L := by omega
  have hh := PriorCode.chosen h (D.base ∘ D.pick) per σ
  rw [← hh.2]
  apply integral_mono hh.1 (D.maximum_int per σ)
  intro g
  change energy per σ g (plant (D.base ∘ D.pick) (bits h g)) ≤ _
  rw [← D.chosen]
  exact Finset.le_sup' (fun i => energy per σ g (D.word i)) (Finset.mem_univ _)

theorem partition_lower (rev : Bool) (β σ : ℝ) (per : Bool) (g : Edge L → ℝ)
    (i : Index L) :
    (if rev then (2:ℝ) else 1) * exp (β * energy per σ g (D.word i)) ≤
      Covariance.norm (D.weight rev) (energy per σ g) β := by
  let R := Covariance.ray (D.weight rev) (energy per σ g) β
  have h (S : Finset (Spin L)) : (∑ x ∈ S, R x) ≤ Covariance.norm (D.weight rev) (energy per σ g) β :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => mul_nonneg (D.nonneg rev x) (exp_pos _).le)
  cases rev
  · simpa [R,Covariance.ray,D.one] using h {D.word i}
  · have hf := D.no_flip i i
    have hh := h {D.word i, ChainBoundary.flip L (D.word i)}
    simp only [R,Finset.sum_pair hf,Covariance.ray,D.reversed,D.one,flip_energy,one_mul] at hh
    simpa only [ite_true,two_mul] using hh

theorem entropy (rev : Bool) (β σ : ℝ) (per : Bool) (g : Edge L → ℝ) :
    β * D.maximum per σ g - log (count L) ≤ β * thermal per β σ (D.weight rev) g := by
  let p := D.weight rev
  let X := energy per σ g
  let q := Covariance.law p X β
  let Z := Covariance.norm p X β
  let a := if rev then (2:ℝ) else 1
  let M := (count L:ℝ)
  have ha : 0 < a := by unfold a; split <;> norm_num
  have hm : 0 < M := by
    have h : 0 < count L := Nat.zero_lt_of_lt (D.pick (fun _ => false)).isLt
    unfold M
    exact_mod_cast h
  let B := β * D.maximum per σ g
  have hz : 0 < Z := Covariance.norm_pos (D.nonneg rev) (D.total rev) _ _
  have hz' : a * exp B ≤ Z := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' D.indices (fun i => X (D.word i))
    change D.maximum per σ g = energy per σ g (D.word i) at hi
    unfold B
    rw [hi]
    exact D.partition_lower rev β σ per g i
  have hq : ∑ y, q y = 1 := Covariance.law_total (D.nonneg rev) (D.total rev) _ _
  have hh (y : Spin L) :
      q y * ((B - log M + 1) - β * X y) ≤ p y / (a*M) := by
    have hy : 0 ≤ p y := D.nonneg rev _
    have ht : 0 ≤ q y := div_nonneg (mul_nonneg hy (exp_pos _).le) hz.le
    refine le_trans (mul_le_mul_of_nonneg_left
      (by linarith [add_one_le_exp (B - β*X y - log M)] :
        B - log M + 1 - β*X y ≤ exp (B - β*X y - log M)) ht) ?_
    change p y * exp (β * X y) / Z * _ ≤ _
    rw [div_mul_eq_mul_div, mul_assoc, ← exp_add,
      show β*X y + (B - β*X y - log M) = B - log M by ring,
      exp_sub, exp_log hm, div_le_div_iff₀ hz (mul_pos ha hm)]
    exact (le_of_eq (by field_simp)).trans (mul_le_mul_of_nonneg_left hz' hy)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun y _ => hh y
  have hp : ∑ y, p y = a*M := D.total_eq rev
  simp only [mul_sub,mul_left_comm (q _) β,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,hq,one_mul,← Finset.sum_div,hp,div_self (mul_pos ha hm).ne'] at ht
  change B - log M ≤ β * ∑ y, q y * X y
  linarith

theorem thermal_lower (rev : Bool) (β σ : ℝ) (per : Bool) :
    β * (∫ g, D.maximum per σ g ∂std (Edge L)) - log (count L) ≤
      β * ∫ g, thermal per β σ (D.weight rev) g ∂std (Edge L) := by
  have hm := D.maximum_int per σ
  have hi : Integrable (thermal per β σ (D.weight rev)) (std (Edge L)) :=
    thermal_int (D.nonneg rev) (D.total rev)
  have ht := integral_mono ((hm.const_mul β).sub (integrable_const (log (count L))))
    (hi.const_mul β) (D.entropy rev β σ per)
  erw [integral_sub (hm.const_mul β) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul, integral_const_mul] at ht
  exact ht

end
end LegacyCode.Design
