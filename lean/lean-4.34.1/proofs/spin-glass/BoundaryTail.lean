module

public import WeakUniqueness
public import SpinReweight
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
@[expose] public section

/-!
# Stability of local agreement under one coordinate update

A fixed list of global sites is eventually inside all volumes of the
exhaustion. We use products of their spins. Agreement on all bounded
cylinder tests in particular entails agreement on these products.
-/

namespace BoundaryTail

open MeasureTheory Filter Real SpinChain ChainBoundary BoundaryGap InfiniteExterior SpinReweight
open scoped Topology
noncomputable section

def test (β σ : ℝ) (j : Selection) (w : List ℤ) (n : ℕ) (ω : Ω) :=
  delta β σ (left j n) (project (BoundaryGap.size n) (left j n) σ ω) w

def E (β σ : ℝ) (j : Selection) : Set Ω :=
  {ω | ∀ w : List ℤ, Tendsto (fun n => test β σ j w n ω) atTop (𝓝 0)}

theorem measurable_test (β σ : ℝ) (j : Selection) (w : List ℤ) (n : ℕ) :
    Measurable (test β σ j w n) := by
  have hm : Measurable (fun d : Draw (BoundaryGap.size n) => delta β σ (left j n) d w) := by
    unfold delta moment Covariance.mean law Covariance.law Covariance.norm Covariance.ray
      charge energy
    fun_prop
  exact hm.comp (measurable_project _ _ _)

theorem measurable (β σ : ℝ) (j : Selection) : MeasurableSet (E β σ j) := by
  rw [E, Set.ofPred_forall]
  exact MeasurableSet.iInter fun w =>
    measurableSet_tendsto (𝓝 0) (measurable_test β σ j w)

theorem origin {β σ : ℝ} {j : Selection} {ω : Ω} (h : ω ∈ E β σ j) :
    Tendsto (fun n => WeakUniqueness.contrast project β σ j n ω) atTop (𝓝 0) := by
  have he (n : ℕ) : test β σ j [0] n ω = WeakUniqueness.contrast project β σ j n ω := by
    have hh (x : Spin (BoundaryGap.size n)) : bit (left j n) 0 x = sign x (j n) := by
      simp [bit, left]
    simp only [test, delta, moment, word, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, hh, WeakUniqueness.contrast, WeakUniqueness.originMag, mag, vec]
  simp only [← he]
  exact h [0]

/-- The exponent of the reweighting factor is constant across all
sufficiently large volumes. Decreasing and diagonal keys do nothing. -/
def shift (β σ : ℝ) (ω : Ω) (e : ℤ × ℤ) (a : ℝ) : ℝ :=
  if e.1 < e.2 then β * ((e.2-e.1).toNat : ℝ)^(-σ) * (a - ω e) else 0

theorem energy_change {L : ℕ} {z : ℤ} {e : ℤ × ℤ}
    (hi : e.1 ∈ Set.Ico z (z + L)) (hj : e.2 ∈ Set.Ico z (z + L))
    (β σ : ℝ) (ω : Ω) (a : ℝ) (x : Spin L) :
    β * energy false σ (project L z σ (Function.update ω e a)).1 x =
      β * energy false σ (project L z σ ω).1 x +
      shift β σ ω e a * (bit z e.1 x * bit z e.2 x) := by
  simp only [Set.mem_Ico] at hi hj
  let k : Edge L := (⟨(e.1-z).toNat, by omega⟩, ⟨(e.2-z).toNat, by omega⟩)
  have hk₁ : z + k.1.val = e.1 := by dsimp [k]; omega
  have hk₂ : z + k.2.val = e.2 := by dsimp [k]; omega
  have hk : (z+k.1.val, z+k.2.val) = e := Prod.ext hk₁ hk₂
  have hd : SpinChain.dist false k = (e.2-e.1).toNat := by
    change k.2.val - k.1.val = _
    omega
  have hb : k.1 < k.2 ↔ e.1 < e.2 := by
    change k.1.val < k.2.val ↔ _
    omega
  have hother (p : Edge L) (h : p ≠ k) :
      (project L z σ (Function.update ω e a)).1 p = (project L z σ ω).1 p := by
    apply Function.update_of_ne
    intro he
    have ht := Prod.mk.inj (he.trans hk.symm)
    exact h (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  rw [← sub_eq_iff_eq_add', ← mul_sub, energy, energy, ← Finset.sum_sub_distrib]
  by_cases h : e.1 < e.2
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hb.mpr h⟩) (fun p _ hp => by rw [hother p hp, sub_self])]
    rw [hd, shift, ite_eq_left h, bit, bit, ite_eq_left hi.1, ite_eq_left hj.1]
    have h₁ : (project L z σ (Function.update ω e a)).1 k = a :=
      show Function.update ω e a (z+k.1.val, z+k.2.val) = a by rw [hk, Function.update_self]
    have h₂ : (project L z σ ω).1 k = ω e := congrArg ω hk
    rw [h₁, h₂]
    dsimp only [k]
    ring
  · rw [shift, ite_eq_right h, zero_mul, Finset.sum_eq_zero, mul_zero]
    intro p hp
    have hpk : p ≠ k := by
      intro he
      subst p
      exact h (hb.mp (Finset.mem_filter.mp hp).2)
    rw [hother p hpk, sub_self]

/-- A change to one coordinate cannot destroy agreement on all words.
The two endpoint coordinates eventually lie in every interval. Then the
exterior fields agree identically and only the internal tilt is changed. -/
theorem stable {β σ : ℝ} {j : Selection} (hj : Middle j)
    (ω : Ω) (e : ℤ × ℤ) (a : ℝ) (h : ω ∈ E β σ j) : Function.update ω e a ∈ E β σ j := by
  intro w
  let r := shift β σ ω e a
  let f (n : ℕ) := (|A r * test β σ j w n ω +
      B r * test β σ j (e.1 :: e.2 :: w) n ω| +
      |B r * test β σ j [e.1, e.2] n ω|) / (A r - |B r|)
  have ht : Tendsto f atTop (𝓝 0) := by
    have h₁ := (h w).const_mul (A r)
    have h₂ := (h (e.1 :: e.2 :: w)).const_mul (B r)
    have h₃ := (h [e.1,e.2]).const_mul (B r)
    simpa only [mul_zero, add_zero, abs_zero, zero_div] using
      (((h₁.add h₂).abs).add h₃.abs).div_const (A r - |B r|)
  obtain ⟨n₁, h₁⟩ := exhaust hj e.1
  obtain ⟨n₂, h₂⟩ := exhaust hj e.2
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop n₁, eventually_ge_atTop n₂] with n hn₁ hn₂
  have hi := h₁ n hn₁
  have hk := h₂ n hn₂
  have he : (project (BoundaryGap.size n) (left j n) σ ω).2 =
      (project (BoundaryGap.size n) (left j n) σ (Function.update ω e a)).2 :=
    exterior_eq (e := e) hi.1 hk.2 (fun p hp => (Function.update_of_ne hp a ω).symm)
  exact reweight he (energy_change hi hk β σ ω a) w

end

end BoundaryTail
