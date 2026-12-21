module

public import ExteriorSeries
public import WeakUniqueness
@[expose] public section

/-!
# Finite spin gauges on the common Gaussian disorder

A finite set of sites specifies sign changes on all incident couplings.
They preserve the entire product law. Once the interval contains the set,
both exterior rays have unchanged outer signs and the field at an inner site
changes by its site sign. The associated bijection of spin configurations
preserves the unnormalized weights, so the magnetization has the same sign
transformation.
-/

namespace Gauge
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real InfiniteExterior
open ChainBoundary BoundaryGap WeakUniqueness
open scoped Topology

def sign (U : Finset ℤ) (i : ℤ) : ℝ := if i ∈ U then -1 else 1

def flip (U : Finset ℤ) (ω : Ω) (e : ℤ × ℤ) : ℝ := sign U e.1 * sign U e.2 * ω e

theorem sign_sq (U : Finset ℤ) (i : ℤ) : sign U i ^ 2 = 1 := by
  unfold sign
  split <;> norm_num

theorem preserving (U : Finset ℤ) : MeasurePreserving (flip U) μ μ := by
  let f := fun (e : ℤ × ℤ) (x : ℝ) => sign U e.1 * sign U e.2 * x
  have hf (e : ℤ × ℤ) : Measurable (f e) := by unfold f; fun_prop
  have hm (e : ℤ × ℤ) : (gaussianReal 0 1).map (f e) = gaussianReal 0 1 := by
    unfold f
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mk, mul_pow, sign_sq, one_mul, NNReal.coe_one]
  refine ⟨by unfold flip; fun_prop, ?_⟩
  exact (Measure.infinitePi_map_pi (fun _ : ℤ × ℤ => gaussianReal 0 1) hf).trans
    (congrArg Measure.infinitePi (funext hm))

variable {L : ℕ} {z : ℤ} {σ : ℝ} {U : Finset ℤ}

private theorem cut_flip (hU : (U : Set ℤ) ⊆ Set.Ico z (z + L))
    (σ : ℝ) (i : Fin L) (n : ℕ) (ω : Ω) :
    naturalCut z σ i n (flip U ω) = sign U (z + i.val) * naturalCut z σ i n ω := by
  unfold naturalCut
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hl : z - 1 - k ∉ U := by
    intro h
    have := (hU h).1
    omega
  have hr : z + L + k ∉ U := by
    intro h
    have := (hU h).2
    omega
  simp only [flip, sign, ite_eq_right hl, ite_eq_right hr]
  ring

theorem exterior_flip (hU : (U : Set ℤ) ⊆ Set.Ico z (z + L)) (hσ : 1/2 < σ) :
    ∀ᵐ ω ∂μ, ∀ i : Fin L, (project L z σ (flip U ω)).2 i =
      sign U (z + i.val) * (project L z σ ω).2 i := by
  filter_upwards [all_exteriors_ae hσ,
    (preserving U).quasiMeasurePreserving.ae (all_exteriors_ae hσ)] with ω ha hb
  intro i
  apply tendsto_nhds_unique (hb L z i)
  apply ((ha L z i).const_mul (sign U (z + i.val))).congr
  exact fun _ => (cut_flip hU σ i _ ω).symm

private def spins (U : Finset ℤ) (z : ℤ) (L : ℕ) : Equiv.Perm (SpinChain.Spin L) :=
  let f := fun (x : SpinChain.Spin L) (i : Fin L) => if z + i.val ∈ U then !(x i) else x i
  have hf : Function.Involutive f := by
    intro x
    funext i
    unfold f
    split <;> simp_all
  ⟨f, f, hf, hf⟩

private theorem spins_sign (U : Finset ℤ) (z : ℤ) (x : SpinChain.Spin L) (i : Fin L) :
    SpinChain.sign (spins U z L x) i = sign U (z + i.val) * SpinChain.sign x i := by
  simp only [SpinChain.sign, dite_eq_left i.isLt]
  change (if (if z + i.val ∈ U then !(x i) else x i) then (1 : ℝ) else -1) =
    sign U (z + i.val) * (if x i then 1 else -1)
  unfold sign
  by_cases h : z + i.val ∈ U <;> cases hx : x i <;> simp [h]

private theorem mag_flip (β : ℝ) (ω : Ω)
    (hω : ∀ i : Fin L, (project L z σ (flip U ω)).2 i =
      sign U (z + i.val) * (project L z σ ω).2 i)
    (c : Fin L → ℝ) (i : Fin L) :
    mag β σ c i (project L z σ (flip U ω)) =
      sign U (z + i.val) * mag β σ c i (project L z σ ω) := by
  let d := project L z σ ω
  let d' := project L z σ (flip U ω)
  let T := spins U z L
  have he (y : SpinChain.Spin L) : SpinChain.energy false σ d'.1 (T y) =
      SpinChain.energy false σ d.1 y := by
    unfold SpinChain.energy
    refine Finset.sum_congr rfl fun e _ => ?_
    have hh : d'.1 e = sign U (z + e.1.val) * sign U (z + e.2.val) * d.1 e := rfl
    unfold T
    rw [hh, spins_sign, spins_sign]
    unfold sign
    split_ifs <;> ring
  have hf (y : SpinChain.Spin L) : charge c d'.2 (T y) = charge c d.2 y := by
    unfold charge vec
    refine Finset.sum_congr rfl fun k _ => ?_
    have hh : d'.2 k = sign U (z + k.val) * d.2 k := hω k
    unfold T
    rw [hh, spins_sign]
    unfold sign
    split <;> ring
  have hr (y : SpinChain.Spin L) :
      Covariance.ray (fun x => exp (β * charge c d'.2 x))
        (SpinChain.energy false σ d'.1) β (T y) =
      Covariance.ray (fun x => exp (β * charge c d.2 x)) (SpinChain.energy false σ d.1) β y := by
    rw [Covariance.ray, Covariance.ray, he, hf]
  have hl (y : SpinChain.Spin L) : law β σ c d' (T y) = law β σ c d y := by
    unfold law Covariance.law Covariance.norm
    rw [hr, ← Equiv.sum_comp T (Covariance.ray (fun x => exp (β * charge c d'.2 x))
      (SpinChain.energy false σ d'.1) β)]
    simp only [hr]
  change mag β σ c i d' = sign U (z + i.val) * mag β σ c i d
  unfold mag Covariance.mean vec
  rw [← Equiv.sum_comp T (fun x => law β σ c d' x * SpinChain.sign x i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hl]
  unfold T
  rw [spins_sign]
  ring

/-- At every sufficiently large volume the fixed origin spin acquires the
negative sign. The same null set works for the whole volume sequence. -/
theorem origin_flip (U : Finset ℤ) (h0 : 0 ∈ U) (β : ℝ) (hσ : 1/2 < σ)
    {j : Selection} (hj : Middle j) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      originMag project β σ j 1 n (flip U ω) = -originMag project β σ j 1 n ω := by
  have hu : ∀ᶠ n in atTop, ∀ i ∈ U, i ∈ block j n := by
    apply (eventually_all_finset U).mpr
    exact fun i _ => eventually_atTop.2 (exhaust hj i)
  have h (n : ℕ) : ∀ᵐ ω ∂μ, (∀ i ∈ U, i ∈ block j n) →
      originMag project β σ j 1 n (flip U ω) = -originMag project β σ j 1 n ω := by
    by_cases hU : ∀ i ∈ U, i ∈ block j n
    · have hs : (U : Set ℤ) ⊆ Set.Ico (left j n) (left j n + BoundaryGap.size n) := by
        exact fun {_} hi => hU _ hi
      filter_upwards [exterior_flip hs hσ] with ω hω
      intro _
      unfold originMag
      rw [mag_flip β ω hω, at_origin j n, sign, ite_eq_left h0, neg_one_mul]
    · exact Eventually.of_forall fun _ hh => False.elim (hU hh)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact hu.mono fun n hn => hω n hn

end
end Gauge
