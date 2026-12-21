module

public import Response.ER.Jensen
@[expose] public section
open MeasureTheory Real Finset
noncomputable section
namespace Response.ER
variable {k : ℕ} {d : ℝ}

def expectedMissing (k : ℕ) (d : ℝ) (P : Law) :=
  k * exp (-d*(1-wild P)/k)

theorem vertex_lower (hk : 2 ≤ k) (hd : 0 ≤ d) (P : Law) :
    log k - d*(1-wild P)/((k:ℝ)-1) - log (1+expectedMissing k d P) ≤ vertex k d P := by
  let b := expectedMissing k d P
  have hb : 0 ≤ b := by unfold b expectedMissing; positivity
  have h₀ := mass_total hd
  have h₁ := mass_mean hd
  have he : HasSum (fun i => poissonMass d i * (k * missOne k P ^ i)) b := by
    have h := (poisson_pgf d (missOne k P)).mul_left (k:ℝ)
    rw [show d*(missOne k P-1) = -d*(1-wild P)/k by unfold missOne;ring] at h
    exact h.congr_fun (fun i => by ring)
  have h : HasSum (fun i => poissonMass d i * (log k - i*(1-wild P)/((k:ℝ)-1) -
      log (1+b) - ((k:ℝ)*missOne k P^i-b)/(1+b)))
      (log k - d*(1-wild P)/((k:ℝ)-1) - log (1+b)) := by
    have h' := (((h₀.mul_right (log k)).sub ((h₁.mul_right (1-wild P)).div_const ((k:ℝ)-1))).sub
      (h₀.mul_right (log (1+b)))).sub ((he.sub (h₀.mul_right b)).div_const (1+b))
    simp only [one_mul,sub_self,zero_div,sub_zero] at h'
    exact h'.congr_fun fun i => by ring
  exact hasSum_le (fun i => mul_le_mul_of_nonneg_left (degree_lower hk hb P i)
    (mass_nonneg hd _)) h (summable_vertex hk hd P).hasSum

theorem energy_lower (hk : 2 ≤ k) (P : Law) :
    (1-wild P)^2 / k ≤ energy k P P := by
  have hs := energy_series hk P P
  have h := hs.summable.le_tsum 0 fun n _ => by
    have h : 0 ≤ coeff k n := by unfold coeff; positivity
    exact mul_nonneg h (mul_self_nonneg _)
  have hi : Integrable (fun u : UnitInterval => u.val) P.toMeasure :=
    continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : moment P 1 = 1 - wild P := by
    simp only [moment,pow_one]
    rw [integral_sub (integrable_const _) hi]
    simp [wild]
  rw [hs.tsum_eq,Nat.zero_add,he] at h
  simp [coeff] at h
  exact le_trans (le_of_eq (by ring)) h

theorem phi_lower (hk : 2 ≤ k) (hd : 0 ≤ d) (P : Law) :
    log k - d*(1-wild P)/((k:ℝ)-1) - log (1+expectedMissing k d P) +
    d/2*((1-wild P)^2/k) ≤ phi k d P := by
  have he : phi k d P = vertex k d P + d / 2 * energy k P P := by
    unfold phi energy
    rw [integral_neg,mul_neg,← sub_eq_add_neg]
    rfl
  rw [he]
  exact add_le_add (vertex_lower hk hd P)
    (mul_le_mul_of_nonneg_left (energy_lower hk P) (by positivity))
end Response.ER
