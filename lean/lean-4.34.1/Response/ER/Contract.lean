module

public import Response.ER.Replace
public import Response.ER.Slope
@[expose] public section

open MeasureTheory Real Finset
noncomputable section
namespace Response.ER
variable {k : ℕ} {C r d : ℝ} {P Q : Law}

def contraction (k : ℕ) (d r : ℝ) :=
  d * (6/(k:ℝ)) * ((k:ℝ)-1) * exp (-d*(1-r)/k)

theorem transform_gap (hk : 3 ≤ k) (hd : 0 ≤ d)
    (hg : Gap P Q C) (hc : 0 ≤ C) (hp : wild P ≤ r) (hq : wild Q ≤ r) :
    Gap (transform (by omega : 2 ≤ k) hd P) (transform (by omega : 2 ≤ k) hd Q)
      (contraction k d r * C) := by
  intro f L hL hf hl
  have hk' : 2 ≤ k := by omega
  let term (R : Law) (j : ℕ) := poissonMass d j * outputTest hk' (fun _ : Fin j => R) f
  have hs (R : Law) : HasSum (term R) (∫ x, f x ∂(transform hk' hd R).toMeasure) :=
    mean_transform hk' hd R hf
  have h := (hasSum_nat_add_iff' 1).mpr ((hs P).sub (hs Q))
  have h0 (R : Law) : term R 0 = poissonMass d 0 * f ⟨1,zero_le_one,le_rfl⟩ := by
    have hh (u : Fin 0 → UnitInterval) : message hk' u = ⟨1,zero_le_one,le_rfl⟩ := by
      ext; simp [message, inputs,beta_nil hk']
    simp [term,outputTest,hh]
  simp only [sum_range_one,h0,sub_self,sub_zero] at h
  have hb := (poisson_pgf d (1-(1-r)/k)).mul_left (d * variationFactor k L C)
  have he : L * (contraction k d r * C) =
      d * variationFactor k L C * exp (d * (1-(1-r)/k-1)) := by
    rw [show d * (1-(1-r)/k-1) = -d*(1-r)/k by ring]
    unfold variationFactor contraction
    ring
  rw [he, ← Real.norm_eq_abs]
  apply h.norm_le_of_bounded hb
  intro n
  unfold term
  rw [← mul_sub,norm_mul,Real.norm_eq_abs (poissonMass d _),abs_of_nonneg (mass_nonneg hd _),
    Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (replace_all hk hf hL hl hg hc hp hq n)
    (mass_nonneg hd (n+1))).trans
  rw [← mul_assoc,poisson_shift]
  exact le_of_eq (by ring)

theorem fixed_unique (hk : 3 ≤ k) (hd : 0 ≤ d)
    (hlt : contraction k d r < 1) (hp : wild P ≤ r) (hq : wild Q ≤ r)
    (hP : P = transform (by omega : 2 ≤ k) hd P)
    (hQ : Q = transform (by omega : 2 ≤ k) hd Q) : P = Q := by
  have hk' : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have hn : 0 ≤ contraction k d r := by
    unfold contraction
    have : 0 ≤ (k:ℝ)-1 := by linarith
    positivity
  apply gap_unique hn hlt
  intro C hc hg
  rw [hP,hQ]
  exact transform_gap hk hd hg hc hp hq
theorem wild_cont : Continuous wild :=
  ProbabilityMeasure.continuous_integral
    (BoundedContinuousFunction.mkOfCompact
      (ContinuousMap.mk (fun x : UnitInterval => x.val) continuous_subtypeVal))

theorem restricted_min (hk : 2 ≤ k) (hd : 0 < d) (hr : 0 ≤ r)
    (hb : ((k:ℝ)-1) * exp (-d*(1-r)/k) ≤ r) :
    ∃ P : Law, wild P ≤ r ∧ P = transform hk hd.le P ∧
      ∀ Q : Law, wild Q ≤ r → phi k d P ≤ phi k d Q := by
  have cs : IsCompact {P : Law | wild P ≤ r} :=
    (isClosed_le wild_cont continuous_const).isCompact
  let Z : Law := ⟨Measure.dirac origin, by infer_instance⟩
  have hz : wild Z = 0 := by simp [Z,wild,origin]
  obtain ⟨P,hp,hm⟩ := cs.exists_isMinOn ⟨Z,hz.le.trans hr⟩ (continuous_phi hk hd.le).continuousOn
  change wild P ≤ r at hp
  refine ⟨P,hp,fixed_of_segment hk hd P ?_,fun Q hQ => hm hQ⟩
  intro t
  apply hm
  change wild (mix P (transform hk hd.le P) t) ≤ r
  have hw : wild (mix P (transform hk hd.le P) t) =
      (1-t.val) * wild P + t.val * wild (transform hk hd.le P) :=
    mix_integral _ _ _ (show Continuous (fun u : UnitInterval => u.val) from continuous_subtypeVal)
  rw [hw]
  nlinarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr t.property.2),
    mul_le_mul_of_nonneg_left (invariant hk hd.le hb hp) t.property.1]

theorem unique_small (hk : 3 ≤ k) (hd : 0 < d) (hr : 0 ≤ r)
    (hb : ((k:ℝ)-1) * exp (-d*(1-r)/k) ≤ r)
    (hc : contraction k d r < 1) :
    ∃! P : Law, wild P ≤ r ∧ P = transform (by omega : 2 ≤ k) hd.le P := by
  obtain ⟨P,hp,hP,_⟩ := restricted_min (by omega : 2 ≤ k) hd hr hb
  exact ⟨P,⟨hp,hP⟩,fun Q hq => fixed_unique hk hd.le hc hq.1 hp hq.2 hP⟩

end Response.ER
