module

public import CriticalQuerySeededReferenceNumeric0795
public import CriticalQueryActualLateNativeReferenceForestAtomPGWSeedTail
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Topology Predictable Poissonization Reference
open scoped Classical Topology
noncomputable section

theorem seeded_reference_0795_average_debt (A ε : ℝ) (hA : 0<A) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop,∀ (r L : ℕ) (q : ℝ) (hq : 0<q),
      let μ := (r:ℝ)*q
      let hμ : 0≤μ := by positivity
      let T := nativePlantedHorizon0795 A R
      let W := ⌈2*R⌉₊
      R/2≤(r:ℝ) → (r:ℝ)≤2*R → R^(-41/200:ℝ)/128≤1-μ →
      0<T ∧ 2*T≤r ∧ r≤W+2 ∧
      pathMean (nativeCyclicCanonicalCountLaw r L μ hμ)
        (fun u=>seededReferenceProductionDebt r (nativeCyclicCanonicalSeedList u).sum T W T q μ+(T:ℝ)^2*q)≤
        ε+8192/A := by
  filter_upwards [seeded_reference_0795_pointwise_debt A ε hA hε,eventually_ge_atTop (1:ℝ)] with R hD hR
  intro r L q hq μ hμ T W hrlo hrhi hG
  have hR0 : 0<R := zero_lt_one.trans_le hR
  let g := 1-μ
  have hg : 0<g := (show 0<R^(-41/200:ℝ)/128 by positivity).trans_le hG
  have hμ1 : μ<1 := by dsimp [g] at hg; linarith
  obtain ⟨hT,hR1,hR2,hD⟩ := hD r q hq hrlo hrhi hμ1
  refine ⟨hT,hR1,hR2,?_⟩
  let P := nativeCyclicCanonicalCountLaw r L μ hμ
  let s (u : Fin L→Option (Fin r)) : ℝ := (nativeCyclicCanonicalSeedList u).sum
  have hS : pathMean P s≤1/(2*g) := native_cyclic_seed_mean r L μ hμ hμ1
  have hDen : 0<g*(T:ℝ) := mul_pos hg (Nat.cast_pos.mpr hT)
  have hAvg : pathMean P (fun u=>ε+s u/(g*(T:ℝ)))=ε+pathMean P s/(g*(T:ℝ)) := by
    unfold pathMean
    simp only [mul_add,sum_add_distrib,←sum_mul,P.total,one_mul,←mul_div_assoc,←sum_div]
  have hCut : (1/(2*g))/(g*(T:ℝ))≤8192/A := by
    have hTL : A*R^(41/100:ℝ)≤(T:ℝ) := Nat.le_ceil _
    have hlow : (R^(-41/200:ℝ)/128)^2*(A*R^(41/100:ℝ))≤g^2*(T:ℝ) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hG _) hTL (by positivity) (by positivity)
    have he : 2*((R^(-41/200:ℝ)/128)^2*(A*R^(41/100:ℝ)))=A/8192 := by
      calc
        _ = A/8192*((R^(-41/200:ℝ)*R^(-41/200:ℝ))*R^(41/100:ℝ)) := by ring
        _ = _ := by rw [←Real.rpow_add hR0,←Real.rpow_add hR0]; norm_num
    rw [div_div,show 2*g*(g*(T:ℝ))=2*(g^2*(T:ℝ)) by ring]
    have h := one_div_le_one_div_of_le (show 0<A/8192 by positivity)
      (show A/8192≤2*(g^2*(T:ℝ)) by rw [←he]; exact mul_le_mul_of_nonneg_left hlow (by norm_num))
    exact h.trans_eq (by field_simp)
  calc
    _ ≤ pathMean P (fun u=>ε+s u/(g*(T:ℝ))) := by
      unfold pathMean
      exact sum_le_sum (fun u _=>mul_le_mul_of_nonneg_left (hD (nativeCyclicCanonicalSeedList u).sum) (P.nonneg u))
    _ = ε+pathMean P s/(g*(T:ℝ)) := hAvg
    _ ≤ ε+(1/(2*g))/(g*(T:ℝ)) := add_le_add_right (div_le_div_of_nonneg_right hS hDen.le) _
    _ ≤ _ := add_le_add_right hCut _

#print axioms seeded_reference_0795_average_debt
end
end JSP960.CriticalQuery.FixedSample
