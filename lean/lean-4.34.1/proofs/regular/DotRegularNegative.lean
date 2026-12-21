module

public import RegularCircuitLaw
public import Response.Regular.DotOutsideAsymEndpoint
@[expose] public section

/-! Direct hard negative test in the actual uniform simple regular graph.
There is no assumed interpolation or external upper-bound theorem. -/

open Filter Real Response.Regular Response.Regular.PairingLimit
open scoped Topology
noncomputable section
namespace Response.Regular.DotOuter

theorem explicitPairing_simple_limit {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n => pairingSimpleMass (explicitPairing d n)) (admissible d)
      (𝓝 (exp (-(((d:ℝ)^2-1)/4)))) := by
  have h := simple_probability (explicitPairing d) hd (explicitPairing_good d)
  simpa only [restricted,pairingSimpleMass,Response.Regular.PairingLimit.total_eq] using h

theorem regular_negative_by_occupancy {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    {p : ℝ} (hp : 0 < p) (cap : (k:ℝ)*p < 1)
    (negative : log (Response.Regular.Z p k d) - (d:ℝ)/2*log (Response.Regular.q p k) < 0) :
    Tendsto (cdf d k) (admissible d) (𝓝 0) := by
  let a : Response.ER.UnitInterval :=
    ⟨1-(k:ℝ)*p,sub_nonneg.mpr cap.le,sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hp.le)⟩
  have ha : 0 < a.val := sub_pos.mpr cap
  have p_eq : (1-a.val)/k = p := by
    have kn : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    change (1-(1-(k:ℝ)*p))/k = p
    field_simp
    ring
  have H : log (Response.Regular.Z ((1-a.val)/k) k d) -
      (d:ℝ)/2*log (Response.ER.q k a.val a.val) < 0 := by
    rw [regular_pair_identity hk,p_eq]
    exact negative
  exact regular_negative_from_simplicity hk hd a ha H (exp_pos _)
    (explicitPairing_simple_limit hd)

#print axioms regular_negative_by_occupancy
end Response.Regular.DotOuter
