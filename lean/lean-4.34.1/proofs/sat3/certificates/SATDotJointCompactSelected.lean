module

public import SATDotJointCompactBaseline
public import SATDotPriorChord
@[expose] public section

/-! The same exact compact integer charge applies on the original
certified prior box, not to a separately selected prior. -/
noncomputable section
namespace Response.SATSign.DotMoment
open Response.ER (Law)
open Response.SAT
open Response.SATModel.Field (Row endpoints)
open Response.SATSign (orbitRows)
open Finset

private theorem compactAnchors_eq : compactAnchors =
    orbitRows.map (fun r : Row=> (r.1,r.2.1.toNat)) := by decide +kernel

theorem actual_compact_old_from_box {ρ : Law} (hbox : ρ∈Response.SATModel.Field.Box) (k : ℕ) :
    (compactOldUnits k:ℝ)/10^10 ≤ gramOldMoment ρ k := by
  refine compactOldUnits_from_anchors ρ ?_ k
  intro p hp
  rw [compactAnchors_eq] at hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  have h := (endpoints hbox hr).1
  change (r.2.1:ℝ) ≤ 10000000000*gramOldMoment ρ r.1 at h
  by_cases ht : 0≤r.2.1
  · have he : ((r.2.1.toNat:ℕ):ℤ) = r.2.1 := Int.toNat_of_nonneg ht
    have he' : (r.2.1.toNat:ℝ) = (r.2.1:ℝ) := by exact_mod_cast he
    rw [he']
    apply (div_le_iff₀ (by norm_num)).mpr
    rw [show (10:ℝ)^10=10000000000 by norm_num, mul_comm]
    exact h
  · rw [Int.toNat_of_nonpos (le_of_not_ge ht)]
    simpa only [Nat.cast_zero,zero_div] using gramOldMoment_nonneg ρ r.1

theorem actual_joint_compact_on_box {ρ : Law} {ν : ChannelLaw} {d : ℝ}
    (hr : Regular ρ) (hbox : ρ∈Response.SATModel.Field.Box)
    (hc : Calibrated ρ ν) (hd : 0<d) (hd' : 2*d≤12.80036)
    (hκ : 0.74≤physicalKappa d ν) :
    (∑ s∈range 96, ∑ t∈range 26,roundedBeta s t * jointDefect ρ ν s t)≤0.047524 :=
  actual_joint_compact hr hc hd hd' hκ (scalar_price_chord hbox) compactOldUnits
    (actual_compact_old_from_box hbox) compact_actual_baseline.ge

#print axioms actual_compact_old_from_box
#print axioms actual_joint_compact_on_box
end Response.SATSign.DotMoment
