module

public import SATWarningPrefix
public import Response.SATSign.FaceHighGridSum
public import Response.SATModel.Certified
@[expose] public section

/-!
The entrywise lower bound retains all of the original denominator, including
the mass omitted by truncation. Only the first three orders are needed in
the selected high-window cut; at every higher order use nonnegativity.
-/
namespace Response.SATSign.Warning3
open Response.SATModel.Field
open Response.ER (Law)
open Response.SATSign.WarningGrid (loPow pairLo newAtom new pair_bounds new_mass highPrice_mesh new_pos)

private theorem prod_eq (m t a : ℕ) :
    productDown m t a = loPow 100000 m t a := by
  induction t generalizing a with
  | zero => rfl
  | succ n ih => exact ih _

private theorem entry_eq (t : ℕ) (p q : ℕ × ℕ) : entry t p q =
    (newAtom p).weight * (newAtom q).weight * WarningGrid.atomLo 100000 t (newAtom p) (newAtom q) := by
  dsimp only [entry]
  rw [prod_eq]
  rfl

private theorem pair_eq (t : ℕ) : pairSum (entry t) Mesh.small = pairLo 100000 t new := by
  unfold pairSum pairLo new
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  exact entry_eq t p q

private theorem scalar {z n a b : ℝ}
    (h : (1000*z+259)*10^34 ≤ n)
    (hp : n/(100000*(1000000000000000000:ℝ)^2) ≤ b)
    (he : -(259/10000000) ≤ a - b) : z/10000 ≤ a := by
  linarith only [hp, he, h]

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem kUnits_verified {d : ℝ} {P : Law}
    (hd : d∈Rates) (hP : P∈Response.SATModel.Field.Box)
    {t : ℕ} (ht : 1≤t) (ht' : t≤25) :
    (kUnits t:ℝ)/rowScale≤highPriorCoefficient (Response.SAT.armPrior d P) (Response.SAT.armPrior d P) t := by
  by_cases hu : t ≤ 3
  · have hl := full_lower t ht hu
    rw [pair_eq] at hl
    have hlr : (1000*(units t:ℝ)+259)*10^34 ≤ (pairLo 100000 t new:ℝ) := by exact_mod_cast hl
    have hp := (pair_bounds (D:=100000) (by decide) new new_pos t).1
    rw [new_mass,← highPrice_mesh] at hp
    have he := (abs_le.mp (highPriorCoefficient_uniformArm Mesh.verified_accurate hd hP ht ht')).1
    unfold kUnits rowScale
    push_cast at hp ⊢
    exact scalar hlr hp he
  · have hz : units t = 0 := by unfold units; split <;> omega
    simpa only [kUnits, hz, Int.natCast_zero, Int.cast_zero, zero_div] using
      highPriorCoefficient_nonneg (Response.SAT.armPrior d P) (Response.SAT.armPrior d P) t

#print axioms kUnits_verified
end Response.SATSign.Warning3
