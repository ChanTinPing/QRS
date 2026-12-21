module

public import ZigzagPosMomAbsent
public import ZigzagRepairNextScreen
@[expose] public section

/-! The same absence certificate on the reference graph. The
normalization is a density relative to the uniform graph law. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Shadow
variable {n x b k f : ℕ} {V : Block n} {P : Finset (Block x)} {ε : ℝ}

def uncut (b k f : ℕ) (P : Finset (Block x)) (G : Graph x) :=
  integratedHighWeight (b:=b) (k:=k) P (rawTilt x f) G/highGraphSingleBenchmark x k b f

theorem uncut_map (h : V.card = x) (b k f : ℕ) (P : Finset (Block x)) (G : Graph n) :
    ambientMass h b k f P G = uncut b k f P (project h G)/Fintype.card (Graph n) := by
  unfold ambientMass ambient uncut
  ring

theorem uncut_nn (hb : 0 < b) (bp : 0 < highGraphSingleBenchmark x k b f)
    (P : Finset (Block x)) (G : Graph x) : 0 ≤ uncut b k f P G := by
  have e := mix_bounds hb k P (rawTilt x f) G
  exact div_nonneg (e.1.trans e.2) bp.le

theorem query (h : V.card = x) (b k f : ℕ) (P : Finset (Block x)) (S : ER.Edges x) :
    (∑ G, ambientMass h b k f P G * Zigzag.miss (S.map (edge h)) G) =
      finiteMean (fun G => uncut b k f P G * Zigzag.miss S G) := by
  rw [← project_mean h]
  simp only [finiteMean,uncut_map,lift_miss,div_mul_eq_mul_div,← sum_div]

theorem Absent.test {h : V.card = x} (a : Absent h b k f P ε)
    (S : ER.Edges x) (leg : S ⊆ ER.pairs x) :
    finiteMean (fun G => uncut b k f P G * Zigzag.miss S G) ≤
      exp (ηBound x b k*S.card+ε)/(2:ℝ)^(S \ internal P).card := by
  have z : S.map (edge h) ⊆ ER.pairs n := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_map.mp he
    exact (edge_legal h i).mpr (leg hi)
  have t := a.absent _ z
  rw [query,card_map,← map_sdiff,card_map] at t
  exact t

theorem Absent.input {h : V.card = x} (a : Absent h b k f P ε) (hb : 0 < b) :
    Witness.Input P (fun U => U.card ≤ b) (fun G => uncut b k f P G/Fintype.card (Graph x)) := by
  refine ⟨fun G => div_nonneg (uncut_nn hb a.positive P G) (by positivity),?_⟩
  intro U hu
  have z : (inside U).map (edge h) ⊆ ER.pairs n := by rw [Shadow.inner];exact inside_subset _
  have e := a.short _ z (by rw [card_map,inside_size];exact Nat.choose_mono _ hu)
  rw [query,← map_sdiff,card_map] at e
  simpa only [finiteMean,div_mul_eq_mul_div,← sum_div] using e

#print axioms Absent.input
end CountGate

end Response.Zigzag.Replica.FibreRepair
