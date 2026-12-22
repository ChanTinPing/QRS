module

public import SATDotJointCompact
@[expose] public section

/-! Small integer verification for the exact retained Gram rectangle.
The old moment brackets are the same certified orbit rows used by the
selected-prior polynomial bounds. No interpolation or new table load. -/
noncomputable section
namespace Response.SATSign.DotMoment
open MeasureTheory Finset
open Response.ER (Law UnitInterval)

def compactAnchors : List (ℕ×ℕ) := [(1,4291990799),(2,2672612650),(3,1918211014),(4,1483542034),(5,1201681240),(6,1004597915),(7,859379518),(8,748164749),(9,660425575),(10,589556762),(11,531206653),(12,482393103),(13,441005153),(14,405507392),(15,374756944),(16,347885910),(17,324223725),(18,303244371),(19,284529544),(20,267742594),(21,252609629),(22,238905634),(23,226444099),(24,215069162),(25,204649616),(26,195074250),(27,186248196),(28,178090090),(29,170529736),(30,163506280),(31,156966722),(32,150864698),(33,145159482),(34,139815152),(35,134799930),(36,130085589),(40,113772146),(45,97791697),(50,85291719),(56,73520481),(63,62909835),(70,54653010),(78,47241415),(87,40730540),(97,35093645),(108,30259228),(120,26136502),(134,22394065),(149,19281100),(166,16538055),(185,14163760),(206,12132591),(229,10407539),(255,8897102),(284,7596529),(316,6488867),(351,5551709),(390,4743313),(433,4053588),(481,3458161),(534,2950144),(593,2513369),(659,2136767),(732,1816038),(813,1542021),(903,1307705),(1003,1107480),(1114,936662),(1237,791162),(1374,666603),(1526,560426),(1593,521564)]

def compactOldUnits (k : ℕ) : ℕ :=
  match compactAnchors.find? (fun r=>decide (k≤r.1)) with
  | none => 0
  | some p => p.2

theorem gramOldMoment_antitone (ρ : Law) {j k : ℕ} (h : j≤k) :
    gramOldMoment ρ k≤gramOldMoment ρ j := by
  unfold gramOldMoment
  apply integral_mono <;> try exact Response.SAT.compact_int (continuous_subtypeVal.pow _)
  intro x
  have he : x.val^k=x.val^j*x.val^(k-j) := by
    rw [← pow_add,Nat.add_sub_of_le h]
  change x.val^k ≤ x.val^j
  rw [he]
  exact mul_le_of_le_one_right (pow_nonneg x.property.1 _) (pow_le_one₀ x.property.1 x.property.2)

theorem compactOldUnits_from_anchors (ρ : Law)
    (h : ∀ p∈compactAnchors, (p.2:ℝ)/10^10 ≤ gramOldMoment ρ p.1) :
    ∀ k, (compactOldUnits k:ℝ)/10^10≤gramOldMoment ρ k := by
  intro k
  unfold compactOldUnits
  cases he : compactAnchors.find? (fun r=>decide (k≤r.1)) with
  | none =>
    simp only [Nat.cast_zero,zero_div]
    exact gramOldMoment_nonneg ρ k
  | some p =>
    have hm := List.mem_of_find?_eq_some he
    have hK : k≤p.1 := of_decide_eq_true
      (List.find?_some (p:=fun r : ℕ×ℕ => decide (k≤r.1)) he)
    exact (h p hm).trans (gramOldMoment_antitone ρ hK)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compact_actual_baseline :
    roundedBaseline compactOldUnits = 2194760756427220428647584580629658046 := by
  decide +kernel

#print axioms compactOldUnits_from_anchors
#print axioms compact_actual_baseline
end Response.SATSign.DotMoment
