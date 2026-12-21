module

public import SATEnergyPhysicalCharges
public import SATReverseTrialPrice
public import SATReverseFlagDomination
@[expose] public section

/-! Transport the two socket charges across a genuine selected edge.
This uses only the public labels, not any posterior-independent
representation of the hidden parts. -/
noncomputable section
open scoped Classical Topology ENNReal
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER
variable {d : ℕ} {Γ : SignedReports d} {K : Arms d} {ν κ : SAT.ChannelLaw}
set_option maxHeartbeats 780000

def flow (Γ : SignedReports d) (A : VPost K ν) (B : CPost K κ) (s : Bool) (z : Flag) :=
  unitCost Γ s (cutFlag d z) - flagBit A B s z + tagLog s (cutFlag d z)
def leak (h : CountableFixed d Γ) (K : Arms d) (s : Bool) (z : Flag) :=
  legGap h K.read s (cutFlag d z)
def flux (Γ : SignedReports d) (A : VPost K ν) (B : CPost K κ) (s : Bool) :=
  ∫ z,flow Γ A B s z ∂edgeFlags

theorem flow_meas (Γ : SignedReports d) (A : VPost K ν) (B : CPost K κ) (s : Bool) :
    Measurable (flow Γ A B s) :=
  (((measurable_of_countable (unitCost Γ s)).comp (cut_meas d)).sub (flagBit_meas A B s)).add
    ((measurable_of_countable (tagLog (d:=d) s)).comp (cut_meas d))
theorem flow_int (h : CountableFixed d Γ) (A : VPost K ν) (B : CPost K κ) (s : Bool) :
    Integrable (flow Γ A B s) edgeFlags :=
  (((cut_preserves d).integrable_comp_of_integrable (paid_unit h s)).sub
     (flagBit_int A B s)).add ((cut_preserves d).integrable_comp_of_integrable (paid_tag d s))

theorem leak_meas (h : CountableFixed d Γ) (K : Arms d) (s : Bool) :
    Measurable (leak h K s) := (measurable_of_countable (legGap h K.read s)).comp (cut_meas d)
theorem leak_int (h : CountableFixed d Γ) (K : Arms d) (s : Bool) :
    Integrable (leak h K s) edgeFlags :=
  (cut_preserves d).integrable_comp_of_integrable (paid_gap h K.read s)
theorem leak_total (h : CountableFixed d Γ) (K : Arms d) (s : Bool) :
    (∫ z,leak h K s z ∂edgeFlags) = reportError h K.read s := by
  change _ = ∫ j,legGap h K.read s j ∂signedActualEdgeLaw d
  rw [←(cut_preserves d).map_eq, integral_map (cut_meas d).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rfl

def edgeBill (Γ : SignedReports d) (z : Flag) :=
  edgePrice Γ (cutFlag d z) + hiddenPrice (cutFlag d z)

theorem edge_bill (h : CountableFixed d Γ) :
    Integrable (flagExpect (edgeBill Γ)) bareMarkLaw ∧
      (∫ x,flagExpect (edgeBill Γ) x ∂bareMarkLaw) = pairCharge Γ + hiddenAverage d := by
  have hg : Integrable (edgeBill Γ) edgeFlags :=
    (cut_preserves d).integrable_comp_of_integrable ((paid_pair h).1.add (paid_hidden d))
  have hm : Measurable (edgeBill Γ) := (measurable_of_countable
      (fun j => edgePrice Γ j + hiddenPrice j)).comp (cut_meas d)
  obtain ⟨hi,he⟩ := flag_average hm hg
  refine ⟨hi,he.symm.trans ?_⟩
  rw [←(paid_pair h).2, hiddenAverage, ←integral_add (paid_pair h).1 (paid_hidden d),
      ←(cut_preserves d).map_eq, integral_map (cut_meas d).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rfl

theorem edge_coin_eq (Γ : SignedReports d) (A : VPost K ν) (B : CPost K κ)
    (x : Point) (hx : edgeGood A B x) (i : Bool × Bool) :
    coin Γ edgeSide (edgeTrial A B x hx) (dup d (edgeLetter d x i)) (edgeBits i) =
      flow Γ A B true (attachBits x i) + flow Γ A B false (attachBits x i) := by
  unfold coin singleDifference wholeCost Trial.cost flow
  simp only [Fin.sum_univ_two]
  change (unitCost Γ true (edgeLetter d x i) + unitCost Γ false (edgeLetter d x i)) -
    (flagBit A B true (attachBits x i) + flagBit A B false (attachBits x i)) +
    (tagLog true (edgeLetter d x i) + tagLog false (edgeLetter d x i)) =
      (unitCost Γ true (edgeLetter d x i) - flagBit A B true (attachBits x i) +
        tagLog true (edgeLetter d x i)) +
      (unitCost Γ false (edgeLetter d x i) - flagBit A B false (attachBits x i) +
        tagLog false (edgeLetter d x i))
  ring

theorem pair_pointwise (h : CountableFixed d Γ) (A : VPost K ν) (B : CPost K κ)
    {ε C : ℝ} (hm : Modulus (Bool × Bool) ε C) :
    ∀ᵐ x ∂bareMarkLaw,flagExpect (fun z => flow Γ A B true z + flow Γ A B false z) x +
      edgeTrialPrice A B x + hrow (socketMass x.1) ≤ flagExpect (edgeBill Γ) x +
        (ε + C * flagExpect (fun z => leak h K true z + leak h K false z) x) := by
  have ha : ∀ᵐ x ∂bareMarkLaw, edgeGood A B x := ae_good A B
  filter_upwards [ha,valid_flag d] with x hx hj
  have he := edge_matches A B x hx
  have hi : Function.Injective (edgeLetter d x) := fun i j h' =>
    congrArg (fun z : L d => z.2.2) h'
  have hh := compare_edge h _ hi hj he
  simp_rw [edge_coin_eq,←edgeTrialPrice_actual] at hh
  refine hh.trans (add_le_add_right ?_ _)
  have hb := hm h K.read edgeSide (fun i => dup d (edgeLetter d x i)) (socketMass x.1)
    he.nn he.one
  unfold gap pathError at hb
  simp only [Fin.sum_univ_two] at hb
  exact hb

#print axioms pair_pointwise
#print axioms edge_bill
end Response.SATModel.ReverseReport.Cavity
