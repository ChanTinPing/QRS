module

public import ERResidualBoth
public import ERReportBufferPrice
@[expose] public section

/-! Bundle a fixed socket read and its multiplier as one bounded
continuous function of the original empirical channel. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (π : Stars l A k) (rev : A → A)
    (a : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ)

def socketPrice (t : FactoryPort l) : (Channel A) →ᵇ ℝ := by
  apply BoundedContinuousFunction.mkOfCompact
  exact ⟨fun Γ => (∫ y, massTest (macroRaw hd π rev t) (clippedMonomial a) y
    ∂(ProbabilityMeasure.pi (fun _ : OtherPorts t.2 => Γ))) * g Γ,
    (independent_massTest_continuous (macroRaw hd π rev t) (macroRaw hd π rev t).continuous
      (clippedMonomial a)).mul g.continuous⟩

theorem socket_price_sum (Γ : Channel A) :
    updatedTest (socketWeight hd) (macroRaw hd π rev) Γ (clippedMonomial a) * g Γ =
      ∑ t, socketWeight hd t * socketPrice hd π rev a g t Γ := by
  rw [updatedTest,sum_mul]
  apply sum_congr rfl
  intro t _
  rw [mul_assoc]
  rfl

def socketCap := ∑ t, ‖socketPrice hd π rev a g t‖

theorem socket_cap_nonneg : 0 ≤ socketCap hd π rev a g :=
  sum_nonneg (fun _ _ => norm_nonneg _)

theorem socket_bounded (t : FactoryPort l) (Γ : Channel A) :
    |socketPrice hd π rev a g t Γ| ≤ socketCap hd π rev a g := by
  rw [← Real.norm_eq_abs]
  exact ((socketPrice hd π rev a g t).norm_coe_le_norm Γ).trans
    (single_le_sum (f := fun u => ‖socketPrice hd π rev a g u‖) (fun _ _ => norm_nonneg _)
      (mem_univ t))

def socketAt {n : ℕ} (s : Slots (n*B l)) (y : Fin n → Z l) : FactoryPort l :=
  let q := (publicSlotEquiv l n).symm s
  ⟨y q.1,(positions (y q.1) q.2).2⟩

#print axioms socket_price_sum
#print axioms socket_bounded
end Response.ERLower.Macro
