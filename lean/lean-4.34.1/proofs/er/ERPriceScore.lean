module

public import ERPricePackets
public import ERReportHistory
@[expose] public section

/-! The public degree is weighted by the number of stars it carries.
A single edge is the reference per repair request. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

open ReportFixed

variable {A I : Type} [Fintype A] {k l : ℕ} (π : Stars l A k) (rev : A → A)

def degreePrice (p : Probe.Law A) (j : Z l) (Γ : Channel A) :=
  (2/((j.val:ℝ)+1))*packetPrice (leafPacket π rev j) p.w Γ -
    packetPrice (edgePacket rev p) p.w Γ

def reportScore (q : Probe.Law (Z l)) (p : Probe.Law A) (Γ : Channel A) :=
  avg q (fun j => degreePrice π rev p j Γ)

theorem score_continuous (q : Probe.Law (Z l)) (p : Probe.Law A) :
    Continuous (reportScore π rev q p) := by
  unfold reportScore avg degreePrice
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul
    ((continuous_const.mul (packetPrice_continuous _ _)).sub (packetPrice_continuous _ _))

variable [Fintype I] [Nonempty I] {p : Probe.Law A} (C : Centered (uniform I) p)

theorem price_at_center (pos : ∀ a, 0 < p.w a) (j : Z l) :
    packetPrice (macroPacket π rev j) p.w (centeredChannel C) -
      packetPrice (patchPacket rev p l) p.w (centeredChannel C) =
      B l * degreePrice π rev p j (centeredChannel C) := by
  have he : (count j:ℝ) = B l * (2 / ((j.val:ℝ)+1)) := by
    rw [← mul_div_assoc,eq_div_iff (by positivity),mul_comm (B l:ℝ)]
    exact_mod_cast count_mul j
  unfold degreePrice
  simp only [packetPrice_centered,macro_cost π rev C pos,patch_cost rev C pos,he]
  ring

#print axioms price_at_center
end Response.ERLower.Macro
