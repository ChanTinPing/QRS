module

public import ERPricePalm
public import ERPosteriorGap
@[expose] public section

/-! Comparing two observation rules without estimating the absolute
entropy of their common bare histories. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology


open ReportFixed Information

variable {d : ℝ} {k l : ℕ} {A : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k) (rev : A → A)
    (hr : Function.Involutive rev) (sym : ∀ a, supply hd π (rev a) = supply hd π a)

variable {Γ : Channel A} (K L : Reader Γ)

def reading :=
  avg (tag hd l) (fun j => (2/((j.val:ℝ)+1)) * bill K (leafPacket π rev j)) -
    bill K (edgePacket rev (marginal hd π))

theorem reading_original (cal : Calibrated Γ (marginal hd π))
    (pos : ∀ a, 0 < (marginal hd π).w a) :
    reading hd π rev (Reader.original cal pos) = reportScore π rev (tag hd l) (marginal hd π) Γ := by
  simp only [reading,original_bill,reportScore,degreePrice,SATGraph.avg_sub,avg_const]

def concealed :=
  avg (tag hd l) (fun j => (2/((j.val:ℝ)+1)) * hidden K (leafPacket π rev j)) -
    hidden K (edgePacket rev (marginal hd π))

include hr sym

theorem reading_split :
    reading hd π rev K = concealed hd π rev K +
      avg (tag hd l) (fun j => (2/((j.val:ℝ)+1)) * ∑ w, cash ((π j).w w)) -
      ∑ a, cash ((marginal hd π).w a) := by
  have star := leaf_request hd π rev hr sym K.info
  have edge := edge_request hd π rev hr sym K.info
  simp only [reading,concealed,bill_split,mul_add,Probe.add]
  simp only [leafPacket,edgePacket] at star edge ⊢
  rw [star,edge]
  ring

theorem reading_diff :
    reading hd π rev K - reading hd π rev L =
      concealed hd π rev K - concealed hd π rev L := by
  rw [reading_split hd π rev hr sym,reading_split hd π rev hr sym]
  ring

#print axioms reading_diff
end Response.ERLower.Macro
