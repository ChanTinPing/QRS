module

public import ERPriceScore
public import ERHistoryTransfer
public import ERPosteriorPrice
@[expose] public section

/-! Every single-slot contribution cancels, even when the observation
rule need not produce calibrated posteriors. -/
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

include hr sym

theorem avg_invol (f : A → ℝ) :
    avg (marginal hd π) (fun a => f (rev a)) = avg (marginal hd π) f := by
  unfold avg
  rw [← Equiv.sum_comp (hr.toPerm rev) (fun a => (marginal hd π).w a * f a)]
  simp [Function.Involutive.toPerm,marginal,sym]

theorem leaf_request (f : A → ℝ) :
    avg (tag hd l) (fun j => (2/((j.val:ℝ)+1)) *
      avg (π j) (fun w => ∑ i, f ((leafPacket π rev j).request w i))) =
      2 * avg (marginal hd π) f := by
  rw [← avg_invol hd π rev hr sym f,WordKernel.marginal_avg,← Probe.scale]
  apply congrArg (avg _)
  funext j
  rw [← Probe.scale,← Probe.scale]
  apply congrArg (avg _)
  funext w
  simp only [leafPacket]
  ring

theorem edge_request (f : A → ℝ) :
    avg (marginal hd π) (fun a => ∑ i, f ((edgePacket rev (marginal hd π)).request a i)) =
      2 * avg (marginal hd π) f := by
  have eq (a : A) : (∑ i, f ((edgePacket rev (marginal hd π)).request a i)) =
      f a + f (rev a) := by
    unfold edgePacket
    rw [← finTwoEquiv.symm.sum_comp,Fintype.sum_bool]
    simp [hr a,add_comm]
  simp_rw [eq]
  rw [Probe.add,avg_invol hd π rev hr sym,two_mul]

#print axioms leaf_request
#print axioms edge_request
end Response.ERLower.Macro
