module

public import ERPriceCancel
@[expose] public section

/-! Only the old star and the new edge need support estimates. -/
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

include hr sym

theorem reading_upper {δ : ℝ} (pos : 0 < δ) (one : δ ≤ 1) {M : ℕ}
    (stars : ∀ j, small K (leafPacket π rev j) M)
    (edge : small L (edgePacket rev (marginal hd π)) M) :
    reading hd π rev K ≤ reading hd π rev L +
      4*(1+|Real.log δ|)*avg (marginal hd π) (K.gap L) + 3*M*δ := by
  let c := 1+|Real.log δ|
  have star := Probe.mono (tag hd l) (f:=fun j =>
      (2/((j.val:ℝ)+1)) * hidden K (leafPacket π rev j))
    (g:=fun j => (2/((j.val:ℝ)+1)) * hidden L (leafPacket π rev j) +
      c * ((2/((j.val:ℝ)+1)) * avg (π j)
        (fun w => ∑ i, K.gap L ((leafPacket π rev j).request w i))) + 2*M*δ)
    (fun j => by
      have u := hidden_gap K L _ pos one (stars j)
      have hdg : 2/((j.val:ℝ)+1) ≤ 2 := div_le_self (by norm_num) (by simp)
      have e := mul_le_mul_of_nonneg_right hdg (show 0 ≤ (M:ℝ)*δ by positivity)
      change hidden K _ ≤ hidden L _ + c * avg (π j) _ + _ at u
      linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ 2/((j.val:ℝ)+1) by positivity),e])
  rw [Probe.add,Probe.add,Probe.scale,leaf_request hd π rev hr sym,avg_const] at star
  have se := hidden_gap L K _ pos one edge
  have eq : L.gap K = K.gap L := by
    funext a
    unfold Reader.gap
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ => abs_sub_comm _ _)
  rw [eq] at se
  change hidden L _ ≤ hidden K _ + c * avg (marginal hd π) _ + _ at se
  rw [edge_request hd π rev hr sym] at se
  have diff := reading_diff hd π rev hr sym K L
  unfold concealed at diff
  unfold c at star se
  linarith only [diff,star,se]

#print axioms reading_upper
end Response.ERLower.Macro
