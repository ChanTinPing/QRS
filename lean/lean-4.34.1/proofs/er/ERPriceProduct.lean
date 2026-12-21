module

public import ERReportWindow
public import Response.SATGraph.Smoothed
@[expose] public section

/-! Product additivity of normalized report prices, including zero
densities. -/
noncomputable section
namespace Response.ERLower.ReportFixed
open Filter Finset Response.ER Response.ER.Probe Response.SATGraph
open scoped Classical Topology

theorem cash_mul (x y : ℝ) : cash (x*y) = cash x*y+x*cash y := by
  by_cases hx : x = 0
  · simp [hx,cash]
  by_cases hy : y = 0
  · simp [hy,cash]
  unfold cash
  rw [Real.log_mul hx hy]
  ring

theorem cash_power {X : Type} [Fintype X] (q : Probe.Law X) (f : X → ℝ)
    (norm : avg q f = 1) (n : ℕ) :
    avg (iid q (Fin n)) (fun v => cash (∏ i, f (v i))) = n * avg q (fun x => cash (f x)) := by
  induction n with
  | zero => simp [avg,cash]
  | succ n ih =>
    have prod : avg (iid q (Fin n)) (fun v => ∏ i, f (v i)) = 1 := by
      simpa only [norm,prod_const_one] using avg_prod_iid q (fun _ : Fin n => f)
    have one (x : X) : avg (iid q (Fin n)) (fun v => cash (f x*(∏ i, f (v i)))) =
        cash (f x) + f x*(n * avg q (fun y => cash (f y))) := by
      simp only [cash_mul,Probe.add,Probe.scale,prod,ih,mul_one]
    rw [iid_cons]
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,one,Probe.add]
    have right (a : ℝ) : avg q (fun x => f x * a) = a := by
      simp_rw [mul_comm _ a]
      rw [Probe.scale,norm,mul_one]
    rw [right,Nat.cast_succ]
    ring

variable {A I U : Type} [Fintype A] [Fintype I] [Fintype U] [Nonempty I] {h : ℕ}
    (b : Packet A U h) {p : Probe.Law A} (C : Centered (uniform I) p)

theorem density_one (pos : ∀ a, 0 < p.w a) :
    avg (uniform (Fin h → I)) (b.density p.w (fun i => (C.row i).w)) = 1 := by
  rw [uniform_iid]
  unfold Packet.density
  rw [Probe.swap]
  refine Eq.trans ?_ (avg_const b.law 1)
  apply congrArg (avg b.law)
  funext u
  unfold monoTest
  rw [Probe.scale,avg_prod_iid (uniform I)
    (fun j i => (C.row i).w (b.request u j))]
  simp only [C.cal,normalizer]
  exact inv_mul_cancel₀ (prod_pos (fun _ _ => pos _)).ne'

#print axioms cash_power
#print axioms density_one
end Response.ERLower.ReportFixed
