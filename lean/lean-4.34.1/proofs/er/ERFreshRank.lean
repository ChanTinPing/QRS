module

public import ERAnonymize
public import ERFreshSwitch
public import ERNoiseLimit
@[expose] public section

/-! All old pin requests may be replaced by all-slot pin requests
before comparing request histograms. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l i n m t : ℕ} {A : Type} [Fintype A]
    {hd : 0 < d} {π : Stars l A k} {rev : A → A}

variable [Nonempty A] [Nonempty (Slots (n*B l))] [Nonempty (Slots ((n+1)*B l))]

theorem replace_pins (hd : 0 < d) (π : Stars l A k) (hv : Function.Involutive rev)
    (m : ℕ) {c : ℝ} (hc : 0 ≤ c) {F : FullLog l A (n+1) t → ℝ} (hf : IsShort fullCode c F) :
    roles hv hd π m F ≤
      avg (inventory hd π (n+1)) (fun x => avg (uniform (Fin (n+1))) (fun j =>
        avg (iid (marginal hd π) (Fin m)) (fun r =>
          orderRead hv (labels x) (Sum.elim r (starTags (x j).2)) (publicRead F x)))) +
      pinFee l n t c := by
  have cmp (x : Input l A k (n+1)) (j : Fin (n+1)) :=
    Probe.mono (iid (marginal hd π) (Fin m)) (switch_role hv hc hf x j)
  have both := Probe.mono (inventory hd π (n+1)) (fun x =>
    Probe.mono (uniform (Fin (n+1))) (cmp x))
  simp only [Probe.add,avg_const] at both
  exact both

end Response.ERLower.Macro
