module

public import ERHistorySupport
public import ERReverseDensity
@[expose] public section

/-! Replacing the report of each physical symbol by that of a
representative with the same outgoing history. The bound is uniform
in the number of bare histories. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

abbrev portLaw := marginal hd (actual hd hk H)

theorem portLaw_positive (a : Letters hd hk H) : 0 < (portLaw hd hk H).w a :=
  Stock.positive hd _ a

variable {Γ : Channel (Letters hd hk H)}

def reference (cal : Calibrated Γ (portLaw hd hk H)) :=
  Reader.original cal (portLaw_positive hd hk H)

theorem replace_price (hs : Stationary hk H.ν H.U hd H.build)
    (cal : Calibrated Γ (portLaw hd hk H))
    (reveal : Reveals Γ (fun a => a.val.1.1))
    (r : Letters hd hk H → Letters hd hk H) (keep : ∀ a, (r a).val.1.1 = a.val.1.1)
    {δ : ℝ} (pos : 0 < δ) (one : δ ≤ 1) :
    reportScore (actual hd hk H) (reflectTag hd hk H) (tag hd l) (portLaw hd hk H) Γ ≤
      reading hd (actual hd hk H) (reflectTag hd hk H) ((reference hd hk H cal).remap r) +
      4*(1+|Real.log δ|)*avg (portLaw hd hk H)
        (fun a => variation Γ (portLaw hd hk H) a (r a)) + 3*↑((k+1)^(l+2) : ℕ)*δ := by
  have inv : Function.Involutive (reflectTag hd hk H) :=
    Stock.involutive hd _ Prod.swap Prod.swap_swap
  have sym := Stock.symmetric hd _ Prod.swap (symmetric hk H.ν H.U hd H.build hs)
  have read := knows_original cal (portLaw_positive hd hk H) reveal
  have remap := Reader.knows_remap (reference hd hk H cal) r keep read
  rw [← reading_original hd _ _ cal (portLaw_positive hd hk H)]
  exact reading_upper hd _ _ inv sym _ _ pos one (leaf_small hd hk H hs _ read)
    (edge_small hd hk H hs _ remap)

#print axioms replace_price
end Response.ERLower.WordKernel
