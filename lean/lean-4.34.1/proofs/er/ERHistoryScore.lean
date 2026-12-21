module

public import ERHistoryPairLoss
@[expose] public section

/-! Cancel the bare history contribution in the physical price,
leaving an experiment with conditionally independent input scalars. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {n : ℕ}

variable (t : Half H.J k → Letters hd hk H)
    {Γ : Channel (Letters hd hk H)} (K : Reader Γ)
    (hs : Stationary hk H.ν H.U hd H.build)

def scalarStar (j : Z l) := raw H.ν H.U (fun i (u : Inputs (j.val+1)) =>
  Information.bill K (Information.observe (direct hd hk H t i) (conditional hk u)))

def scalarEdge := avg (barePair H) (fun i =>
  ∫ z, fullEdge hd hk H t K i z ∂scalarPair H i)

def experimentScore :=
  avg (tag hd l) (fun j => (2/((j.val:ℝ)+1)) * scalarStar hd hk H t K j) -
    scalarEdge hd hk H t K

variable (keep : ∀ a : Letters hd hk H, (t a.val.1).val.1 = a.val.1)

include hs keep in
theorem reading_scalar (know : K.knows (fun a => a.val.1.1)) :
    reading hd (actual hd hk H) (reflectTag hd hk H) (halfReader hd hk H t K) ≤
      experimentScore hd hk H t K + entropyLoss hk H := by
  let c (j : Z l) := 2 / ((j.val:ℝ)+1)
  have leaf (j : Z l) :
      c j * Information.bill (halfReader hd hk H t K)
        (leafPacket (actual hd hk H) (reflectTag hd hk H) j) ≤
      2 * priorCost H.ν + c j * scalarStar hd hk H t K j := by
    refine (mul_le_mul_of_nonneg_left (leaf_upper hd hk H t K hs keep know j)
      (show 0 ≤ c j by unfold c; positivity)).trans_eq ?_
    rw [mul_add,bare_cost,Nat.cast_add,Nat.cast_one]
    congr 1
    unfold c
    field_simp
  have cmp := Probe.mono (tag hd l) leaf
  rw [Probe.add,avg_const] at cmp
  unfold c at cmp
  unfold reading experimentScore scalarEdge entropyLoss
  have edge := edge_lower hd hk H t K hs
  unfold portLaw at edge
  linarith only [cmp,edge]

include hs keep in
theorem report_scalar (cal : Calibrated Γ (portLaw hd hk H))
    (reveal : Reveals Γ (fun a => a.val.1.1))
    {δ : ℝ} (pos : 0 < δ) (one : δ ≤ 1) :
    reportScore (actual hd hk H) (reflectTag hd hk H) (tag hd l) (portLaw hd hk H) Γ ≤
      experimentScore hd hk H t (reference hd hk H cal) + entropyLoss hk H +
      4*(1+|Real.log δ|)*avg (portLaw hd hk H)
        (fun a => variation Γ (portLaw hd hk H) a (t a.val.1)) + 3*↑((k+1)^(l+2) : ℕ)*δ :=
  (replace_price hd hk H hs cal reveal (fun a => t a.val.1)
    (fun a => congrArg Prod.fst (keep a)) pos one).trans
    (add_le_add_left (add_le_add_left (reading_scalar hd hk H t _ hs keep
      (knows_original cal (portLaw_positive hd hk H) reveal)) _) _)

#print axioms report_scalar
end Response.ERLower.WordKernel
