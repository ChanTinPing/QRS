module

public import CriticalQueryHostConnectorPerron
@[expose] public section

/-! An interleaved collection of fixed-length physical connectors:
initializing a connector when its parent becomes known costs nothing;
running it pays its endpoint factor. This bridge keeps the proof valid
when the starting labels are chosen by the evolving exploration. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {X I V : Type*} [Fintype X] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

inductive ConnectorState (V : Type*) where
  | waiting
  | failed
  | active (remaining : ℕ) (position : V)

def connectorStateValue (P : V→FiniteLaw V) (z : V) (γ κ : ℝ) : ConnectorState V→ℝ
  | .waiting => 1
  | .failed => 0
  | .active j v => connectorPotential P z γ κ j v

theorem connector_state_value_nonneg (P : V→FiniteLaw V) (z : V)
    (γ κ : ℝ) (hγ : 0≤γ) (hκ : 0<κ) (s : ConnectorState V) :
    0≤connectorStateValue P z γ κ s := by
  cases s with
  | waiting => exact zero_le_one
  | failed => exact le_rfl
  | active j v =>
    exact div_nonneg (mul_nonneg (pow_nonneg hγ _) (targetReach_nonnegative P z j v)) hκ.le

theorem interleaved_connector_terminal_probability
    (K : List X→FiniteLaw X) (P : V→FiniteLaw V)
    (st : List X→I→ConnectorState V) (which : List X→I)
    (z : I→V) (γ κ : I→ℝ)
    (hγ : ∀ i,0≤γ i) (hκ : ∀ i,0<κ i)
    (hKeep : ∀ t x i,i≠which t→
      connectorStateValue P (z i) (γ i) (κ i) (st (x::t) i)≤
      connectorStateValue P (z i) (γ i) (κ i) (st t i))
    (hAdvance : ∀ t,let i := which t
      pathMean (K t) (fun x=>connectorStateValue P (z i) (γ i) (κ i) (st (x::t) i))≤
      connectorStateValue P (z i) (γ i) (κ i) (st t i))
    (n : ℕ) (h : List X) (hInit : ∀ i,st h i=.waiting) :
    probability (pathLaw K h n) (fun w=>∀ i,st (finalHistory n h w) i=.active 0 (z i))≤
      ∏ i,κ i := by
  classical
  let F := fun t i=>connectorStateValue P (z i) (γ i) (κ i) (st t i)
  have hNon (t : List X) (i : I) : 0≤F t i := connector_state_value_nonneg _ _ _ _ (hγ i) (hκ i) _
  have hC : 0≤∏ i,κ i := prod_nonneg (fun i _=>(hκ i).le)
  have H := interleaved_stencil_product K F which hNon hKeep hAdvance n h
  have hFinal : pathMean (pathLaw K h n) (fun w=>∏ i,F (finalHistory n h w) i)≤1 := by
    exact H.trans_eq (by simp [F,hInit,connectorStateValue])
  have hPoint (w : Path X n) :
      (if ∀ i,st (finalHistory n h w) i=.active 0 (z i) then (1:ℝ) else 0)≤
        (∏ i,κ i)*(∏ i,F (finalHistory n h w) i) := by
    by_cases ht : ∀ i,st (finalHistory n h w) i=.active 0 (z i)
    · rw [ite_eq_left ht,←prod_mul_distrib]
      have he (i : I) : κ i*F (finalHistory n h w) i=1 := by
        simp only [F,ht i,connectorStateValue,connector_terminal,ite_true]
        field_simp [(hκ i).ne']
      simp_rw [he]
      simp
    · rw [ite_eq_right ht]
      exact mul_nonneg hC (prod_nonneg (fun i _=>hNon _ i))
  calc
    _ ≤ (∏ i,κ i)*pathMean (pathLaw K h n) (fun w=>∏ i,F (finalHistory n h w) i) := by
      unfold probability pathMean
      rw [mul_sum]
      apply sum_le_sum
      intro w _
      rw [mul_left_comm]
      by_cases ht : ∀ i,st (finalHistory n h w) i=.active 0 (z i)
      · rw [ite_eq_left ht]
        have h' := hPoint w
        rw [ite_eq_left ht] at h'
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left h' ((pathLaw K h n).nonneg w)
      · rw [ite_eq_right ht]
        exact mul_nonneg ((pathLaw K h n).nonneg w)
          (mul_nonneg hC (prod_nonneg (fun i _=>hNon _ i)))
    _≤_ := (mul_le_mul_of_nonneg_left hFinal hC).trans_eq (mul_one _)

#print axioms interleaved_connector_terminal_probability
end
end JSP960.CriticalQuery.Predictable

