module

public import CriticalQueryInterleavedStencilPotential
public import CriticalQueryPhysicalOrderedDraw
public import CriticalQueryProtectedChildStep
@[expose] public section

/-! A physical child draw from a depleted neighbor set has a
multiplicative transition cost. Finite fixed-length mixing connectors
can therefore be interleaved with other revealed coordinates using
the existing positive-product principle. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def targetReach (P : V→FiniteLaw V) (z : V) : ℕ→V→ℝ
  | 0,x => if x=z then 1 else 0
  | s+1,x => pathMean (P x) (targetReach P z s)

theorem targetReach_nonnegative (P : V→FiniteLaw V) (z : V) (s : ℕ) (x : V) :
    0≤targetReach P z s x := by
  induction s generalizing x with
  | zero => simp only [targetReach]; split <;> positivity
  | succ s ih => exact sum_nonneg (fun y _=>mul_nonneg ((P x).nonneg y) (ih y))

def connectorPotential (P : V→FiniteLaw V) (z : V) (γ κ : ℝ) (s : ℕ) (x : V) : ℝ :=
  (γ^s*targetReach P z s x)/κ

theorem connector_potential_one_step (P : V→FiniteLaw V) (A : FiniteLaw V)
    (z x : V) (γ κ : ℝ) (hγ : 0≤γ) (hκ : 0<κ) (s : ℕ)
    (hDom : ∀ y,A.mass y≤γ*(P x).mass y) :
    pathMean A (connectorPotential P z γ κ s)≤connectorPotential P z γ κ (s+1) x := by
  unfold pathMean connectorPotential
  have hA (y : V) : 0≤γ^s*targetReach P z s y/κ :=
    div_nonneg (mul_nonneg (pow_nonneg hγ _) (targetReach_nonnegative P z s y)) hκ.le
  apply (sum_le_sum (fun y _=>mul_le_mul_of_nonneg_right (hDom y) (hA y))).trans_eq
  calc
    _=∑ y, (γ^(s+1)/κ)*((P x).mass y*targetReach P z s y) :=
      sum_congr rfl (fun y _=>by rw [pow_succ]; ring)
    _=_ := by
      rw [←mul_sum]
      change γ^(s+1)/κ*targetReach P z (s+1) x = γ^(s+1)*targetReach P z (s+1) x/κ
      ring

theorem connector_initial_le_one (P : V→FiniteLaw V) (z x : V)
    (γ κ : ℝ) (hκ : 0<κ) (s : ℕ)
    (hmix : γ^s*targetReach P z s x≤κ) :
    connectorPotential P z γ κ s x≤1 :=
  (div_le_one hκ).mpr hmix

theorem connector_terminal (P : V→FiniteLaw V) (z x : V) (γ κ : ℝ) :
    connectorPotential P z γ κ 0 x=(if x=z then 1/κ else 0) := by
  simp only [connectorPotential,targetReach,pow_zero,one_mul]
  split <;> simp

theorem uniform_subset_relative_to_full (F B : Finset V) (hFB : F⊆B)
    (hF : F.Nonempty) (hB : B.Nonempty) (γ : ℝ) (hγ : 0≤γ)
    (hRatio : (B.card:ℝ)/(F.card:ℝ)≤γ) (y : V) :
    (uniformRootLaw F hF).mass y≤γ*(uniformRootLaw B hB).mass y := by
  change (if y∈F then 1/(F.card:ℝ) else 0)≤γ*(if y∈B then 1/(B.card:ℝ) else 0)
  by_cases hy : y∈F
  · have hCard : (0:ℝ)<B.card := by exact_mod_cast card_pos.mpr hB
    rw [ite_eq_left hy,ite_eq_left (hFB hy)]
    apply (mul_le_mul_iff_left₀ hCard).mp
    have hE : γ*(1/(B.card:ℝ))*(B.card:ℝ)=γ := by field_simp
    rw [hE]
    convert hRatio using 1
    ring
  · rw [ite_eq_right hy]
    apply mul_nonneg hγ
    split <;> positivity

#print axioms connector_potential_one_step
#print axioms uniform_subset_relative_to_full
end
end JSP960.CriticalQuery.Predictable

