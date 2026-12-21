module

public import Response.SATModel.CertifiedTable
public import Response.SATModel.Quotation
public import Response.SATModel.UniformArm
@[expose] public section

/-!
# Fully certified real-axis selection for the ordinary random 3-SAT model

The exact two signed sums below close the last numerical inputs. The upper
tail theorem has no variational, dynamical, or numerical assumptions. The
joint two-sided statement leaves only the independent lower-side argument.
-/
noncomputable section
namespace Response.SATModel.Field
namespace Mesh
open Real Finset Pack
open scoped RealInnerProductSpace

theorem receipt (b : Bool) :
    let v := lowerArm - (if b then spectrum surrogate else 0)
    |(paidTotal b:ℝ)/quoteUnit - ⟪v,v⟫| ≤ 1/10^30 := by
  have hw := variation_ok b
  have he := (abs_sub_le _ (bill (realMass (balance b)) 861 approxCharge) _).trans
    (add_le_add (rounded b hw) (trunc_bill _ hw))
  rw [true_bill,value_vector] at he
  exact he.trans (by norm_num)

theorem verified_price : FinitePrice := by
  have hh := receipt false
  simp only [Bool.false_eq_true,ite_false,sub_zero] at hh
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  exact ⟨by linarith only [hu,self_value.1],by linarith only [hl,self_value.2]⟩

theorem verified_gap : FiniteGap := by
  have hh := receipt true
  simp only [ite_true] at hh
  unfold FiniteGap
  linarith only [(abs_le.mp hh).1,pair_value]

theorem verified_accurate : Accurate := bridge_gap verified_gap
theorem verified_grid : GridCertificate adjusted := paired_grid verified_price verified_gap

#print axioms verified_grid
#print axioms verified_accurate
end Mesh

open Real Filter Set Upper
open scoped Topology

theorem verified_zero :
    ∃ a ∈ Ioo lower upper, ∃ P ∈ Box, ZeroAt a P :=
  chosen_zero Mesh.verified_grid

theorem verified_unique {d e : ℝ} {P Q : ER.Law} (hd : d ∈ Rates) (he : e ∈ Rates)
    (hp : P ∈ Box) (hq : Q ∈ Box) (hx : SAT.scalar d P = P) (hy : SAT.scalar e Q = Q)
    (hz : score d P = score e Q) : d = e ∧ P = Q :=
  stationary_unique Mesh.verified_grid hd he hp hq hx hy hz

theorem verified_upper :
    ∃ b ∈ Ioo lower upper, ∃ P ∈ Box, ZeroAt b P ∧
      ∀ a : ℝ, b < a → ∀ m : ℕ → ℕ,
        Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 a) →
          ∃ r k : ℝ, 0 < r ∧ 0 < k ∧ ∀ᶠ n in atTop,
            scarce n (m n) r ≤ exp (-k*n) ∧
            ∀ u, properScarce u n (m n) r ≤ exp (-k*n + 8*(a+1)) :=
  true_upper Mesh.verified_grid

theorem verified_sides
    (hz : ∀ b ∈ Ioo lower upper, ∀ P ∈ Box,
      ZeroAt b P → Tendsto (fun n => Response.SATModel.energy n b) atTop (𝓝 0)) :
    ∃ b ∈ Ioo lower upper, ∃ P ∈ Box, ZeroAt b P ∧
      ∀ a : ℝ, 0 ≤ a → ∀ m : ℕ → ℕ, Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 a) →
      (a < b → Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 1) ∧
        ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 1)) ∧
      (b < a → Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 0) ∧
        ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 0)) :=
  true_sides Mesh.verified_grid hz

#print axioms verified_zero
#print axioms verified_unique
#print axioms verified_upper
#print axioms verified_sides
end Response.SATModel.Field
