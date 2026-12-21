module

public import ERLikelihood
@[expose] public section

/-! Changing individual conditionally independent observation rules
costs at most the sum of their individual L1 distances. -/
noncomputable section
namespace Response.ERLower.Information
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph ReportFixed
open scoped Classical Topology

variable {A : Type} [Fintype A] {Γ : Channel A} {h : ℕ}

local instance : IsProbabilityMeasure Γ.val := Γ.property

variable (K L : Reader Γ) (w : Fin h → A)

def Reader.gap (a : A) :=
  ∫ q, |K.read a q - L.read a q| ∂Γ.val

def Reader.change (i j : Fin h) (x : Posterior A) :=
  if j < i then K.read (w j) x else if j=i then
    K.read (w j) x - L.read (w j) x else L.read (w j) x

theorem Reader.likelihood_gap :
    (∫ q, |K.likelihood w q - L.likelihood w q| ∂Draw Γ h) ≤
      ∑ i, K.gap L (w i) := by
  let g (i : Fin h) (q : Fin h → Posterior A) := ∏ j, |K.change L w i j (q j)|
  have gi (i) : Integrable (g i) (Draw Γ h) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    apply continuous_finsetProd
    intro j _
    apply Continuous.abs
    unfold Reader.change
    split_ifs <;> fun_prop
  have cmp (q : Fin h → Posterior A) :
      |K.likelihood w q - L.likelihood w q| ≤ ∑ i, g i q := by
    rw [Reader.likelihood,Reader.likelihood,difference_factor]
    exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ => by
      rw [Finset.abs_prod]; rfl)
  have hi := ((K.continuous w).sub (L.continuous w)).abs.integrable_of_hasCompactSupport
    (μ:=Draw Γ h) (HasCompactSupport.of_compactSpace _)
  refine (integral_mono hi (integrable_finsetSum _ (fun i _ => gi i)) cmp).trans_eq ?_
  rw [integral_finsetSum _ (fun i _ => gi i)]
  apply sum_congr rfl
  intro i _
  unfold g Draw
  rw [integral_fintype_prod_eq_prod (fun j x => |K.change L w i j x|) (μ:=fun _ => Γ.val)]
  rw [prod_eq_single i]
  · simp [Reader.gap,Reader.change]
  · intro j _ hj
    by_cases hji : j < i
    · simp only [Reader.change,ite_eq_left hji,abs_of_nonneg (K.nonneg _ _),K.scale]
    · simp only [Reader.change,ite_eq_right hji,ite_eq_right hj,abs_of_nonneg (L.nonneg _ _),L.scale]
  · simp

#print axioms Reader.likelihood_gap
end Response.ERLower.Information
