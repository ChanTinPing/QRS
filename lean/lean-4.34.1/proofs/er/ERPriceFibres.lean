module

public import ERPriceRefine
@[expose] public section

/-! Separating a finite history label from the price of an observed word.
The lower bound holds before any decoding hypothesis. -/
noncomputable section
namespace Response.ERLower.Information
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph ReportFixed
open scoped Classical Topology

variable {A : Type} [Fintype A] {Γ : Channel A} {h : ℕ}

local instance : IsProbabilityMeasure Γ.val := Γ.property

variable {X : Type} [Fintype X] (K : Reader Γ) (B : Packet A X h)


variable {J Y : Type} [Fintype J] [Fintype Y] (ν : Probe.Law J) (P : J → Packet A Y h)

theorem missing_nn {a : J → ℝ} (ha : ∀ i, 0 ≤ a i) : 0 ≤ missing a := by
  rw [missing_eq ha]
  exact sum_nonneg fun i _ => mul_nonneg (ha i)
    (neg_nonneg.mpr (Real.log_nonpos (norm_range ha i).1 (norm_range ha i).2))

theorem missing_single {a : J → ℝ} (ha : ∀ i j, a i ≠ 0 → a j ≠ 0 → i = j) :
    missing a = 0 := by
  by_cases zero : ∀ i, a i = 0
  · simp [missing,total,zero,cash]
  push Not at zero
  obtain ⟨i,hi⟩ := zero
  have off (j) (_ : j ∈ univ) (hne : j ≠ i) : a j = 0 :=
    Classical.byContradiction fun h => hne (ha j i h hi)
  unfold missing total
  rw [sum_eq_single i off (by simp),sum_eq_single i (fun j hj h => by
    rw [off j hj h]; simp [cash]) (by simp),sub_self]

def fibre (q : Fin h → Posterior A) (i : J) :=
  ν.w i * total (weight K (P i) q)

theorem fibre_cont (i : J) : Continuous (fun q => cash (fibre K ν P q i)) :=
  Real.continuous_mul_log.comp (continuous_const.mul (total_cont K (P i)))

theorem fibre_price :
    (∫ q, ∑ i, cash (fibre K ν P q i) ∂Draw Γ h) =
      priorCost ν + avg ν (fun i => bill K (P i)) := by
  rw [integral_finsetSum _ (fun i _ => (fibre_cont K ν P i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)),priorCost,avg,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have ti := (total_cont K (P i)).integrable_of_hasCompactSupport (μ:=Draw Γ h)
    (HasCompactSupport.of_compactSpace _)
  have mi : Integrable (fun q => cash (total (weight K (P i) q))) (Draw Γ h) :=
    (Real.continuous_mul_log.comp (total_cont K (P i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [fibre,cash_mul]
  rw [integral_add (ti.const_mul _) (mi.const_mul _),integral_const_mul,integral_const_mul,
    total_mass,mul_one]
  rfl

variable (L : Reader Γ)

def parsed : Prop :=
  ∀ q, total (weight L B q) = total (fibre K ν P q)

theorem fibre_lower (eq : parsed K B ν P L) :
    priorCost ν + avg ν (fun i => bill K (P i)) ≤ bill L B := by
  rw [← fibre_price]
  have ci : Continuous (fun q => cash (total (weight L B q))) :=
    Real.continuous_mul_log.comp (total_cont L B)
  refine integral_mono (integrable_finsetSum _ (fun i _ =>
    (fibre_cont K ν P i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
    (ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun q => ?_
  dsimp only
  rw [eq q]
  exact sub_nonneg.mp (missing_nn (a:=fibre K ν P q) (fun i =>
    mul_nonneg (ν.nonneg i) (sum_nonneg fun x _ => weight_nn _ _ _ _)))

theorem fibre_exact (eq : parsed K B ν P L)
    (uniq : ∀ᵐ q ∂Draw Γ h, ∀ i j, fibre K ν P q i ≠ 0 → fibre K ν P q j ≠ 0 → i = j) :
    bill L B = priorCost ν + avg ν (fun i => bill K (P i)) := by
  rw [← fibre_price]
  refine integral_congr_ae (uniq.mono fun q hq => ?_)
  dsimp only
  rw [eq q]
  exact sub_eq_zero.mp (missing_single hq)

#print axioms fibre_lower
#print axioms fibre_exact
end Response.ERLower.Information
