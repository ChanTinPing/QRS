module

public import ERPriceSoften
@[expose] public section

/-! Exact change of reference measure at a packet. Positivity is
needed for the single-slot reference only. -/
noncomputable section
namespace Response.ERLower.Information
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph ReportFixed
open scoped Classical Topology

variable {A : Type} [Fintype A] {Γ : Channel A} {h : ℕ}

local instance : IsProbabilityMeasure Γ.val := Γ.property

variable {X : Type} [Fintype X] (K : Reader Γ)
 (B : Packet A X h)
    (b : Fin h → C(Posterior A,ℝ)) (pos : ∀ i q, 0 < b i q)

def Reader.fee (a : A) (g : C(Posterior A,ℝ)) :=
  ∫ q, K.read a q * Real.log (g q) ∂Γ.val

def baseDensity (q : Fin h → Posterior A) := ∏ i, b i (q i)

def relativePrice := ∫ q, baseDensity b q *
  cash (total (weight K B q) / baseDensity b q) ∂Draw Γ h

include pos in
theorem log_cont (i : Fin h) :
    Continuous (fun q => Real.log (b i q)) := (b i).continuous.log (fun q => (pos i q).ne')

theorem local_fee (w : Fin h → A) (i : Fin h) :
    (∫ q, K.likelihood w q * Real.log (b i (q i)) ∂Draw Γ h) =
      K.fee (w i) (b i) := by
  let g (j : Fin h) (q : Posterior A) := K.read (w j) q *
    (if j=i then Real.log (b j q) else 1)
  have e (q : Fin h → Posterior A) :
      K.likelihood w q * Real.log (b i (q i)) = ∏ j, g j (q j) := by
    simp only [g,prod_mul_distrib,Reader.likelihood]
    simp
  simp_rw [e]
  unfold Draw
  rw [integral_fintype_prod_eq_prod g (μ:=fun _ => Γ.val)]
  rw [prod_eq_single i]
  · simp [g,Reader.fee]
  · intro j _ hj
    simp only [g,ite_eq_right hj,mul_one]
    exact K.scale _
  · simp

include pos in
theorem fee_integral (i : Fin h) :
    (∫ q, total (weight K B q) * Real.log (b i (q i)) ∂Draw Γ h) =
      avg B.law (fun x => K.fee (B.request x i) (b i)) := by
  simp only [total,sum_mul]
  rw [integral_finsetSum]
  · simp only [weight,mul_assoc,integral_const_mul,local_fee,avg]
  exact fun x _ => ((weight_cont K B x).mul
    ((log_cont b pos i).comp (continuous_apply i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

include pos in
theorem relative_split :
    bill K B = relativePrice K B b + ∑ i, avg B.law (fun x => K.fee (B.request x i) (b i)) := by
  let f (q) := total (weight K B q)
  let g (i : Fin h) (q : Fin h → Posterior A) := f q * Real.log (b i (q i))
  have a (q) : 0 < baseDensity b q := prod_pos fun i _ => pos i _
  have eq (q) : baseDensity b q * cash (f q / baseDensity b q) =
      cash (f q) - ∑ i, g i q := by
    unfold g
    rw [← mul_sum,← Real.log_prod (fun i _ => (pos i (q i)).ne')]
    change baseDensity b q * cash (f q / baseDensity b q) =
      cash (f q) - f q * Real.log (baseDensity b q)
    by_cases hz : f q = 0
    · simp [hz,cash]
    unfold cash
    rw [Real.log_div hz (a q).ne']
    field_simp [(a q).ne']
  have ig (i) : Integrable (g i) (Draw Γ h) := ((total_cont K B).mul
    ((log_cont b pos i).comp (continuous_apply i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have fi : Integrable (fun q => cash (f q)) (Draw Γ h) :=
    (Real.continuous_mul_log.comp (total_cont K B)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change _ = (∫ q, baseDensity b q * cash (f q / baseDensity b q) ∂Draw Γ h) + _
  simp_rw [eq]
  rw [integral_sub fi (integrable_finsetSum _ fun i _ => ig i),integral_finsetSum _ (fun i _ => ig i)]
  simp only [g,f,fee_integral K B b pos,sub_add_cancel,bill]

#print axioms relative_split
end Response.ERLower.Information
