module

public import SATEnergyNativeTaxes
public import SATEnergyStarRange
@[expose] public section
noncomputable section
open scoped Classical ENNReal Topology
open Filter MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport
open EnergyBridge Boundary
variable {d : ℕ}

abbrev ActiveWord (d : ℕ) (s : Bool) (t : PublicType) :=
  {w : Fin t.1 → SignedLiteralEdgeReport d // wordRate d s t w ≠ 0}

def activeRate {s : Bool} {t : PublicType} (w : ActiveWord d s t) : ℝ :=
  (wordRate d s t w.val).toReal

def visits (Γ : SignedReports d) (s : Bool) (t : PublicType)
    (_ : Fin t.1) := Γ (!s)

theorem active_trim (d : ℕ) (s : Bool) (t : PublicType)
    (f : (Fin t.1 → SignedLiteralEdgeReport d) → ℝ) :
    (∑' w : ActiveWord d s t, activeRate w * f w.val) =
    ∑' w,(wordRate d s t w).toReal * f w := by
  refine tsum_subtype_eq_of_support_subset
    (f:=fun w => (wordRate d s t w).toReal * f w) (s:={w | wordRate d s t w ≠ 0}) ?_
  intro w hw hn
  exact hw (by dsimp; rw [hn,ENNReal.toReal_zero,zero_mul])

theorem active_hs (d : ℕ) (s : Bool) (t : PublicType) :
    HasSum (fun w : ActiveWord d s t => activeRate w) (typeRate d s t).toReal := by
  have h := (ENNReal.summable_toReal (native_type_lt d s t)).subtype
    (fun w => wordRate d s t w ≠ 0)
  have h' := active_trim d s t (fun _=>1)
  simp only [mul_one] at h'
  rw [typeRate,ENNReal.tsum_toReal_eq (native_word_lt d s t),←h']
  exact h.hasSum

theorem active_tax (d : ℕ) (s : Bool) (t : PublicType) :
    HasSum (fun w : ActiveWord d s t => activeRate w * taxOf portPrior w.val)
      (nativeTax d s t) := by
  have h := (type_tax d s t).summable.subtype (fun w => wordRate d s t w ≠ 0)
  rw [nativeTax,←active_trim d s t (taxOf portPrior)]
  exact h.hasSum

set_option maxHeartbeats 320000
theorem active_charge (Γ : SignedReports d) (s : Bool) (t : PublicType) :
    starCharge Γ s t =
      jointBill (visits Γ s t) portPrior (fun w : ActiveWord d s t => w.val) activeRate := by
  have hZ (q : Fin t.1 → CompactPosterior (SignedLiteralEdgeReport d)) :
      (∑' w,wordRate d s t w * ∏ i,edgeRatio (w i) (q i)).toReal =
      ∑' w : ActiveWord d s t, activeRate w * readings portPrior w.val q := by
    have ht (w : Fin t.1 → SignedLiteralEdgeReport d) :
        wordRate d s t w * ∏ i,edgeRatio (w i) (q i) ≠ ∞ := by
      by_cases hw : wordRate d s t w = 0
      · simp [hw]
      exact ENNReal.mul_ne_top (native_word_lt d s t w) (ENNReal.prod_ne_top fun i _ =>
        ENNReal.div_ne_top ENNReal.coe_ne_top (native_word_live s t w hw i))
    rw [ENNReal.tsum_toReal_eq ht]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_prod,edgeRatio,ENNReal.toReal_div,
      ENNReal.coe_toReal]
    exact (active_trim d s t (fun w => readings portPrior w q)).symm
  rw [starCharge,jointBill,(active_hs d s t).tsum_eq]
  refine congrArg ((typeRate d s t).toReal * ·) (integral_congr_ae ?_)
  refine Eventually.of_forall fun q => ?_
  dsimp only [logCharge,starZ]
  rw [ENNReal.toReal_div,hZ]
  rfl

theorem active_approx (Γ : SignedReports d) (s : Bool) (t : PublicType)
    (hb : ∀ c j, posteriorBarycentre (Γ c : Measure _) j = signedActualEdgeLaw d {j}) :
    Tendsto (fun S : Finset (ActiveWord d s t) =>
      finiteSaving (fun i : S => i.val.val) (fun i : S => activeRate i.val)
        portPrior (visits Γ s t)) atTop (𝓝 (nativeTax d s t - starCharge Γ s t)) := by
  rw [active_charge,←(active_tax d s t).tsum_eq]
  exact jointBill_approx _ _ _ _ (fun _ => ENNReal.toReal_nonneg)
    (fun j => (prior_bounds j).1) (fun j => (prior_bounds j).2)
    (fun i _ => positive_prior s t i.val i.property)
    (fun k j => congrArg ENNReal.toReal (hb (!s) j))
    (active_hs d s t).summable (active_tax d s t).summable

theorem active_bounds (Γ : SignedReports d) (s : Bool) (t : PublicType)
    (hb : ∀ c j, posteriorBarycentre (Γ c : Measure _) j = signedActualEdgeLaw d {j}) :
    0 ≤ starCharge Γ s t ∧ starCharge Γ s t ≤ nativeTax d s t := by
  rw [active_charge,←(active_tax d s t).tsum_eq]
  exact jointBill_range _ _ _ _ (fun _ => ENNReal.toReal_nonneg)
    (fun j => (prior_bounds j).1) (fun j => (prior_bounds j).2)
    (fun i _ => positive_prior s t i.val i.property)
    (fun k j => congrArg ENNReal.toReal (hb (!s) j))
    (active_hs d s t).summable (active_tax d s t).summable

theorem savings_sum (Γ : SignedReports d) (s : Bool)
    (hb : ∀ c j, posteriorBarycentre (Γ c : Measure _) j = signedActualEdgeLaw d {j}) :
    HasSum (fun t => nativeTax d s t - starCharge Γ s t)
      (3 * density * (countableEntropy (signedActualEdgeLaw d)).toReal - ∑' t, starCharge Γ s t) :=
  (nativeTax_sum d s).sub (Summable.of_nonneg_of_le (fun t => (active_bounds Γ s t hb).1)
    (fun t => (active_bounds Γ s t hb).2) (nativeTax_sum d s).summable).hasSum

#print axioms active_approx
#print axioms savings_sum
end Response.SATModel.ReverseReport
