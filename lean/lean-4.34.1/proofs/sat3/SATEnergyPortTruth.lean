module

public import SATEnergyPortHead
public import SATEnergyHeadDCT
public import SATEnergyBayesReader
public import SATReverseBayesDisintegrate
@[expose] public section

/-! Assemble the true finite heads with exactly the physical coefficients.
Only positive words enter a head. Their increasing union is full mass. -/
noncomputable section
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction
open Filter Finset MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.PortHead
open BayesProof
set_option maxHeartbeats 350000
abbrev Name := Σ t : PublicType, Fin t.1
abbrev Word (d : ℕ) (z : Name) := Fin z.1.1 → SignedLiteralEdgeReport d
abbrev Live (d : ℕ) (s : Bool) (z : Name) := {w : Word d z // wordRate d s z.1 w ≠ 0}

variable {d : ℕ} {Γ : SignedReports d} (s : Bool) (z : Name)
abbrev Incoming (d : ℕ) (z : Name) := Input d z.2
abbrev ReadTest (d : ℕ) := CompactPosterior (SignedLiteralEdgeReport d) →ᵇ ℝ

def coef (w : Live d s z) : ℝ :=
  (wordRate d s z.1 w.val).toReal /
    ∏ k : OtherSlots z.2, (signedActualEdgeLaw d).real {w.val k.val}

def full (Γ : SignedReports d) (g : ReadTest d) : ℝ :=
  ∫ q,(∑' w, BayesProof.density Γ s z.1.2 z.2 q w).toReal *
    g (bayesReader Γ s z.1.1 z.1.2 z.2 q) ∂BayesProof.base Γ s z.2

def part (Γ : SignedReports d) (g : ReadTest d) (T : Finset (Live d s z)) : ℝ :=
  charge (fun w : ↥T => fun k : OtherSlots z.2 => w.val.val k.val)
    (fun w => w.val.val z.2) (fun w => coef s z w.val) g (fun _ => Γ (!s))

theorem live_sum (a : Word d z → ℝ≥0∞) (h : ∀ w, wordRate d s z.1 w = 0 → a w = 0) :
    (∑' w : Live d s z, a w.val) = ∑' w,a w := by
  have hSupp : Function.support a ⊆ {w : Word d z | wordRate d s z.1 w ≠ 0} := by
    intro w hw
    exact fun he => hw (h w he)
  exact tsum_subtype_eq_of_support_subset hSupp

theorem density_cut (Γ : SignedReports d) (u : Incoming d z) :
    (∑' w : Live d s z, BayesProof.density Γ s z.1.2 z.2 u w.val) =
      ∑' w, BayesProof.density Γ s z.1.2 z.2 u w := by
  apply live_sum s z
  exact fun w hw => by simp [BayesProof.density,hw]

theorem report_cut (Γ : SignedReports d) (u : Incoming d z) :
    countableRead (fun w : Live d s z => w.val z.2)
      (fun w => BayesProof.density Γ s z.1.2 z.2 u w.val) = bayesReader Γ s z.1.1 z.1.2 z.2 u := by
  apply Subtype.ext
  funext j
  apply Subtype.ext
  change (readMass (fun w : Live d s z => w.val z.2)
      (fun w => BayesProof.density Γ s z.1.2 z.2 u w.val) j).toReal =
    (readMass (fun w : Word d z => w z.2) (BayesProof.density Γ s z.1.2 z.2 u) j).toReal
  unfold readMass binMass
  rw [density_cut s z Γ u]
  have he := live_sum s z (fun w : Word d z =>
      if w z.2=j then BayesProof.density Γ s z.1.2 z.2 u w else 0)
      (fun w hw => by simp [BayesProof.density,hw])
  apply congrArg ENNReal.toReal
  apply congrArg (fun a : ℝ≥0∞ => a / ∑' w, BayesProof.density Γ s z.1.2 z.2 u w)
  refine Eq.trans ?_ (he.trans ?_) <;> apply tsum_congr <;> intro w
  · by_cases hh : w.val z.2 = j <;> simp [hh]
  · by_cases hh : w z.2 = j <;> simp [hh]

theorem coef_nn (w : Live d s z) : 0 ≤ coef s z w :=
  div_nonneg ENNReal.toReal_nonneg (prod_nonneg fun _ _ => measureReal_nonneg)

theorem physical_weight (hΓ : Prior Γ) (T : Finset (Live d s z)) (u : Incoming d z) :
    weight (fun w : ↥T => fun k : OtherSlots z.2 => w.val.val k.val)
      (fun w => coef s z w.val) u =
      fun w => (BayesProof.density Γ s z.1.2 z.2 u w.val.val).toNNReal := by
  funext w
  apply NNReal.eq
  have hh : 0 ≤ ∏ k : OtherSlots z.2, posteriorWordSlotLikelihood
        (fun _ => Γ (!s)) (fun t : OtherSlots z.2 => w.val.val t.val) k (u k) :=
    prod_nonneg fun _ _ => div_nonneg (NNReal.coe_nonneg _) ENNReal.toReal_nonneg
  have hΓ' : ∀ t j, posteriorBarycentre (Γ t : Measure _) j = signedActualEdgeLaw d {j} := hΓ
  simp only [weight,NNReal.coe_mul,NNReal.coe_prod,coe_tonn,BayesProof.density,ENNReal.toReal_mul]
  rw [Real.coe_toNNReal _ (coef_nn s z w.val),ENNReal.toReal_ofReal hh]
  simp only [coef,posteriorWordSlotLikelihood,hΓ',prod_div_distrib,Measure.real]
  ring

theorem full_int (hΓ : Prior Γ) :
    (∫⁻ u,∑' w,BayesProof.density Γ s z.1.2 z.2 u w ∂BayesProof.base Γ s z.2) ≠ ∞ := by
  rw [lintegral_tsum (fun w => (density_meas Γ s z.1.2 z.2 w).aemeasurable)]
  simp_rw [density_mass hΓ]
  exact (rate_lt_top d s z.1 z.2).ne

theorem part_limit (hΓ : Prior Γ) (g : ReadTest d) :
    Tendsto (part s z Γ g) atTop (𝓝 (full s z Γ g)) := by
  have hi : (∫⁻ u,∑' w : Live d s z, BayesProof.density Γ s z.1.2 z.2 u w.val ∂BayesProof.base Γ s z.2) ≠ ∞ := by
    simp_rw [density_cut s z Γ]
    exact full_int s z hΓ
  have hv := head_integral_lim (BayesProof.base Γ s z.2) (fun w : Live d s z => w.val z.2)
    (fun u w => BayesProof.density Γ s z.1.2 z.2 u w.val)
    (fun w => density_meas Γ s z.1.2 z.2 w.val) hi g
  simp_rw [density_cut s z Γ,report_cut s z Γ] at hv
  unfold part charge
  simp_rw [physical_weight s z hΓ]
  exact hv

#print axioms part_limit
end Response.SATModel.ReverseReport.PortHead
