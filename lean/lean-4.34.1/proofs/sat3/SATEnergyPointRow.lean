module

public import SATEnergyUniformDamage
@[expose] public section
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000

variable {m n d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}


variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {Γ : SignedReports d} {ε C : ℝ} {M : ℕ}

theorem point_row (h : CountableBayes d Γ) (hf : FreshTags)
    (A : VPost K ν) (B : CPost K κ) (hC : sizeControl ε M C)
    (s : Bool) (t : PublicType) (q : X → Fin t.1 → Bool) (hq : Measurable q)
    (W : X → words d t) (Z : X → Fin t.1 → Flag)
    (hr : ∀ᵐ r ∂μ, raw d s t (W r) ≠ 0)
    (x : Trial t.1 (Q d)) (mask : (Fin t.1 → Bool) → ℝ)
    (hs : ∀ i,μ.real (q ⁻¹' {i}) = starMass mask x.x i)
    (hP : 0 < Trial.partition id mask x.x)
    (hz : ∀ r u,q r = q u → Z r = Z u)
    (hw : ∀ r,W r = cutFlag d ∘ Z r)
    (ht : ∀ r u,tags (!s) (cutFlag d ∘ Z r) = tags (!s) (cutFlag d ∘ Z u))
    (hc : ∀ r k,x.r k (q r k) = K.read (!s) (cutFlag d (Z r k)))
    (hb : ∀ r k,bitCost (x.x k) (x.r k) (x.q k) (q r k) = flagBit A B (!s) (Z r k)) :
    (∫ r, starPrice Γ s t (W r) - log (typeRate d s t).toReal ∂μ) ≤
    (∫ r, ∑ k,(flow Γ A B (!s) (Z r k) + C * leak h.fixed K (!s) (Z r k)) ∂μ) +
      x.price id mask + allowDamage ε M t.1 := by
  let a := starMass mask x.x
  obtain ⟨v,hv,hrep⟩ := representatives q a hs (fun r => raw d s t (W r) ≠ 0) hr
  have hn (i) : 0 ≤ a i := by change 0 ≤ starMass _ _ _;rw [←hs];exact measureReal_nonneg
  have hm : Matches x K.read (up s t) (fun i => cutFlag d ∘ Z (v i)) id mask a := by
    refine ⟨hn,starMass_total hP,fun _ => rfl,?_⟩
    intro i hi k
    change x.r k (i k) = _
    have hh := hc (v i) k
    rw [(hrep i hi).2] at hh
    exact hh
  have hl (i) (hi : a i ≠ 0) : raw d s t (cutFlag d ∘ Z (v i)) ≠ 0 := by
    rw [←hw]
    exact (hrep i hi).1
  have hbit (i) (hi : a i ≠ 0) k :
      bitCost (x.x k) (x.r k) (x.q k) (i k) = flagBit A B (!s) (Z (v i) k) := by
    have hh := hb (v i) k
    rw [(hrep i hi).2] at hh
    exact hh
  let r₀ := v (fun _ => false)
  have row := row_bill h hf A B hC s t (fun i => Z (v i)) a x mask hl
    (tags (!s) (cutFlag d ∘ Z r₀)) (fun _ _ => ht _ _) hm hbit
  have H₁ (r u) (he : q r = q u) : W r = W u := by rw [hw,hw,hz _ _ he]
  rw [tabulate_row q hq a hs v hv _ (fun r u he => by rw [H₁ r u he]),
    tabulate_row q hq a hs v hv _ (fun r u he => by rw [hz r u he])]
  simp_rw [hw]
  exact row

#print axioms point_row
end Response.SATModel.ReverseReport.Cavity
