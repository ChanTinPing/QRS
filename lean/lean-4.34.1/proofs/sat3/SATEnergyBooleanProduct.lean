module

public import SATEnergyFrontierProduct
@[expose] public section

/-! Distribution-preserving grouping of child windows of a fixed
observed shape. Both labelled positions of a clause remain distinct. -/
noncomputable section
open scoped Classical
open MeasureTheory Set
namespace Response.SATModel.EnergyBridge

theorem piBool_map_product {E : Bool → Type} [∀ b,MeasurableSpace (E b)]
    (μ : ∀ b,Measure (E b)) [∀ b,IsProbabilityMeasure (μ b)] :
    Measure.map (fun f : ∀ b,E b => (f false,f true)) (Measure.pi μ) =
      (μ false).prod (μ true) := by
  have hf : Measurable (fun f : ∀ b,E b => (f false,f true)) :=
    (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  refine (Measure.prod_eq (μ:=μ false) (ν:=μ true) (fun s t hs ht => ?_)).symm
  rw [Measure.map_apply hf (hs.prod ht)]
  let T : ∀ b,Set (E b) := fun b => Bool.rec (motive:=fun x => Set (E x)) s t b
  have he : (fun f : ∀ b,E b => (f false,f true)) ⁻¹' (s ×ˢ t)=Set.univ.pi T := by
    ext f
    simp only [mem_preimage,mem_prod,mem_univ_pi]
    constructor
    · intro h b
      cases b
      · exact h.1
      · exact h.2
    · exact fun h => ⟨h false,h true⟩
  rw [he,Measure.pi_pi]
  simp [T,mul_comm]

#print axioms piBool_map_product
end Response.SATModel.EnergyBridge
