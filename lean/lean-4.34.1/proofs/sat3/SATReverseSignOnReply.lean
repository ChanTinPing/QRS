module

public import SATReverseWholeEliminate
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}


def switchSign (a : SignedLiteralEdgeReport d) : SignedLiteralEdgeReport d := (!a.1,a.2)

theorem integral_switch (g : SignedLiteralEdgeReport d → ℝ≥0∞) :
    (∫⁻ a,g (switchSign a) ∂realSignedSocketIntensity d) =
      ∫⁻ a,g a ∂realSignedSocketIntensity d := by
  rw [common_integral,common_integral d g]
  congr 1
  apply lintegral_congr
  intro p
  change edgeReadWeight p * (g (edgePoint d true p) + g (edgePoint d false p)) = _
  rw [add_comm]
  rfl

theorem switch_live (a : SignedLiteralEdgeReport d) (ha : Live a) : Live (switchSign a) := by
  let g := ({switchSign a} : Set (SignedLiteralEdgeReport d)).indicator (fun _=>(1:ℝ≥0∞))
  have hf : (fun b=>g (switchSign b)) =
      ({a} : Set (SignedLiteralEdgeReport d)).indicator (fun _=>(1:ℝ≥0∞)) := by
    funext b
    have hi : Function.Injective (switchSign (d:=d)) := by
      intro x y h
      simpa [switchSign] using congrArg switchSign h
    simp only [g,Set.indicator,mem_singleton_iff,hi.eq_iff]
  have he := integral_switch g
  rw [hf] at he
  unfold g at he
  rw [lintegral_indicator (measurableSet_singleton _),lintegral_indicator (measurableSet_singleton _),
    setLIntegral_const,setLIntegral_const,one_mul,one_mul] at he
  change realSignedSocketIntensity d {switchSign a} ≠ 0
  rw [←he]
  exact ha

theorem CountableFixed.ignore_sign (h : CountableFixed d Γ)
    (a : SignedLiteralEdgeReport d) (ha : Live a) :
    h.reply true a = h.reply true (false,a.2) := by
  rcases a with ⟨u,q⟩
  cases u
  · rfl
  · exact h.clause_blind q (fun s=>by
      cases s
      · exact switch_live _ ha
      · exact ha)

def dropBit (K : HalfReader d) : HalfReader d := fun s a =>
  if s then forwardCla K a.1 (edgeLastClause d a.2) false
  else forwardVar K a.1 (edgeLastVariable d a.2) false

def dropSign (K : HalfReader d) : HalfReader d := fun s a =>
  if s then forwardCla K false (edgeLastClause d a.2) false
  else forwardVar K a.1 (edgeLastVariable d a.2) false

theorem oneSided_drop (K : HalfReader d) : OneSided (dropSign K) := by
  intro s a b h
  cases s
  · change a.1=b.1 ∧ edgeLastVariable d a.2=edgeLastVariable d b.2 at h
    simp [dropSign,h.1,h.2]
  · change edgeLastClause d a.2=edgeLastClause d b.2 at h
    simp [dropSign,h]

theorem CountableFixed.sign_cost (h : CountableFixed d Γ) (K : HalfReader d) :
    payAt (h.reply true) (dropSign K true) ≤ 2 * payAt (h.reply true) (dropBit K true) := by
  let g := fun a=>localTV (h.reply true a) (dropBit K true a)
  have hL : ∀ᵐ a ∂realSignedSocketIntensity d, Live a :=
    ae_iff_of_countable.mpr (fun _ h₀=>h₀)
  unfold payAt
  rw [two_mul]
  change _ ≤ (∫⁻ a,g a ∂realSignedSocketIntensity d) + ∫⁻ a,g a ∂realSignedSocketIntensity d
  nth_rw 2 [← integral_switch g]
  rw [← lintegral_add_left (measurable_of_countable _)]
  apply lintegral_mono_ae
  filter_upwards [hL] with a ha
  rw [h.ignore_sign a ha]
  rcases a with ⟨u,q⟩
  cases u
  · exact le_add_right le_rfl
  · exact le_add_left le_rfl

#print axioms CountableFixed.sign_cost
end Response.SATModel.ReverseReport
