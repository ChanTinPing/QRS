module

public import SATReverseCanonicalRegeneration
@[expose] public section

/-! A TV bound for two hypothetical words at the same entrance.
The public reader, including its ordered list of public signs,
is common. No coupling of posterior samples is assumed. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Filter Set
namespace Response.SATModel.ReverseReport

variable {d : ℕ} {Γ : SignedReports d}

theorem localTV_refl (P : ProbabilityMeasure (Output d)) : localTV P P = 0 := by
  refine le_antisymm (tv_event_price _ _ _ (fun _ _=>by simp)) bot_le

theorem localTV_rev (P Q : ProbabilityMeasure (Output d)) : localTV P Q ≤ localTV Q P :=
  ENNReal.ofReal_le_ofReal (tv_rev _ _)

theorem FullReader.paired_word (E : FullReader Γ) (K : HalfReader d) (s : Bool)
    {n : ℕ} (i : Fin n) (a b : Fin n → SignedLiteralEdgeReport d)
    (hp : publicSigns s ⟨n,a⟩= publicSigns s ⟨n,b⟩)
    (C : Fin n → ℝ≥0∞)
    (hc : ∀ j : Fin n,j≠i → localTV (K (!s) (a j)) (K (!s) (b j)) ≤ C j) :
    ENNReal.ofReal (jointEventTV (E.childRead K s ⟨⟨n,a⟩,i⟩)
      (E.childRead K s ⟨⟨n,b⟩,i⟩)) ≤ ∑ j,C j := by
  let P := fun k : OtherSlots i => (K (!s) (a k.val) : Measure (Output d))
  let Q := fun k : OtherSlots i => (K (!s) (b k.val) : Measure (Output d))
  change ENNReal.ofReal (jointEventTV ((Measure.pi P).map (E.F s n (publicSigns s ⟨n,a⟩) i))
    ((Measure.pi Q).map (E.F s n (publicSigns s ⟨n,b⟩) i))) ≤ _
  rw [hp]
  have ht := (tv_map (Measure.pi P) (Measure.pi Q)
    (E.meas s n (publicSigns s ⟨n,b⟩) i)).trans (tensor_tv P Q)
  refine (ENNReal.ofReal_le_ofReal ht).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>jointEventTV_nonneg ..)]
  refine le_trans (b:=∑ k : OtherSlots i,C k.val) ?_ ?_
  · exact Finset.sum_le_sum (fun k _=>hc k.val k.property)
  · exact le_trans (le_add_of_nonneg_right (by exact bot_le))
      (Fintype.sum_subtype_add_sum_subtype (fun j=>j ≠ i) C).le

theorem tv_common_push {A B L : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace L] [Countable B] [MeasurableSingletonClass B]
    (μ : Measure A) [IsProbabilityMeasure μ] (f g : A → B) (hf : Measurable f) (hg : Measurable g)
    (K : B → Measure L) [∀ a,IsProbabilityMeasure (K a)] (C : A → ℝ≥0∞)
    (hc : ∀ᵐ a ∂μ,ENNReal.ofReal (jointEventTV (K (f a)) (K (g a))) ≤ C a) :
    ENNReal.ofReal (jointEventTV (fromCountable K ∘ₘ μ.map f) (fromCountable K ∘ₘ μ.map g)) ≤
      ∫⁻ a,C a ∂μ := by
  let _ : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (μ.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  refine tv_event_price _ _ _ fun U hU=>?_
  rw [Measure.bind_apply hU (fromCountable K).aemeasurable,
    Measure.bind_apply hU (fromCountable K).aemeasurable,
    lintegral_map (measurable_of_countable _) hf,lintegral_map (measurable_of_countable _) hg]
  have ht : Measurable (fun a=>fromCountable K (g a) U) :=
    (measurable_of_countable (fun b=>fromCountable K b U)).comp hg
  rw [← lintegral_add_left ht]
  refine lintegral_mono_ae (hc.mono fun a ha=>?_ )
  exact (event_tv_enn (K (f a)) (K (g a)) hU).trans (add_le_add le_rfl ha)

#print axioms FullReader.paired_word
#print axioms tv_common_push
end Response.SATModel.ReverseReport
