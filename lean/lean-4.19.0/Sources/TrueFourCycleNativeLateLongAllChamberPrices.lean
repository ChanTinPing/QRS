module

public import TrueFourCycleNativeLateLongChartPrice
public import TrueFourCycleNativeLateLongMixedChamber
@[expose] public section

/-! Collapse all total orders consistent with the four families
of known chains before annealing the stopped actual chart. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 5700000 in
theorem fixed_long_chart_mass_all_chronological_orders
    {Y J A N K : Type*} [MeasurableSpace Y]
    [Fintype J] [Fintype A] [Fintype N] [Fintype K]
    {M : Type*} [Fintype M] {m : ℕ}
    (ix : ((A⊕J)⊕(N⊕K))≃Fin m)
    (hM : Fintype.card M≤20)
    (oldNamedPhase : A→Fin 6) (oldPrivateOwner : J→M) (newNamedLeg : N→Bool)
    (rankA : A→ℕ) (rankJ : J→ℕ) (rankN : N→ℕ) (rankK : K→ℕ)
    (hA : ∀ i j,oldNamedPhase i=oldNamedPhase j → rankA i=rankA j → i=j)
    (hJ : ∀ i j,oldPrivateOwner i=oldPrivateOwner j → rankJ i=rankJ j → i=j)
    (hN : ∀ i j,newNamedLeg i=newNamedLeg j → rankN i=rankN j → i=j)
    (hK : Function.Injective rankK)
    (μ : Measure Y) (E : Set Y)
    (clock : Y→((A⊕J)⊕(N⊕K))→ℝ)
    (hinj : ∀ y∈E,Function.Injective (clock y))
    (hAord : ∀ y∈E,∀ i j,oldNamedPhase i=oldNamedPhase j →
      rankA i < rankA j → clock y (.inl (.inl j))<clock y (.inl (.inl i)))
    (hJord : ∀ y∈E,∀ i j,oldPrivateOwner i=oldPrivateOwner j →
      rankJ i < rankJ j → clock y (.inl (.inr j))<clock y (.inl (.inr i)))
    (hNord : ∀ y∈E,∀ i j,newNamedLeg i=newNamedLeg j →
      rankN i < rankN j → clock y (.inr (.inl j))<clock y (.inr (.inl i)))
    (hKord : ∀ y∈E,∀ i j,rankK i < rankK j → clock y (.inr (.inr j))<clock y (.inr (.inr i)))
    (α : ℝ) (hα : 0≤α)
    (hCell : ∀ ord : ((A⊕J)⊕(N⊕K))≃Fin m,
      μ (E∩{y | StrictMono (clock y∘ord.symm)})≤
        ((4:ℝ≥0∞)^Fintype.card (A⊕J)*(16:ℝ≥0∞)^Fintype.card (N⊕K))*
          ((ENNReal.ofReal α)^m*((m.factorial:ℝ≥0∞))⁻¹)) :
    (μ E).toReal≤(464:ℝ)^m*α^m/(m.factorial:ℝ) := by
  have hm : m=Fintype.card (A⊕J)+Fintype.card (N⊕K) := by
    simpa only [Fintype.card_sum,Fintype.card_fin] using (Fintype.card_congr ix).symm
  have h := fixed_mixed_late_chart_bound_of_ordered_chambers ix oldNamedPhase oldPrivateOwner newNamedLeg
    rankA rankJ rankN rankK hA hJ hN hK μ E clock hinj hAord hJord hNord hKord _ hCell
  rw [←mul_assoc] at h
  exact long_chamber_product_toReal m (Fintype.card (A⊕J)) (Fintype.card (N⊕K)) (Fintype.card M)
    hM hm α hα _ h

end
end JSP960.TrueFourCycle

