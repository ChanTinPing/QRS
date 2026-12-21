module

public import BookPrivateCavitySameMStaticTrueDegreeNativeBands
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.CriticalQuery.FixedSample
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical Topology
noncomputable section

theorem degree_energy_terminal_host_eq (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) :
    terminalSampleHost n r =
      removalSimpleGraph n (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r) := by
  let G := actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r
  ext x y
  change (x.val≠y.val ∧ ((x.val,y.val)∈G ∨ (y.val,x.val)∈G)) ↔
      x≠y ∧ canonicalEdge x.val y.val∈G
  constructor
  · rintro ⟨hne,h|h⟩
    · have hxy : x.val<y.val := (physicalRankTerminal_labels n r h).1
      exact ⟨fun hh=>hne (congrArg Fin.val hh),by
        simpa [canonicalEdge,min_eq_left hxy.le,max_eq_right hxy.le] using h⟩
    · have hyx : y.val<x.val := (physicalRankTerminal_labels n r h).1
      exact ⟨fun hh=>hne (congrArg Fin.val hh),by
        simpa [canonicalEdge,min_eq_right hyx.le,max_eq_left hyx.le] using h⟩
  · rintro ⟨hne,h⟩
    refine ⟨fun hh=>hne (Fin.ext hh),?_⟩
    rcases le_total x.val y.val with hxy|hyx
    · exact Or.inl (by simpa [canonicalEdge,min_eq_left hxy,max_eq_right hxy] using h)
    · exact Or.inr (by simpa [canonicalEdge,min_eq_right hyx,max_eq_left hyx] using h)

theorem degree_energy_carrier_window (V : Type*) [Fintype V] [DecidableEq V]
    (r : ActualRank (physicalCompleteOffers (Fintype.card V+2)))
    (h : degreeEnergyNativeWindowBad (Fintype.card V+2) r=false) :
    let A := (physicalStaticRankCarrier V r).1
    let d := Real.sqrt (Fintype.card (V⊕Bool):ℝ)
    ∀ v,(7/10:ℝ)*d≤observedDegree A v ∧ observedDegree A v≤(143/200:ℝ)*d := by
  intro A d v
  let N := Fintype.card V+2
  let e := staticCarrierRelabel V
  let G := actualRankTerminal (physicalCompleteOffers N) (physicalCompleteGraph N) r
  have hE : observedDegree A v=(graphVertexDeg A v:ℝ) := by
    unfold observedDegree graphVertexDeg
    push_cast
    apply sum_congr rfl
    intro y _
    cases A v y <;> simp
  have hLab : graphVertexDeg A v=degree G (e v).val :=
    finiteTerminalGraphBool_degree e G (physicalRankTerminal_nodup N r)
      (fun _=>physicalRankTerminal_labels N r) v
  have hd : d=Real.sqrt (N:ℝ) := by simp [d,N,Fintype.card_sum]
  have hNot : ¬((degree G (e v).val:ℝ)≤0.70*Real.sqrt N ∨
      0.715*Real.sqrt N≤(degree G (e v).val:ℝ)) := by
    intro hc
    have H : degreeEnergyNativeWindowBad N r=true := (t4ClassicalBit_iff _).mpr ⟨e v,hc⟩
    rw [h] at H
    cases H
  rw [hd,hE,hLab]
  norm_num at hNot ⊢
  exact ⟨hNot.1.le,hNot.2.le⟩

def degreeEnergyCarrierBad (V : Type*) [Fintype V] [DecidableEq V]
    (ε : ℝ) (r : ActualRank (physicalCompleteOffers (Fintype.card V+2))) : Bool :=
  let N := Fintype.card V+2
  decide ((Real.sqrt (N:ℝ))^3*(N:ℝ)^ε<degreeEnergy (physicalStaticRankCarrier V r).1)

theorem degree_energy_carrier_bias_good (V : Type*) [Fintype V] [DecidableEq V]
    (r : ActualRank (physicalCompleteOffers (Fintype.card V+2))) (ε : ℝ)
    (hn : 6≤Fintype.card V+2)
    (hD : degreeEnergyNativeWindowBad (Fintype.card V+2) r=false)
    (hOp : degreeEnergyNativeSpectralBad (Fintype.card V+2) r=false)
    (hU : degreeEnergyCarrierBad V ε r=false)
    (hRate : let n : ℝ := Fintype.card V+2
      8*n^(ε-degreeEnergySpectralExponent)+106*n^(ε-1/2)+184*n^(-1/2:ℝ)<1/8192) :
    c4BiasWindowBad (physicalStaticRankCarrier V r).1=false := by
  let G := physicalStaticRankCarrier V r
  let N := Fintype.card V+2
  have hCard : Fintype.card (V⊕Bool)=N := by simp [N,Fintype.card_sum]
  have hH : forestSpectralOpOK univ (terminalSampleHost N r)
      ((Real.sqrt (N:ℝ)*(N:ℝ)^(-degreeEnergySpectralExponent))^2) := by
    have H := of_decide_eq_false hOp
    exact not_not.mp H
  rw [degree_energy_terminal_host_eq N r] at hH
  have hSpec := (physicalStaticRankCarrier_spectral_relabel V r _).mpr hH
  have hNo : noTriple G.1 := by
    intro x y z hxy hyz hzx
    exact G.2.2.2.1 x y z hxy ((G.2.1 x z).trans hzx) hyz
  apply degree_gate_C4_window_of_natural_inputs G.1 G.2.2.1 G.2.1 hNo
    (hCard.symm ▸ hn) ε degreeEnergySpectralExponent degree_energy_spectral_exponent_pos.le
    (degree_energy_carrier_window V r hD)
  · rw [hCard]
    exact le_of_not_gt (of_decide_eq_false hU)
  · rw [hCard]
    exact hSpec
  · simpa only [hCard,N,Nat.cast_add,Nat.cast_ofNat] using hRate
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
