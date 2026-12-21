module

public import Response.ERLower.QRSColourCompactStar
public import Response.ERLower.QRSColourSelectorPort
@[expose] public section

open scoped Classical BigOperators
open MeasureTheory Real Finset Response.ER Response.ER.Channel
noncomputable section
namespace Response.ERLower.QRSColour

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [SecondCountableTopology T] {k : ℕ}

def addedPortRead (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    {n : ℕ} (x : T) (y : Fin n → T) :=
  entropyMass (Channel.Z (P.letter x::oldWord P.letter y)/
    Channel.Z ((symmetricFamily hk u).letter x::oldWord (symmetricFamily hk u).letter y))

def compactConditionalPort (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    (μ ν : ProbabilityMeasure T) (n : ℕ) :=
  ∫ y, (∫ x,addedPortRead hk P u x y ∂ν.toMeasure) ∂Measure.pi (fun _ : Fin n => μ.toMeasure)

def compactSignedPort (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    (μ ν : ProbabilityMeasure T) (n : ℕ) :=
  compactConditionalPort hk P u μ ν n-compactConditionalPort hk P u μ μ n

omit [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] in
private theorem compact_put_word {n : ℕ} (p : T → Letter k)
    (s : Fin (n+1)) (x : T) (y : Fin n → T) :
    Channel.Z (oldWord p (@Fin.insertNth n (fun _ => T) s x y)) =
      Channel.Z (p x::oldWord p y) := by
  unfold oldWord Channel.Z
  rw [E_move_index _ s]
  simp [Function.comp_def]

theorem actual_compact_added_port (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    {n : ℕ} (s : Fin (n+1)) (x : T) (y : Fin n → T) :
    compactStarRead hk P u (n+1) (@Fin.insertNth n (fun _ => T) s x y)=
      addedPortRead hk P u x y := by
  change entropyMass (Channel.Z (oldWord P.letter (@Fin.insertNth n (fun _ => T) s x y))/
    Channel.Z (oldWord (symmetricFamily hk u).letter (@Fin.insertNth n (fun _ => T) s x y))) = _
  simp only [compact_put_word,addedPortRead]

theorem actual_compact_which_port (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    (μ ν : ProbabilityMeasure T) (n : ℕ) :
    markedResponse (continuousCondRead μ ν (compactStarRead hk P u (n+1))) selectorOrigin selectorVelocity =
      (n+1:ℝ)*compactSignedPort hk P u μ ν n := by
  rw [selector_derivative_one_mark]
  have h (s : Fin (n+1)) :
    continuousCondRead μ ν (compactStarRead hk P u (n+1)) (oneSelector s)-
      continuousCondRead μ ν (compactStarRead hk P u (n+1)) (fun _ => false)=
    compactSignedPort hk P u μ ν n := by
    rw [oneSelector,selected_physical_port,selected_false_port μ ν _ s]
    simp [actual_compact_added_port,twoLaws,compactSignedPort,compactConditionalPort]
  simp_rw [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem actual_compact_regular_marked (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    (μ ν : ProbabilityMeasure T) (n : ℕ) :
    HasDerivWithinAt
      (fun t => ∫ x,compactStarRead hk P u (n+1) x
        ∂Measure.pi (fun _ : Fin (n+1) => (selectorLaw (selectorSegment t) (twoLaws μ ν)).toMeasure))
      ((n+1:ℝ)*compactSignedPort hk P u μ ν n) (Set.Icc (0:ℝ) 1) 0 := by
  rw [← actual_compact_which_port hk P u μ ν n]
  simpa only [zero_mul,add_zero] using (response_deriv (continuousCondRead μ ν (compactStarRead hk P u (n+1)))
    selectorOrigin selectorVelocity 0).hasDerivWithinAt.congr
      (fun t ht => compact_selector_polynomial μ ν _ ht)
      (compact_selector_polynomial μ ν _ (by norm_num))

theorem actual_compact_ER_marked (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    (μ ν : ProbabilityMeasure T) {d : ℝ} (hd : 0≤d) :
    HasDerivWithinAt (continuousSelectorPoisson d μ ν (compactStarRead hk P u))
      (d*(∑' n,poissonMass d n*compactSignedPort hk P u μ ν n)) (Set.Icc (0:ℝ) 1) 0 := by
  have H := compact_selector_poisson_joint μ ν (compactStarRead hk P u) hd
    (by norm_num) (by norm_num) (compact_star_envelope hk P u)
  have h₀ : markedResponse (continuousCondRead μ ν (compactStarRead hk P u 0)) selectorOrigin selectorVelocity=0 :=
    by simp [markedResponse]
  have hs := (hasSum_nat_add_iff' 1).mpr H.2.hasSum
  simp only [sum_range_one,h₀,mul_zero,sub_zero] at hs
  have he : (∑' n,poissonMass d n*
       markedResponse (continuousCondRead μ ν (compactStarRead hk P u n)) selectorOrigin selectorVelocity) =
      d*(∑' n,poissonMass d n*compactSignedPort hk P u μ ν n) := calc
    _ = (∑' n,poissonMass d (n+1)*markedResponse (continuousCondRead μ ν
      (compactStarRead hk P u (n+1))) selectorOrigin selectorVelocity) := hs.tsum_eq.symm
    _ = (∑' n,poissonMass d (n+1)*((n:ℝ)+1)*compactSignedPort hk P u μ ν n) := by
      apply tsum_congr
      intro n
      rw [actual_compact_which_port]
      ring
    _ = _ := degree_mark_poisson_shift d _
  rw [← he]
  exact H.1

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.actual_compact_regular_marked
#print axioms Response.ERLower.QRSColour.actual_compact_ER_marked