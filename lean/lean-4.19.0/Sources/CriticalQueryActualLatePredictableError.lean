module

public import CriticalQueryActualLateTallyTelescope
public import CriticalQueryActualLateCountDriftBounds
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def actualLateFixedPredictableError (N D t : ℝ) (r K C B : ℕ) : ℝ :=
  let p := D/(N-1)
  (r:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*C)+
    ((K*(C+1):ℕ):ℝ)*p+((r:ℝ)*D)/(N*(N-1))+
    2*((r:ℝ)/N)*((K*B+K:ℕ):ℝ)

theorem actual_late_deterministic_error_at_pop
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (hW : Wh.cap≤W+2) (hC : 0<Wh.cap)
    (D t b e : ℝ) (hN : 1<(Fintype.card V:ℝ)) (hD : 0<D) (ht : 0≤t) (hb : 0≤b)
    (hp : 0<D/((Fintype.card V:ℝ)-1)) (hp1 : D/((Fintype.card V:ℝ)-1)<1)
    (f : V→ℝ) (s : ℕ)
    (hPot : ∀ y,|finitePotential G ((Wh.r:ℝ)/Fintype.card V) f s y|≤b)
    (hRem : ∀ y,|(hostStep G ((Wh.r:ℝ)/Fintype.card V))^[s] f y|≤e)
    (h : List (IntegerAction W×OrderedArrival W V)) (k : Fin (W+3)) (z : OrderedArrival W V)
    (x : V) (xs : List V) (hNow : (orderedFineCursor G T W h).state.queue.current=x::xs)
    (hi : literalLatePhysicalInvariant G Wh T W d h) (hK : h.length<Wh.K)
    (ha : 0<(cappedIntegerReference (D/((Fintype.card V:ℝ)-1)) hp hp1 Wh.cap
      (literalReferenceRemaining Wh.r) (h.map Prod.fst)).mass (some k)) :
    let N : ℝ := Fintype.card V
    let p := D/(N-1)
    let p0 := (Wh.r:ℝ)/N
    let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
      cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
    |literalLateDeterministicError G T W p0 f s L h (some k,z)|≤
      b*(actualLateFixedPredictableError N D t Wh.r Wh.K Wh.cap Wh.B+
        p0*|degreeReal G x-D|)+e := by
  let N : ℝ := Fintype.card V
  let p := D/(N-1)
  let p0 := (Wh.r:ℝ)/N
  let U := orderedFineCursor G T W h
  let B := hostHits G x U.state.unseen
  let I := (ordinalFromCounts (h.map Prod.fst)).known
  let u := Wh.r-I
  let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let g := finitePotential G p0 f s
  have hA := literal_reference_support_good Wh.r Wh.cap p hp hp1 (h.map Prod.fst) (some k) ha
  have hF := pair_replay_ledger_forces_feasible G T W d Wh.r Wh.cap Wh.K Wh.Δ Wh.B 0 h (some k) hi.1 hA
    hK Wh.quota Wh.codegrees Wh.degrees Wh.enoughFresh (fun _=>Nat.cast_nonneg _) Wh.hostSize
  simp only [ordinalCountFeasible,hNow] at hF
  have hFull := Wh.enoughFresh x
  have hFull' : ((Wh.cap+Wh.K*Wh.B+Wh.K:ℕ):ℝ)≤((neighbors G x).card:ℝ) := by
    exact_mod_cast hFull
  have hWrong : 0<(B.card:ℝ) := by
    push_cast at hFull'
    have hC' : 0<(Wh.cap:ℝ) := by exact_mod_cast hC
    have hLoss := hF.2.2.2.2
    push_cast at hLoss
    exact (show 0<((hostHits G x U.state.unseen).card:ℝ) by
      linarith only [hC',hFull',hLoss])
  have hRoom : B.Nonempty := card_pos.mp (by exact_mod_cast hWrong)
  have hKnown : I≤Wh.r := by
    have hQ := hi.2.1
    change U.quota+I=Wh.r at hQ
    omega
  have hIB : (I:ℝ)≤((Wh.K*(Wh.cap+1):ℕ):ℝ) := by
    have hQ := hi.2.1
    have hLo := hi.1.quotaLower
    change U.quota+I=Wh.r at hQ
    change Wh.r≤U.quota+h.length*(Wh.cap+1) at hLo
    have hLe := Nat.mul_le_mul_right (Wh.cap+1) hK.le
    exact_mod_cast (show I≤Wh.K*(Wh.cap+1) by omega)
  have hSub : B⊆neighbors G x := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  have hCardLoss : (neighbors G x\B).card=((neighbors G x).card-B.card) := card_sdiff_of_subset hSub
  have hLoss : (((neighbors G x\B).card:ℕ):ℝ)≤((Wh.K*Wh.B+Wh.K:ℕ):ℝ) := by
    rw [hCardLoss,Nat.cast_sub (card_le_card hSub)]
    exact hF.2.2.2.2
  have hTr := literal_reference_truncation_scalar_uniform Wh.r u Wh.cap p t hp.le ht (Nat.sub_le _ _)
  have hm := actual_adaptive_late_lift_signed_score_bias G T W Wh.r Wh.cap h x xs hNow hRoom hKnown
      d D hN hD hp hp1 hW t b ht hb g hPot hi.1.aligned
  change |liftedPrescribedCountMean (L (h.map Prod.fst))/(B.card:ℝ)*scoreSum g B-hostStep G p0 g x|≤_ at hm
  dsimp only
  unfold literalLateDeterministicError
  simp only [hNow]
  change |(liftedPrescribedCountMean (L (h.map Prod.fst))/(B.card:ℝ)*scoreSum g B-hostStep G p0 g x)+
      (hostStep G p0)^[s] f x|≤b*(actualLateFixedPredictableError N D t Wh.r Wh.K Wh.cap Wh.B+
      p0*|degreeReal G x-D|)+e
  apply (abs_add_le _ _).trans
  apply add_le_add _ (hRem x)
  apply hm.trans
  apply mul_le_mul_of_nonneg_left _ hb
  unfold actualLateFixedPredictableError
  dsimp only
  have hp0 : 0≤p0 := by dsimp [p0]; positivity
  linarith only [hTr,mul_le_mul_of_nonneg_right hIB hp.le,
    mul_le_mul_of_nonneg_left hLoss (show 0≤2*p0 by positivity)]

#print axioms actual_late_deterministic_error_at_pop
end
end JSP960.CriticalQuery.FixedSample
