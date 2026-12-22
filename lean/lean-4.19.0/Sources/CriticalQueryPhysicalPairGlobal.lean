module

public import CriticalQueryPhysicalPairLedgerAdvance
@[expose] public section

/-! Frozen good count scripts and deterministic host inequalities already
imply the full physical replay certificate on every positive atom. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def ordinalCountScriptGood {W : ℕ} (cap : ℕ) :
    (n : ℕ)→List (IntegerAction W)→Path (IntegerAction W) n→Prop
  | 0,_,_ => True
  | n+1,h,a => ordinalCountActionGood (ordinalFromCounts h) cap a.1 ∧
      ordinalCountScriptGood cap n (a.1::h) a.2

theorem good_fixed_counts_certify_every_physical_atom
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (d : V) (r cap K Δ B : ℕ) (D : ℝ)
    (hBudget : K*(cap+1)≤r)
    (hB : ∀ x y,x≠y→codegreeOff G x y≤(B:ℝ))
    (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hDeg : ∀ x,cap+K*B+K≤(neighbors G x).card)
    (hD : ∀ x,D≤((neighbors G x).card:ℝ))
    (hHost : r+(K*Δ+K)+Δ≤Fintype.card V)
    (n : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (a : Path (IntegerAction W) n) (z : Path (OrderedArrival W V) n)
    (hL : PairReplayLedger G T W d r cap h)
    (hLen : h.length+n≤K)
    (hA : ordinalCountScriptGood cap n (h.map Prod.fst) a)
    (hz : 0<(orderedFixedReferenceCounts G T W n h a).mass z) :
    fixedPairReplayCertified G T W d D ((K*B+K:ℕ):ℝ) n h a z ∧
      PairReplayLedger G T W d r cap (finalHistory n h (zipCountLabels n a z)) := by
  induction n generalizing h with
  | zero => exact ⟨True.intro,hL⟩
  | succ n ih =>
    have hL' : h.length < K := by omega
    have hFeas := pair_replay_ledger_forces_feasible G T W d r cap K Δ B D h a.1 hL hA.1 hL'
      hBudget hB hΔ hDeg hD hHost
    let P := orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a.1
    let Q := orderedFixedReferenceCounts G T W n ((a.1,z.1)::h) a.2
    change 0<P.mass z.1*Q.mass z.2 at hz
    have hPos := pos_of_mul_pos_left hz (Q.nonneg z.2)
    have hT := positive_fixed_count_advances_replay_ledger G T W d D ((K*B+K:ℕ):ℝ)
      r cap h a.1 z.1 hL hA.1 hFeas hPos
    have H := ih ((a.1,z.1)::h) a.2 z.2 hT.2 (by simp only [List.length_cons]; omega)
        hA.2 (pos_of_mul_pos_right hz (P.nonneg z.1))
    exact ⟨⟨hT.1,H.1⟩,H.2⟩

/-- No assumed replay geometry remains: compare literal endpoints of the
two protected paths, conditional on the actual frozen count script. -/
theorem actual_fifo_raw_rate_from_numerical_fixed_count
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (hNear : ∀ x,(neighbors G x).Nonempty)
    (hN : 1<(Fintype.card V:ℝ)) (hD : 0<forestActualMeanDegree (univ : Finset V) G)
    (hmin : ∀ x,forestActualMeanDegree (univ : Finset V) G/2≤degreeReal G x)
    (hmax : ∀ x,degreeReal G x≤2*forestActualMeanDegree (univ : Finset V) G)
    (δ : ℝ) (hδ : 0≤δ) (hOp : forestSpectralOpOK (univ : Finset V) G δ)
    (d : V) (r cap K Δ B : ℕ) (room ε : ℝ) (hR : 0<room) (hε : 0≤ε)
    (hBudget : K*(cap+1)≤r)
    (hB : ∀ x y,x≠y→codegreeOff G x y≤(B:ℝ))
    (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hDeg : ∀ x,cap+K*B+K≤(neighbors G x).card)
    (hRoom : ∀ x,room≤((neighbors G x).card:ℝ))
    (hHost : r+(K*Δ+K)+Δ≤Fintype.card V)
    (n : ℕ) (a : Path (IntegerAction W) n) (h : List (IntegerAction W×OrderedArrival W V))
    (hL : PairReplayLedger G T W d r cap h)
    (hLen : h.length+n≤K)
    (hA : ordinalCountScriptGood cap n (h.map Prod.fst) a)
    {F : AbstractOrdinalFIFO} {ℓ s : ℕ}
    (L : OrdinalAncestryChain F ℓ) (R : OrdinalAncestryChain F s)
    (hDisj : ∀ i j,L.vertex i≠R.vertex j)
    (hF : F=ordinalFromCounts (finalHistory n (h.map Prod.fst) a))
    (hVL : L.vertex 0 < (ordinalFromCounts (h.map Prod.fst)).known)
    (hVR : R.vertex 0 < (ordinalFromCounts (h.map Prod.fst)).known)
    (hEL : L.vertex (Fin.last ℓ) < F.known) (hER : R.vertex (Fin.last s) < F.known)
    (he : let N := (Fintype.card V:ℝ)
          let D := forestActualMeanDegree (univ : Finset V) G
          let ω := Real.sqrt (12*(Real.sqrt δ/D)^2+18*terminalRelativeDegreeVariance G)
          let C := ordinalPairView L R (ordinalFromCounts (h.map Prod.fst)).known (chronologicalOrderedBirths h) d
          ω^C.leftSteps*(2*N)≤ε ∧ ω^C.rightSteps*(2*N)≤ε) :
    let Q := orderedFixedReferenceCounts G T W n h a
    let labels := fun z=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a z))
    let N := (Fintype.card V:ℝ)
    let D := forestActualMeanDegree (univ : Finset V) G
    let v := terminalRelativeDegreeVariance G
    let C := ordinalPairView L R (ordinalFromCounts (h.map Prod.fst)).known (chronologicalOrderedBirths h) d
    |pathMean Q (fun z=>codegreeOff G ((labels z).getD (L.vertex (Fin.last ℓ)) d)
      ((labels z).getD (R.vertex (Fin.last s)) d)/D)-D/(N-1)|≤
      (2*(B:ℝ)/D)*((((K*B+K:ℕ):ℝ)/room)*(C.remaining:ℝ))+
      (8*(2*ε+ε^2)+12*Real.sqrt v+v)*D/N+1/N+D/(N*(N-1)) := by
  apply actual_fixed_fifo_literal_pair_raw_rate G T W hNear hN hD hmin hmax δ hδ hOp
    B room ((K*B+K:ℕ):ℝ) ε (by positivity) _ hR (by positivity) hε d n a h
    L R hDisj hF hVL hVR hEL hER _ he
  · intro x y
    by_cases hxy : x=y
    · simp only [codegreeOff,ite_eq_left hxy]
      positivity
    · exact hB x y hxy
  · intro z hz
    exact (good_fixed_counts_certify_every_physical_atom G T W d r cap K Δ B room
      hBudget hB hΔ hDeg hRoom hHost n h a z hL hLen hA hz).1

#print axioms good_fixed_counts_certify_every_physical_atom
#print axioms actual_fifo_raw_rate_from_numerical_fixed_count
end
end JSP960.CriticalQuery.FixedSample
