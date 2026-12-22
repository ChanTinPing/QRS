module

public import CriticalQueryPhysicalPairReplay
@[expose] public section

/-! Endpoint result for literal pairs of vertices of the fixed count
forest. The only path input is row feasibility of the exact replay:
neither a walk coupling premise nor unproved preservation of host
labels is required. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem protected_pair_before_cut
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (A : PairArms V) (j : List (IntegerAction W)→IntegerAction W→Option (Bool×ℕ))
    (d : V) (D loss : ℝ) (cut : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (hc : h.length≤cut) :
    protectedPairHistory G T W A (fun p a=>if cut≤p.length then j p a else none) d D loss h=A := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    obtain ⟨a,z⟩:=x
    have hc' : h.length < cut := by simpa only [List.length_cons] using! hc
    have hn : ¬cut≤(h.map Prod.fst).length := by simpa only [List.length_map] using not_le_of_gt hc'
    simp only [protectedPairHistory,ite_eq_right hn,pairPhysicalSlot_empty]
    exact ih hc'.le

omit [DecidableEq V] in
theorem mean_congr_positive_atom {Z : Type*} [Fintype Z] (Q : FiniteLaw Z) (f g : Z→ℝ)
    (h : ∀ z,0<Q.mass z→f z=g z) :
    pathMean Q f=pathMean Q g := by
  unfold pathMean
  apply sum_congr rfl
  intro z _
  by_cases hz : 0<Q.mass z
  · rw [h z hz]
  · rw [le_antisymm (not_lt.mp hz) (Q.nonneg z),zero_mul,zero_mul]

theorem probability_zero_on_positive_atoms {Z : Type*} [Fintype Z] (Q : FiniteLaw Z) (e : Z→Prop)
    (h : ∀ z,0<Q.mass z→¬e z) :
    probability Q e=0 := by
  classical
  rw [probability_eq_pathMean_indicator,mean_congr_positive_atom Q _ (fun _=>0) (fun z hz=>ite_eq_right (h z hz))]
  simp [pathMean]

theorem actual_fixed_fifo_literal_pair_raw_rate
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (hNear : ∀ x,(neighbors G x).Nonempty)
    (hN : 1<(Fintype.card V:ℝ)) (hD : 0<forestActualMeanDegree (univ : Finset V) G)
    (hmin : ∀ x,forestActualMeanDegree (univ : Finset V) G/2≤degreeReal G x)
    (hmax : ∀ x,degreeReal G x≤2*forestActualMeanDegree (univ : Finset V) G)
    (δ : ℝ) (hδ : 0≤δ) (hOp : forestSpectralOpOK (univ : Finset V) G δ)
    (codeCap room loss ε : ℝ) (hCap : 0≤codeCap)
    (hcode : ∀ x y,codegreeOff G x y≤codeCap) (hR : 0<room) (hLoss : 0≤loss) (hε : 0≤ε)
    (d : V) (n : ℕ) (a : Path (IntegerAction W) n) (h : List (IntegerAction W×OrderedArrival W V))
    {F : AbstractOrdinalFIFO} {l r : ℕ}
    (L : OrdinalAncestryChain F l) (R : OrdinalAncestryChain F r)
    (hDisj : ∀ i j,L.vertex i≠R.vertex j)
    (hF : F=ordinalFromCounts (finalHistory n (h.map Prod.fst) a))
    (hL : L.vertex 0 < (ordinalFromCounts (h.map Prod.fst)).known)
    (hR' : R.vertex 0 < (ordinalFromCounts (h.map Prod.fst)).known)
    (hEL : L.vertex (Fin.last l) < F.known) (hER : R.vertex (Fin.last r) < F.known)
    (hOK : ∀ z,0<(orderedFixedReferenceCounts G T W n h a).mass z→
      fixedPairReplayCertified G T W d room loss n h a z)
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
    |pathMean Q (fun z=>codegreeOff G ((labels z).getD (L.vertex (Fin.last l)) d)
      ((labels z).getD (R.vertex (Fin.last r)) d)/D)-D/(N-1)|≤
      (2*codeCap/D)*((loss/room)*(C.remaining:ℝ))+
      (8*(2*ε+ε^2)+12*Real.sqrt v+v)*D/N+1/N+D/(N*(N-1)) := by
  dsimp only
  let κ := h.length
  let A := ordinalPairView L R (ordinalFromCounts (h.map Prod.fst)).known (chronologicalOrderedBirths h) d
  let j : List (IntegerAction W)→IntegerAction W→Option (Bool×ℕ) :=
    fun p a=>if κ≤p.length then ordinalPairSchedule L R p a else none
  let C := protectedPairHistory G T W A j d room loss
  let Q := orderedFixedReferenceCounts G T W n h a
  let labels := fun z=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a z))
  let C' := fun z=>C (finalHistory n h (zipCountLabels n a z))
  let D := forestActualMeanDegree (univ : Finset V) G
  have hA : C h=A := protected_pair_before_cut G T W A (ordinalPairSchedule L R) d room loss κ h le_rfl
  have hFull (z : Path (OrderedArrival W V) n) (hz : 0<Q.mass z) :
      C' z=⟨(labels z).getD (L.vertex (Fin.last l)) d,(labels z).getD (R.vertex (Fin.last r)) d,0,0⟩ := by
    have H := fixed_pair_replay_protected_view G T W A d room loss L R hDisj κ n h a z hF le_rfl
      hL hR' (hOK z hz) hA
    exact H.trans (ordinal_pair_full_path_view L R F.known (labels z) d hEL hER)
  have hz : probability Q (fun z=>(C' z).remaining≠0)=0 := by
    apply probability_zero_on_positive_atoms Q
    intro z hp
    rw [hFull z hp]
    exact not_not_intro rfl
  have hEq : pathMean Q (fun z=>codegreeOff G (C' z).left (C' z).right/D)=
      pathMean Q (fun z=>codegreeOff G ((labels z).getD (L.vertex (Fin.last l)) d)
        ((labels z).getD (R.vertex (Fin.last r)) d)/D) := by
    apply mean_congr_positive_atom
    intro z hp
    rw [hFull z hp]
  have hε' : let v := terminalRelativeDegreeVariance G
             let N := (Fintype.card V:ℝ)
             let ω := Real.sqrt (12*(Real.sqrt δ/D)^2+18*v)
             ω^(C h).leftSteps*(2*N)≤ε ∧ ω^(C h).rightSteps*(2*N)≤ε := by
    rw [hA]
    exact he
  have E := protected_physical_raw_rate_from_fixed_counts G T W hNear hN hD hmin hmax δ hδ hOp
    codeCap room loss ε hCap hcode hR hLoss hε A j d n a h hε'
  dsimp only at E
  change |pathMean Q (fun z=>codegreeOff G (C' z).left (C' z).right/D)-_|≤
    (2*codeCap/D)*((loss/room)*((C h).remaining:ℝ)+probability Q (fun z=>(C' z).remaining≠0))+_+_+_ at E
  rw [hz,add_zero,hA,hEq] at E
  exact E

#print axioms actual_fixed_fifo_literal_pair_raw_rate
end
end JSP960.CriticalQuery.FixedSample
