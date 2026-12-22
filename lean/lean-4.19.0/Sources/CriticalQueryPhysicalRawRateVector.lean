module

public import CriticalQueryPhysicalPairGlobal
public import CriticalQueryFrozenRawDelayedTV
@[expose] public section

/-! The actual endpoint law supplies the entire conditional hazard vector.
The cut is fixed by the abstract count script; earlier raw marks can be
included in its fine record without affecting this expectation. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V E H Y : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [Fintype H] [Fintype Y]

structure FixedRawHostWindow (G : SimpleGraph V) [DecidableRel G.Adj] where
  r : ℕ
  cap : ℕ
  K : ℕ
  Δ : ℕ
  B : ℕ
  spectral : ℝ
  spectral_nonneg : 0≤spectral
  spectral_bound : forestSpectralOpOK (univ : Finset V) G spectral
  card_gt_one : 1<(Fintype.card V:ℝ)
  nonemptyRow : ∀ x,(neighbors G x).Nonempty
  mean_pos : 0<forestActualMeanDegree (univ : Finset V) G
  mean_min : ∀ x,forestActualMeanDegree (univ : Finset V) G/2≤degreeReal G x
  mean_max : ∀ x,degreeReal G x≤2*forestActualMeanDegree (univ : Finset V) G
  quota : K*(cap+1)≤r
  codegrees : ∀ x y,x≠y→codegreeOff G x y≤(B:ℝ)
  degrees : ∀ x,(neighbors G x).card≤Δ
  enoughFresh : ∀ x,cap+K*B+K≤(neighbors G x).card
  hostSize : r+(K*Δ+K)+Δ≤Fintype.card V

def FixedRawHostWindow.mean (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  forestActualMeanDegree (univ : Finset V) G

def FixedRawHostWindow.ω (G : SimpleGraph V) [DecidableRel G.Adj] (W : FixedRawHostWindow G) : ℝ :=
  Real.sqrt (12*(Real.sqrt W.spectral/FixedRawHostWindow.mean G)^2+18*terminalRelativeDegreeVariance G)

def FixedRawHostWindow.rateBill (G : SimpleGraph V) [DecidableRel G.Adj] (W : FixedRawHostWindow G)
    (S : ℕ) (ε : ℝ) : ℝ :=
  let D := FixedRawHostWindow.mean G
  let N := (Fintype.card V:ℝ)
  let v := terminalRelativeDegreeVariance G
  (2*(W.B:ℝ)/D)*((((W.K*W.B+W.K:ℕ):ℝ)/(D/2))*(S:ℝ))+
    (8*(2*ε+ε^2)+12*Real.sqrt v+v)*D/N+1/N+D/(N*(N-1))

structure RawEndpointPlan
    (F : AbstractOrdinalFIFO) (known : ℕ) (S : ℕ) (ω ε N : ℝ) where
  l : ℕ
  r : ℕ
  L : OrdinalAncestryChain F l
  R : OrdinalAncestryChain F r
  disjoint : ∀ i j,L.vertex i≠R.vertex j
  leftBefore : L.vertex 0 < known
  rightBefore : R.vertex 0 < known
  leftAfter : L.vertex (Fin.last l) < F.known
  rightAfter : R.vertex (Fin.last r) < F.known
  steps : (l-ordinalChainProgress L known)+(r-ordinalChainProgress R known)≤S
  mix : ω^(l-ordinalChainProgress L known)*(2*N)≤ε ∧
    ω^(r-ordinalChainProgress R known)*(2*N)≤ε

omit [Fintype V] [DecidableEq V] in
def RawEndpointPlan.eval {F : AbstractOrdinalFIFO} {known S : ℕ} {ω ε N : ℝ}
    (e : RawEndpointPlan F known S ω ε N) (d : V) (labels : List V) : V×V :=
  (labels.getD (e.L.vertex (Fin.last e.l)) d,labels.getD (e.R.vertex (Fin.last e.r)) d)

theorem actual_fifo_rate_vector_fixed_cut
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (n S : ℕ) (ε : ℝ) (hε : 0≤ε)
    (a : Path (IntegerAction W) n)
    (hL : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length+n≤Wh.K)
    (hAct : ordinalCountScriptGood Wh.cap n (h.map Prod.fst) a)
    (es : E→RawEndpointPlan (ordinalFromCounts (finalHistory n (h.map Prod.fst) a))
       (ordinalFromCounts (h.map Prod.fst)).known S (FixedRawHostWindow.ω G Wh) ε (Fintype.card V:ℝ)) :
    let D := FixedRawHostWindow.mean G
    let Q := orderedFixedReferenceCounts G T W n h a
    let labels := fun z=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a z))
    let v := fun z e=>codegreeOff G ((es e).eval d (labels z)).1 ((es e).eval d (labels z)).2/D
    hazardL1 (hazardMean Q v) (fun _=>D/((Fintype.card V:ℝ)-1)) ≤
      (Fintype.card E:ℝ)*FixedRawHostWindow.rateBill G Wh S ε := by
  dsimp only
  let D := FixedRawHostWindow.mean G
  have hD := Wh.mean_pos
  unfold hazardL1
  have hv : ∀ e : E, _ := fun e => actual_fifo_raw_rate_from_numerical_fixed_count G T W
    Wh.nonemptyRow Wh.card_gt_one hD Wh.mean_min Wh.mean_max Wh.spectral Wh.spectral_nonneg Wh.spectral_bound
    d Wh.r Wh.cap Wh.K Wh.Δ Wh.B (D/2) ε (half_pos hD) hε Wh.quota
    Wh.codegrees Wh.degrees Wh.enoughFresh Wh.mean_min Wh.hostSize n a h hL hLen hAct
    (es e).L (es e).R (es e).disjoint rfl (es e).leftBefore (es e).rightBefore
    (es e).leftAfter (es e).rightAfter (es e).mix
  calc
    _≤∑ _e : E,FixedRawHostWindow.rateBill G Wh S ε := by
      apply sum_le_sum
      intro e _
      have hh := hv e
      have hRem := (Nat.cast_le (α:=ℝ)).mpr (es e).steps
      change ((ordinalPairView (es e).L (es e).R (ordinalFromCounts (h.map Prod.fst)).known
         (chronologicalOrderedBirths h) d).remaining:ℝ)≤S at hRem
      apply hh.trans
      unfold FixedRawHostWindow.rateBill
      apply add_le_add_left _ _
      apply add_le_add_left _ _
      apply add_le_add_left _ _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hd : 0<D := hD
      have hm : 0<FixedRawHostWindow.mean G := hD
      exact mul_le_mul_of_nonneg_left hRem (by positivity)
    _=_ := by simp only [sum_const,card_univ,nsmul_eq_mul]

#print axioms actual_fifo_rate_vector_fixed_cut
end
end JSP960.CriticalQuery.FixedSample
