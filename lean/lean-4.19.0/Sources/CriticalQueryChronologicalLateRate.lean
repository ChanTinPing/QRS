module

public import CriticalQueryLateSignedDenominator
public import CriticalQuerySignedMeanIdentity
@[expose] public section

/-! The actual current physical rate of a supported chronological pop.
Nothing here assumes a graph drawn from an iid comparison model. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {K : ℕ}

theorem ordered_actual_chronology_late_rate
    (C : TrueChronology G univ S K) (x0 : V) (i : ℕ)
    (hi : i∈C.popIndices) (D B k : ℝ)
    (hN : 0<(Fintype.card V:ℝ)-1)
    (hu : 0<((C.state i).unseen.card:ℝ))
    (hk : 0≤k) (hRatio : k/((C.state i).unseen.card:ℝ)≤B) :
    let n : ℝ := Fintype.card V
    let d := degreeReal G (C.parent x0 i)
    let j : ℝ := (C.state i).processed.card
    let N : ℝ := (C.state i).unseen.card
    let m : ℝ := (hostHits G (C.parent x0 i) (C.state i).unseen).card
    let p := D/(n-1)
    let pair := (ordinaryRawCode C x0 i:ℝ)-j*(D^2/n)
    let seenError := n-N-D*j
    let old : ℝ := C.oldCount x0 i
    let root : ℝ := newlyForcedLoss C x0 i
    (m*(k/N)-k*p)^2 ≤ B^2*7*((d-D)^2+p^2+pair^2+old^2+root^2+
      (j*(p*D-D^2/n))^2+(p*seenError)^2) := by
  dsimp only
  let n : ℝ := Fintype.card V
  let d := degreeReal G (C.parent x0 i)
  let j : ℝ := (C.state i).processed.card
  let N : ℝ := (C.state i).unseen.card
  let m : ℝ := (hostHits G (C.parent x0 i) (C.state i).unseen).card
  let pair := (ordinaryRawCode C x0 i:ℝ)-j*(D^2/n)
  let seenError := n-N-D*j
  let old : ℝ := C.oldCount x0 i
  let root : ℝ := newlyForcedLoss C x0 i
  have hRow₀ := ordinary_new_neighbors_exact C x0 i hi
  have hRow : m=d-(j*(D^2/n)+pair)+old-root := by
    change m=d-(ordinaryRawCode C x0 i:ℝ)+old-root at hRow₀
    dsimp only [pair]
    linarith
  have hPop : N=n-D*j-seenError := by dsimp only [seenError]; ring
  have hn : n≠1 := fun h=>lt_irrefl (0:ℝ) (show 0<0 from by simpa only [n,h,sub_self] using hN)
  exact calibrated_late_query_rate_squared n D j d m N B k pair old root seenError hn hu hk hRatio hRow hPop

#print axioms ordered_actual_chronology_late_rate
end
end JSP960.CriticalQuery.FixedSample

