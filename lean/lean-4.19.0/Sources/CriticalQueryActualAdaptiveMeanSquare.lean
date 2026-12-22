module

public import CriticalQueryActualExactQuota
public import CriticalQueryChronologicalLateRate
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def physicalForcedNeighborLoss (G : SimpleGraph V) [DecidableRel G.Adj] (D R : Finset V) (x : V) : ℕ :=
  ((neighbors G x∩R)\neighborUnion G univ D).card

theorem host_new_row_signed_depletion
    (G : SimpleGraph V) [DecidableRel G.Adj] (D R : Finset V) (x : V) (hX : x∉D) :
    ((hostHits G x (actualUnseen G univ D R)).card:ℝ)=
      degreeReal G x-(∑ y∈D,codegreeOff G y x)+
        (TrueChronology.oldHistoryLoss G univ D x:ℝ)-(physicalForcedNeighborLoss G D R x:ℝ) := by
  let B := neighbors G x
  have hFilter : B∩neighborUnion G univ D=B.filter (fun z=>1≤hitsNat G D z) := by
    ext z
    simp only [mem_inter,mem_filter]
    constructor
    · rintro ⟨hx,hv⟩
      obtain ⟨y,hy,hw⟩:=mem_biUnion.mp hv
      exact ⟨hx,one_le_card.mpr ⟨y,mem_filter.mpr ⟨hy,(mem_filter.mp hw).2.symm⟩⟩⟩
    · rintro ⟨hx,hN⟩
      obtain ⟨y,hy⟩:=one_le_card.mp hN
      exact ⟨hx,mem_biUnion.mpr ⟨y,(mem_filter.mp hy).1,
        mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).2.symm⟩⟩⟩
  have hCode : (∑ y∈D,codegreeOff G y x)=((∑ y∈D,(hostHits G y B).card:ℕ):ℝ) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro y hy
    have hn : y≠x := fun he=>hX (he ▸ hy)
    exact ite_eq_right hn
  have he := exact_fresh_depletion G univ D R x
  change (hostHits G x (actualUnseen G univ D R)).card+
      (∑ y∈D,(hostHits G y B).card)+physicalForcedNeighborLoss G D R x =
        B.card+((∑ y∈D,(hostHits G y B).card)-(B∩neighborUnion G univ D).card) at he
  rw [←twoStep_incidence G B D,hFilter] at he
  change (hostHits G x (actualUnseen G univ D R)).card+
      (∑ z∈B,hitsNat G D z)+physicalForcedNeighborLoss G D R x=
        B.card+TrueChronology.oldHistoryLoss G univ D x at he
  rw [show (∑ z∈B,hitsNat G D z)=(∑ y∈D,(hostHits G y B).card) from twoStep_incidence G B D] at he
  have hs := congrArg (fun n : ℕ=>(n:ℝ)) he
  push_cast at hs
  change ((hostHits G x (actualUnseen G univ D R)).card:ℝ)=
    (B.card:ℝ)-(∑ y∈D,codegreeOff G y x)+(TrueChronology.oldHistoryLoss G univ D x:ℝ)-
      (physicalForcedNeighborLoss G D R x:ℝ)
  rw [hCode,Nat.cast_sum]
  linarith only [hs]

theorem actual_adaptive_reference_mean_square
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W r C : ℕ) (d : V) (h : List (IntegerAction W×OrderedArrival W V))
    (hLedger : PairReplayLedger G T W d r C h)
    (x : V) (xs : List V) (hNow : (orderedFineCursor G T W h).state.queue.current=x::xs)
    (D L : ℝ) (hN : 1<(Fintype.card V:ℝ))
    (hU : 0<((orderedFineCursor G T W h).state.unseen.card:ℝ))
    (hR : ((orderedFineCursor G T W h).quota:ℝ)/(orderedFineCursor G T W h).state.unseen.card≤L) :
    let S := orderedFineCursor G T W h
    let n : ℝ := Fintype.card V
    let j : ℝ := S.state.processed.card
    let N : ℝ := S.state.unseen.card
    let m : ℝ := (hostHits G x S.state.unseen).card
    let k : ℝ := S.quota
    let p := D/(n-1)
    let pair := (∑ y∈S.state.processed,codegreeOff G y x)-j*(D^2/n)
    let seen := n-N-D*j
    let old : ℝ := TrueChronology.oldHistoryLoss G univ S.state.processed x
    let root : ℝ := physicalForcedNeighborLoss G S.state.processed S.state.roots x
    (m*(k/N)-k*p)^2≤L^2*7*((degreeReal G x-D)^2+p^2+pair^2+old^2+root^2+
      (j*(p*D-D^2/n))^2+(p*seen)^2) := by
  dsimp only
  let S := orderedFineCursor G T W h
  let n : ℝ := Fintype.card V
  let j : ℝ := S.state.processed.card
  let N : ℝ := S.state.unseen.card
  let m : ℝ := (hostHits G x S.state.unseen).card
  let k : ℝ := S.quota
  let p := D/(n-1)
  let pair := (∑ y∈S.state.processed,codegreeOff G y x)-j*(D^2/n)
  let seen := n-N-D*j
  let old : ℝ := TrueChronology.oldHistoryLoss G univ S.state.processed x
  let root : ℝ := physicalForcedNeighborLoss G S.state.processed S.state.roots x
  have hX : x∉S.state.processed := by
    have hh : x∈oldActive S.state := by
      change S.state.queue.current=x::xs at hNow
      simp [oldActive,active,hNow]
    exact disjoint_left.mp hLedger.live.2.2.2.1 hh
  have hD := host_new_row_signed_depletion G S.state.processed S.state.roots x hX
  rw [←hLedger.unseen] at hD
  have hRow : m=degreeReal G x-(j*(D^2/n)+pair)+old-root := by
    change m=degreeReal G x-(∑ y∈S.state.processed,codegreeOff G y x)+old-root at hD
    dsimp only [pair]
    linarith
  have hn : n≠1 := (ne_of_gt hN)
  exact calibrated_late_query_rate_squared n D j (degreeReal G x) m N L k pair old root seen
    hn hU (Nat.cast_nonneg _) hR hRow (by dsimp only [seen]; ring)

#print axioms actual_adaptive_reference_mean_square
end
end JSP960.CriticalQuery.FixedSample
