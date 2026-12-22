module

public import CriticalQueryVisibleRankBins
@[expose] public section

/-! A one-line gate is measured on the fine history; its calibrated
predictor remains a function of the *visible* history alone. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FIFO FixedSample Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

structure TrueRankPopGate (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (r J B W : ℕ) (p h : ℝ) (hist : List (Arrival (V:=V))) (x : V) (old : List V) : Prop where
  old_noDup : (x::(old++(canonicalHistory G T hist).state.queue.next)).Nodup
  capacity : (old++(canonicalHistory G T hist).state.queue.next).length≤(J+1)*B
  mindegree : 0<(canonicalHistory G T hist).quota
  room : (canonicalHistory G T hist).quota<(canonicalHistory G T hist).state.unseen.card
  hostRoom : (hostHits G x (canonicalHistory G T hist).state.unseen).card<
    (canonicalHistory G T hist).state.unseen.card
  nominalRoom :
    let d := visibleFIFOState (readHistory (trueVisibleFIFOReadout G T W (rankBin J B)) hist)
    let slots := rankBinSize (J:=J) B
    (∑ j, (r:ℝ)*p^2*(slots (d.1-1) j:ℝ))≤((r-d.2:ℕ):ℝ)*p
  noneRef :
    let d := visibleFIFOState (readHistory (trueVisibleFIFOReadout G T W (rankBin J B)) hist)
    h≤visibleUpRates r p (rankBinSize (J:=J) B) d.1 d.2 none
  noneTrue :
    let C := canonicalHistory G T hist
    let A := old++C.state.queue.next
    let xs := (hostHits G x C.state.unseen).toList
    let col := fun j : Fin xs.length=>actualNeighborColor G x A.toFinset (rankBin J B A) (xs.get j)
    h≤(bucketSize col none:ℝ)*((C.quota:ℝ)/C.state.unseen.card)

def trueRankPoissonReadGuard (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (r J B W : ℕ) (p h : ℝ) (hist : List (Arrival (V:=V))) : Prop :=
  let C := canonicalHistory G T hist
  let H := readHistory (trueVisibleFIFOReadout G T W (rankBin J B)) hist
  visibleFIFOState H=stateSize C.state ∧
    match C.state.queue.current with
    | [] => C.state.queue.next=[]
    | x::old => TrueRankPopGate G T r J B W p h hist x old

local instance (P : Prop) : Decidable P := Classical.propDecidable P

def trueRankPoissonCost (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (r J B W : ℕ) (p u c C h : ℝ) (hist : List (Arrival (V:=V))) : ℝ :=
  let U := canonicalHistory G T hist
  if trueRankPoissonReadGuard G T r J B W p h hist then
    match U.state.queue.current with
    | [] => 0
    | x::old =>
      let A := old++U.state.queue.next
      visiblePopBill G x U.state.unseen A.toFinset (rankBinPart (J:=J) B A)
        (r-(knownRetained U.state).card) ((U.quota:ℝ)/U.state.unseen.card) u c p C h
  else 2

theorem true_rank_poisson_local_bill (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (r J B W : ℕ) (p u c C h : ℝ) (hc : 0≤c) (hh : 0<h)
    (hCal : u*c=(r:ℝ)*p^2) (hB : 0<B) (hCode : ∀ x y,x≠y→codegreeOff G y x≤C)
    (hist : List (Arrival (V:=V))) :
    let out := trueVisibleFIFOReadout G T W (rankBin J B)
    let L := visibleFIFOPoisson r W p (rankBinSize (J:=J) B)
    hsq (mapLaw (arrivalLaw G (canonicalSchedule G T hist)) (out hist)) (L (readHistory out hist)) ≤
      trueRankPoissonCost G T r J B W p u c C h hist := by
  dsimp only
  let U := canonicalHistory G T hist
  let H := readHistory (trueVisibleFIFOReadout G T W (rankBin J B)) hist
  by_cases hGuard : trueRankPoissonReadGuard G T r J B W p h hist
  · simp only [trueRankPoissonCost,ite_eq_left hGuard]
    have hDec : visibleFIFOState H=stateSize U.state := hGuard.1
    have hRaw := hGuard.2
    change (match U.state.queue.current with
      | [] => U.state.queue.next=[]
      | x::old => TrueRankPopGate G T r J B W p h hist x old) at hRaw
    cases hQ : U.state.queue.current with
    | nil =>
      rw [hQ] at hRaw
      have hW : (visibleFIFOState H).1=0 := by
        simp only [hDec,stateSize,active,hQ,hRaw,List.nil_append,List.length_nil]
      have hEq := true_visible_restart_law G T r W p (rankBinSize (J:=J) B) (rankBin J B)
        hist H hQ hW
      rw [hEq,hsq_self]
    | cons x old =>
      rw [hQ] at hRaw
      let A := old++U.state.queue.next
      have hWidth : (visibleFIFOState H).1=A.length+1 := by
        simp [hDec,stateSize,active,hQ,A,Nat.add_comm]
      let k := U.quota-1
      have hk : (canonicalHistory G T hist).quota=k+1 := by
        change U.quota=k+1
        have hpos : 0<U.quota := hRaw.mindegree
        dsimp [k]
        omega
      have hN := true_visible_canonical_pop_to_common_oracle G T r W p u c C h hc hh hCal
        (rankBinSize (J:=J) B) (rankBin J B) hist H x old hQ hWidth
        (rankBinPart (J:=J) B A)
        (fun j => by rw [rankBinPart_length,hWidth,Nat.add_sub_cancel])
        (fun j=>rankBinPart_nodup B A j (List.nodup_cons.mp hRaw.old_noDup).2)
        (hCode x) hRaw.nominalRoom hRaw.noneRef k hk (hk ▸ hRaw.room) hRaw.hostRoom
        (List.nodup_cons.mp hRaw.old_noDup).1
        (fun j=>rankBinPart_exact_color B hB A (List.nodup_cons.mp hRaw.old_noDup).2 hRaw.capacity j)
        (by simpa only [hk,Nat.cast_add,Nat.cast_one] using hRaw.noneTrue)
      simpa only [hDec,stateSize,hk,Nat.cast_add,Nat.cast_one] using hN
  · rw [trueRankPoissonCost,ite_eq_right hGuard,hsq_aff]
    have hA : 0≤aff
      (mapLaw (arrivalLaw G (canonicalSchedule G T hist)) (trueVisibleFIFOReadout G T W (rankBin J B) hist))
      (visibleFIFOPoisson r W p (rankBinSize (J:=J) B)
        (readHistory (trueVisibleFIFOReadout G T W (rankBin J B)) hist)) := by
      unfold aff
      exact sum_nonneg (fun _ _=>mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    linarith

theorem actual_visible_rank_trace_to_poisson (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (r J B W K : ℕ) (p u c C h e : ℝ) (hc : 0≤c) (hh : 0<h)
    (hCal : u*c=(r:ℝ)*p^2) (hB : 0<B) (hCode : ∀ x y,x≠y→codegreeOff G y x≤C)
    (he : 0≤e) :
    let P := fun hist=>arrivalLaw G (canonicalSchedule G T hist)
    let out := trueVisibleFIFOReadout G T W (rankBin J B)
    let L := visibleFIFOPoisson r W p (rankBinSize (J:=J) B)
    let cost := trueRankPoissonCost G T r J B W p u c C h
    EventTVBound (pushMass (mapPath Prod.fst K) (pathLaw (actualJointView P out) [] K).mass)
      (pathLaw L [] K).mass
      (probability (pathLaw P [] K) (fun tr=>e<rawCostSum cost (finalHistory K [] tr))+√e) := by
  dsimp only
  apply true_raw_cost_visible_TV_on_compatible_histories _ _ _ (none : Arrival (V:=V)) _ _ K e he
  intro hist hC
  rw [readCompatible_defines_visible_history _ _ hC]
  exact true_rank_poisson_local_bill G T r J B W p u c C h hc hh hCal hB hCode (hist.map Prod.snd)

#print axioms actual_visible_rank_trace_to_poisson
end
end JSP960.CriticalQuery.Predictable
