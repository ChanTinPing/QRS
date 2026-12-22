module

public import CriticalQueryTrueVisibleDecode
@[expose] public section

/-! One real canonical row and the common visible Poisson oracle,
with the actual-slot geometry and no spurious dependence on labels in
the reference rates. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample FIFO Poissonization
noncomputable section

private theorem mass_as_indicator {A : Type*} [Fintype A] [DecidableEq A]
    (P : FiniteLaw A) (a : A) :
    P.mass a=pathMean P (fun b=>if b=a then 1 else 0) := by
  simp [pathMean]

theorem mapLaw_composite {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq B]
    [DecidableEq C] (P : FiniteLaw A) (f : A→B) (g : B→C) :
    mapLaw (mapLaw P f) g=mapLaw P (fun x=>g (f x)) := by
  apply eqLaw_of_mass
  funext c
  rw [mass_as_indicator (mapLaw (mapLaw P f) g), mass_as_indicator (mapLaw P _)]
  simp only [pathMean_mapLaw,Function.comp_def]

theorem mapLaw_constant {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (P : FiniteLaw A) (b : B) : mapLaw P (fun _=>b)=mapLaw (nilLaw : FiniteLaw PUnit.{1}) (fun _=>b) := by
  apply eqLaw_of_mass
  funext x
  by_cases hx : b=x
  · simp [mapLaw,pushMass,hx,P.total,nilLaw]
  · simp [mapLaw,pushMass,hx]

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

theorem true_visible_restart_law (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (r W : ℕ) (q : ℝ) (slots : ℕ→J→ℕ) (bin : List V→V→J)
    (hist : List (Arrival (V:=V))) (hVis : List (VisibleFIFOReport J W))
    (hQ : (canonicalHistory G T hist).state.queue.current=[])
    (hWidth : (visibleFIFOState hVis).1=0) :
    mapLaw (arrivalLaw G (canonicalSchedule G T hist)) (trueVisibleFIFOReadout G T W bin hist)
      =visibleFIFOPoisson r W q slots hVis := by
  have hOut : trueVisibleFIFOReadout G T W bin hist = fun _ => (none : VisibleFIFOReport J W) := by
    funext z
    simp [trueVisibleFIFOReadout,hQ]
  rw [hOut]
  unfold visibleFIFOPoisson
  rw [ite_eq_left hWidth]
  exact mapLaw_constant (arrivalLaw G (canonicalSchedule G T hist)) (none : VisibleFIFOReport J W)

def visiblePopBill (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (U L : Finset V) (parts : J→List V) (m : ℕ) (q u c p B h : ℝ) : ℝ :=
  let s := (hostHits G x U).card
  let sparse := q*(L.card:ℝ)*B+u*c*(∑ j : J,((parts j).length:ℝ))
  let live := q*(∑ j : J,|weight (fun y=>codegreeOff G y x) (parts j)-c*(parts j).length|) +
    |q-u| * c*(∑ j : J,((parts j).length:ℝ)) +
    2*q*(((∑ z∈neighbors G x, hitsNat G L z)-(allMarked G x U L).card:ℕ):ℝ)
  8*((s:ℝ)/((U.card:ℝ)-s))+4*s*q^2+(q*s-(m:ℝ)*p)^2/h+sparse^2/h+2*live

theorem true_visible_canonical_pop_to_common_oracle (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (r W : ℕ) (p u c B h : ℝ) (hc : 0≤c) (hh : 0<h)
    (hCal : u*c=(r:ℝ)*p^2)
    (slots : ℕ→J→ℕ) (bin : List V→V→J)
    (hist : List (Arrival (V:=V))) (hVis : List (VisibleFIFOReport J W)) (x : V) (old : List V)
    (hX : (canonicalHistory G T hist).state.queue.current=x::old)
    (hWidth : (visibleFIFOState hVis).1=(old++(canonicalHistory G T hist).state.queue.next).length+1)
    (parts : J→List V)
    (hPartLens : ∀ j,(parts j).length=slots ((visibleFIFOState hVis).1-1) j)
    (hParts : ∀ j,(parts j).Nodup)
    (hCodes : ∀ y, x≠y→codegreeOff G y x≤B)
    (hbTot : (∑ j, (r:ℝ)*p^2*(slots ((visibleFIFOState hVis).1-1) j:ℝ))≤
      ((r-(visibleFIFOState hVis).2:ℕ):ℝ)*p)
    (hNoneRef : h≤visibleUpRates r p slots (visibleFIFOState hVis).1 (visibleFIFOState hVis).2 none)
    (k : ℕ)
    (hK : (canonicalHistory G T hist).quota=k+1)
    (hFull : k+1<(canonicalHistory G T hist).state.unseen.card)
    (hm : (hostHits G x (canonicalHistory G T hist).state.unseen).card<
      (canonicalHistory G T hist).state.unseen.card)
    (hx : x∉old++(canonicalHistory G T hist).state.queue.next)
    (hPartSets : let A := old++(canonicalHistory G T hist).state.queue.next
      ∀ j,(parts j).toFinset=colorClass (bin A) A.toFinset j)
    (haNone :
      let C := canonicalHistory G T hist
      let A := old++C.state.queue.next
      let xs := (hostHits G x C.state.unseen).toList
      let col := fun j : Fin xs.length=>actualNeighborColor G x A.toFinset (bin A) (xs.get j)
      h≤(bucketSize col none:ℝ)*(((k:ℝ)+1)/C.state.unseen.card)) :
    let U := (canonicalHistory G T hist).state.unseen
    let L := (old++(canonicalHistory G T hist).state.queue.next).toFinset
    hsq (mapLaw (arrivalLaw G (canonicalSchedule G T hist)) (trueVisibleFIFOReadout G T W bin hist))
      (visibleFIFOPoisson r W p slots hVis) ≤
        visiblePopBill G x U L parts (r-(visibleFIFOState hVis).2) (((k:ℝ)+1)/U.card) u c p B h := by
  dsimp only
  let C := canonicalHistory G T hist
  let U := C.state.unseen
  let A := old++C.state.queue.next
  let L := A.toFinset
  let xs := (hostHits G x U).toList
  let col := fun j : Fin xs.length=>actualNeighborColor G x L (bin A) (xs.get j)
  let b := visibleUpRates r p slots (visibleFIFOState hVis).1 (visibleFIFOState hVis).2
  have hb := visibleUpRates_nonneg r p slots (visibleFIFOState hVis).1 (visibleFIFOState hVis).2
  have hbM (j : J) : b (some j)=u*c*(parts j).length := by
    simp only [b,visibleUpRates,hPartLens,hCal]
  have hxL : x∉L := by simpa only [L,A,List.mem_toFinset] using hx
  have hH' : ∀ y∈L,codegreeOff G y x≤B := fun y hy=>hCodes y (by
    intro he; exact hxL (he.symm ▸ hy))
  have h := canonical_actual_pop_hsq G x U L hxL (bin A) xs (nodup_toList _)
    (toList_toFinset _) (by simpa only [xs,length_toList] using hm) k hFull parts hPartSets hParts W
    u c B hc hH' b hb hbM h hh haNone hNoneRef
  have hw : (visibleFIFOState hVis).1≠0 := by omega
  have hA : canonicalSchedule G T hist=.pop x U (k+1) hFull.le := by
    unfold canonicalSchedule canonicalArrival
    simp only [hX,hK]
    rfl
  have hEval : trueVisibleFIFOReadout G T W bin hist =
      fun z=>some (markedEval col W (readBits xs (retainedPayload z))) := by
    funext z
    simp only [trueVisibleFIFOReadout,hX]
    rfl
  rw [hA,hEval,←mapLaw_composite,visibleFIFOPoisson,ite_eq_right hw]
  refine (hsq_mapLaw _ _ some).trans (h.trans_eq ?_)
  dsimp only [visiblePopBill]
  rw [show xs.length=(hostHits G x U).card from length_toList _, visibleUpRates_exact_total _ _ _ _ _ hbTot]

#print axioms true_visible_canonical_pop_to_common_oracle
end
end JSP960.CriticalQuery.Predictable
