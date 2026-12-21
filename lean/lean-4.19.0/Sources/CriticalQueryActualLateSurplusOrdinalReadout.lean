module

public import CriticalQueryActualLateSurplusPhysicalBill
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V I A : Type*} [Fintype V] [DecidableEq V] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Positional surplus output of a true ordered physical birth batch;
the names of the two endpoints are kept literal, not binned. -/
def physicalOrdinalSurplusReadout
    (G : SimpleGraph V) [DecidableRel G.Adj] (Y : I→V) {W : ℕ}
    (k : Fin (W+3)) (E : Finset (Fin k.val×I)) (code : ↥E↪A) :
    OrderedArrival W V→Finset A
  | some (.inl ⟨m,z⟩) =>
    if h : m=k then ((actualRetainedRowMark G Y k.val E (h ▸ z)).map code) else ∅
  | _ => ∅

omit [DecidableEq V] [DecidableEq I] [Fintype A] [DecidableEq A] in
theorem physical_ordinal_surplus_readout_on_birth
    (G : SimpleGraph V) [DecidableRel G.Adj] (Y : I→V) {W : ℕ}
    (k : Fin (W+3)) (E : Finset (Fin k.val×I)) (code : ↥E↪A)
    (z : Path (Option V) k.val) :
    physicalOrdinalSurplusReadout G Y k E code (orderedChildPayload k z)=
      (actualRetainedRowMark G Y k.val E z).map code := by
  simp only [physicalOrdinalSurplusReadout,orderedChildPayload,dif_pos rfl, dite_true]

theorem actual_late_ordinal_surplus_row_causal_interface
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (D : ℝ) (hD : 8≤D)
    (h : List (IntegerAction W×OrderedArrival W V)) (x : V) (xs : List V)
    (hNow : (orderedFineCursor G T W h).state.queue.current=x::xs)
    (hGen : 2≤(orderedFineCursor G T W h).state.queue.generation)
    (hInv : literalLatePhysicalInvariant G Wh T W d h)
    (hRoot : literalRootSafety G (orderedFineCursor G T W h).state)
    (hK : h.length≤Wh.K)
    (hRoom : D/4≤((hostHits G x (orderedFineCursor G T W h).state.unseen).card:ℝ))
    (m : Fin (W+3)) (hm : m.val≤(hostHits G x (orderedFineCursor G T W h).state.unseen).card)
    (E : Finset (Fin m.val×I)) (Y : I→V) (code : ↥E↪A)
    (hDiff : ∀ z : ↥E,x≠Y z.val.2)
    (hMass : ((E.card:ℝ)*(Wh.B:ℝ))/D≤1) :
    let S := orderedFineCursor G T W h
    let P := orderedCursorUpdate G W (canonicalArrival S) (some m)
    let M := physicalOrdinalSurplusReadout G Y m E code
    let w := fun z : ↥E=>codegreeOff G x (Y z.val.2)/D
    ∃ raw : FiniteLaw (Option ↥E),
      (∀ z : ↥E,raw.mass (some z)=w z) ∧
      halfMassL1 (mapLaw P M) (mapLaw raw (fun a=>(singletonMark a).map code))≤
        (∑ z : ↥E, ((4/D)*(∑ q∈S.state.processed,(tripleCodegree G x (Y z.val.2) q:ℝ))+
          (4*(Wh.B:ℝ)/D^2)*(|degreeReal G x-D|+((Wh.K*Wh.B+Wh.K:ℕ):ℝ))))+
        (3/2)*∑ e∈(univ : Finset ↥E).offDiag,
          if e.1.val.1=e.2.val.1 then
            (4/D)*(tripleCodegree G x (Y e.1.val.2) (Y e.2.val.2):ℝ)
          else 32*(Wh.B:ℝ)^2/D^2 := by
  classical
  let S := orderedFineCursor G T W h
  let H := hostHits G x S.state.unseen
  let P := trueUniformOrderedDraw m.val H hm
  let M := actualRetainedRowMark G Y m.val E
  have hArrival : canonicalArrival S=.pop x S.state.unseen S.quota S.valid := by unfold canonicalArrival; rw [hNow]
  obtain ⟨raw,hw,hBound⟩:=actual_late_exact_surplus_row_tv_bill G Wh T W d D hD h x xs hNow hGen hInv
    hRoot hK hRoom m.val hm E Y hDiff hMass
  refine ⟨raw,hw,?_⟩
  dsimp only
  change halfMassL1 (mapLaw (orderedCursorUpdate G W (canonicalArrival S) (some m))
    (physicalOrdinalSurplusReadout G Y m E code)) _≤_
  rw [hArrival]
  change halfMassL1 (mapLaw (if hp : m.val≤H.card then physicalOrderedChildFiber H m hp else dummy none) _) _≤_
  rw [dif_pos hm]
  change halfMassL1 (mapLaw (mapLaw P (orderedChildPayload m)) _) _≤_
  rw [map_comp_law]
  have he : physicalOrdinalSurplusReadout G Y m E code ∘ orderedChildPayload m =
      (fun b : Finset ↥E=>b.map code) ∘ M := by
    funext z
    apply physical_ordinal_surplus_readout_on_birth
  rw [he,←map_comp_law]
  have hs : (fun a=>(singletonMark a).map code)=(fun b : Finset ↥E=>b.map code) ∘ singletonMark := rfl
  rw [hs,←map_comp_law]
  exact (halfMassL1_mapLaw_contraction (mapLaw P M) (mapLaw raw singletonMark)
      (fun b : Finset ↥E=>b.map code)).trans hBound

#print axioms actual_late_ordinal_surplus_row_causal_interface
end
end JSP960.CriticalQuery.FixedSample
