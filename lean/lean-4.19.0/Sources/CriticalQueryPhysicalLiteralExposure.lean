module

public import CriticalQueryPhysicalPairGlobal
@[expose] public section

/-! A positive exposure potential can be evaluated at literal birth
ordinals, including several selected siblings within one physical row.
The chronological prefix grows by one only after that child's true
without-replacement kernel has been exposed. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem physical_literal_birth_micro_potential (F : Finset V) (cap : ℕ)
    (Φ : List V→ℝ) (before : List V)
    (hStep : ∀ (B : Finset V) (hB : B.Nonempty) (used : List V),
      B⊆F→F.card≤B.card+used.length→used.length<cap→
      pathMean (uniformRootLaw B hB) (fun x=>Φ (before++used++[x]))≤Φ (before++used))
    (m : ℕ) (B : Finset V) (hB : m≤B.card) (used : List V)
    (hSub : B⊆F) (hLost : F.card≤B.card+used.length) (hCap : used.length+m≤cap) :
    pathMean (trueUniformOrderedDraw m B hB)
      (fun w=>Φ (before++used++drawnOrderList m w))≤Φ (before++used) := by
  induction m generalizing B used with
  | zero =>
    change pathMean (nilLaw : FiniteLaw PUnit.{1}) (fun _=>Φ (before++used++[]))≤Φ (before++used)
    simp [pathMean,nilLaw]
  | succ m ih =>
    let R := uniformRootLaw B (card_pos.mp ((Nat.succ_pos m).trans_le hB))
    let Q := mapLaw R some
    erw [trueUniformOrderedDraw,pathMean_join_exact,Fintype.sum_option]
    change Q.mass none*_+(∑ x : V,Q.mass (some x)*_)≤_
    have h0 : Q.mass none=0 := uniformRootLaw_some_support B _ none
    rw [h0,zero_mul,zero_add]
    have hP (x : V) (w : Path (Option V) m) :
        Φ (before++used++drawnOrderList (m+1) (some x,w))=
        Φ (before++(used++[x])++drawnOrderList m w) := by
      simp [drawnOrderList,List.append_assoc]
    simp_rw [hP]
    have hE (x : V) :
        Q.mass (some x)*pathMean
          (if hx : x∈B then trueUniformOrderedDraw m (B.erase x) (by
            have H := card_erase_add_one hx
            omega) else dummy (emptyOrderedDraw m))
          (fun w=>Φ (before++(used++[x])++drawnOrderList m w))≤R.mass x*Φ (before++used++[x]) := by
      rw [uniformRootLaw_some_support]
      change R.mass x*_≤R.mass x*_
      by_cases hx : x∈B
      · rw [dite_eq_left hx]
        apply mul_le_mul_of_nonneg_left _ (R.nonneg x)
        have hNew : F.card≤(B.erase x).card+(used++[x]).length := by
          have he := card_erase_add_one hx
          simp only [List.length_append,List.length_singleton]
          omega
        simpa only [List.append_assoc] using ih (B.erase x) _ (used++[x])
          ((erase_subset _ _).trans hSub) hNew (by simp only [List.length_append,List.length_singleton]; omega)
      · have hR : R.mass x=0 := by
          change (if x∈B then 1/(B.card:ℝ) else 0)=0
          rw [ite_eq_right hx]
        rw [hR,zero_mul,zero_mul]
    exact (sum_le_sum (fun x _=>hE x)).trans (hStep B _ used hSub hLost (by omega))

theorem physical_literal_birth_count_step_potential
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W cap : ℕ)
    (Φ : List V→ℝ)
    (hRoot : ∀ h (U : Finset V) (hU : U.Nonempty),
      canonicalArrival (orderedFineCursor G T W h)=.root U hU→
      pathMean (uniformRootLaw U hU)
        (fun x=>Φ (chronologicalOrderedBirths h++[x]))≤Φ (chronologicalOrderedBirths h))
    (hChild : ∀ h (x : V) (U : Finset V) (k : ℕ) (hk : k≤U.card),
      canonicalArrival (orderedFineCursor G T W h)=.pop x U k hk→
      ∀ (B : Finset V) (hB : B.Nonempty) (used : List V),
      B⊆hostHits G x U→(hostHits G x U).card≤B.card+used.length→used.length<cap→
      pathMean (uniformRootLaw B hB) (fun y=>Φ (chronologicalOrderedBirths h++used++[y]))≤
        Φ (chronologicalOrderedBirths h++used))
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W)
    (hCap : ∀ m : Fin (W+3),a=some m→m.val≤cap) :
    pathMean (orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a)
      (fun z=>Φ (chronologicalOrderedBirths ((a,z)::h)))≤Φ (chronologicalOrderedBirths h) := by
  have hIdle : pathMean (dummy (none : OrderedArrival W V))
      (fun z=>Φ (chronologicalOrderedBirths ((a,z)::h)))≤Φ (chronologicalOrderedBirths h) := by
    simp [pathMean,dummy,chronologicalOrderedBirths,orderedArrivalBirthList]
  cases hAct : canonicalArrival (orderedFineCursor G T W h) with
  | inactive => cases a <;> exact hIdle
  | root U hU =>
    cases a with
    | none =>
      unfold orderedCursorUpdate
      rw [pathMean_mapLaw]
      exact hRoot h U hU hAct
    | some m => exact hIdle
  | pop x U k hk =>
    cases a with
    | none => exact hIdle
    | some m =>
      let B := hostHits G x U
      by_cases hm : m.val≤(hostHits G x U).card
      · simp only [orderedCursorUpdate,dite_eq_left hm,physicalOrderedChildFiber,pathMean_mapLaw]
        change pathMean (trueUniformOrderedDraw m.val B hm)
          (fun w=>Φ (chronologicalOrderedBirths h++drawnOrderList m.val w))≤_
        have H := physical_literal_birth_micro_potential B cap Φ (chronologicalOrderedBirths h)
          (hChild h x U k hk hAct) m.val B hm [] Subset.rfl (by simp) (by simpa using hCap m rfl)
        simpa only [List.append_nil] using H
      · simpa only [orderedCursorUpdate,dite_eq_right hm] using hIdle

#print axioms physical_literal_birth_count_step_potential
end
end JSP960.CriticalQuery.FixedSample
