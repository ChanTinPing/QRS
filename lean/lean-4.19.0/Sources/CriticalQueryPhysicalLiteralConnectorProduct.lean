module

public import CriticalQueryPhysicalLiteralExposure
public import CriticalQueryAdaptiveConnectorPlan
@[expose] public section

/-! A product of connector potentials can be charged on the real finite
count replay at the literal birth positions. One factor may advance at
each birth; new idle factors can be activated with conditional value ≤1. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem fixed_good_count_literal_potential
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
    (n : ℕ) (h : List (IntegerAction W×OrderedArrival W V)) (a : Path (IntegerAction W) n)
    (hA : ordinalCountScriptGood cap n (h.map Prod.fst) a) :
    pathMean (orderedFixedReferenceCounts G T W n h a)
      (fun z=>Φ (chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a z))))≤
        Φ (chronologicalOrderedBirths h) := by
  induction n generalizing h with
  | zero =>
    change pathMean (nilLaw : FiniteLaw PUnit.{1}) (fun _=>Φ (chronologicalOrderedBirths h))≤
      Φ (chronologicalOrderedBirths h)
    simp [pathMean,nilLaw]
  | succ n ih =>
    let Q := orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a.1
    change pathMean (join Q (fun y=>orderedFixedReferenceCounts G T W n ((a.1,y)::h) a.2))
      (fun z=>Φ (chronologicalOrderedBirths (finalHistory n ((a.1,z.1)::h)
          (zipCountLabels n a.2 z.2))))≤_
    rw [pathMean_join_exact]
    refine ((sum_le_sum (fun y _=>mul_le_mul_of_nonneg_left (ih ((a.1,y)::h) a.2 hA.2) (Q.nonneg y))).trans ?_)
    exact physical_literal_birth_count_step_potential G T W cap Φ hRoot hChild h a.1
      (fun m hm=>by have H:= hA.1; rw [hm] at H; exact H.2)

omit [Fintype I] [DecidableEq I] in
theorem physical_literal_one_neighbor_factor
    (G : SimpleGraph V) [DecidableRel G.Adj] (hN : ∀ x,(neighbors G x).Nonempty)
    (x z : V) (B : Finset V) (hB : B.Nonempty) (hSub : B⊆neighbors G x)
    (γ κ : ℝ) (hγ : 0≤γ) (hκ : 0<κ)
    (hRatio : (neighbors G x).card≤γ*(B.card:ℝ)) (s : ℕ) :
    pathMean (uniformRootLaw B hB) (fun y=>connectorStateValue
      (ordinaryNeighborLaw G hN) z γ κ (.active s y))≤
      connectorStateValue (ordinaryNeighborLaw G hN) z γ κ (.active (s+1) x) := by
  simp only [connectorStateValue]
  apply connector_potential_one_step _ _ _ _ _ _ hγ hκ
  intro y
  unfold ordinaryNeighborLaw uniformRootLaw
  by_cases hy : y∈B
  · simp only [ite_eq_left hy,ite_eq_left (hSub hy)]
    have hPn : 0<((neighbors G x).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hN x))
    have hQ : 0<(B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hB)
    rw [mul_one_div]
    exact (div_le_div_iff₀ hQ hPn).mpr (by simpa only [one_mul,mul_comm] using hRatio)
  · simp only [ite_eq_right hy]
    exact mul_nonneg hγ ((uniformRootLaw (neighbors G x) (hN x)).nonneg y)

theorem literal_connector_product_count_replay
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W cap : ℕ)
    (P : V→FiniteLaw V) (z : I→V) (γ κ : I→ℝ)
    (hγ : ∀ i,0≤γ i) (hκ : ∀ i,0<κ i)
    (st : List V→I→ConnectorState V) (who : ℕ→I)
    (hKeep : ∀ (labels : List V) (x : V) (i : I),i≠who labels.length→
      connectorStateValue P (z i) (γ i) (κ i) (st (labels++[x]) i)≤
        connectorStateValue P (z i) (γ i) (κ i) (st labels i))
    (hMeanRoot : ∀ h (U : Finset V) (hU : U.Nonempty),
      canonicalArrival (orderedFineCursor G T W h)=.root U hU→
      let labs := chronologicalOrderedBirths h
      let i := who labs.length
      pathMean (uniformRootLaw U hU) (fun x=>connectorStateValue P (z i) (γ i) (κ i)
        (st (labs++[x]) i))≤connectorStateValue P (z i) (γ i) (κ i) (st labs i))
    (hMeanChild : ∀ h (x : V) (U : Finset V) (k : ℕ) (hk : k≤U.card),
      canonicalArrival (orderedFineCursor G T W h)=.pop x U k hk→
      ∀ (B : Finset V) (hB : B.Nonempty) (used : List V),
      B⊆hostHits G x U→(hostHits G x U).card≤B.card+used.length→used.length<cap→
      let labs := chronologicalOrderedBirths h++used
      let i := who labs.length
      pathMean (uniformRootLaw B hB) (fun y=>connectorStateValue P (z i) (γ i) (κ i)
        (st (labs++[y]) i))≤connectorStateValue P (z i) (γ i) (κ i) (st labs i))
    (n : ℕ) (h : List (IntegerAction W×OrderedArrival W V)) (a : Path (IntegerAction W) n)
    (hA : ordinalCountScriptGood cap n (h.map Prod.fst) a)
    (hInit : ∀ i,st (chronologicalOrderedBirths h) i=.waiting) :
    probability (orderedFixedReferenceCounts G T W n h a)
      (fun y=>∀ i,st (chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a y))) i=.active 0 (z i))
      ≤∏ i,κ i := by
  classical
  let F := fun labs i=>connectorStateValue P (z i) (γ i) (κ i) (st labs i)
  let Φ := fun labs=>∏ i,F labs i
  let Q := orderedFixedReferenceCounts G T W n h a
  let labs := fun y=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a y))
  have hN (ls : List V) (i : I) : 0≤F ls i :=
    connector_state_value_nonneg P (z i) (γ i) (κ i) (hγ i) (hκ i) _
  have hΦ (ls : List V) : 0≤Φ ls := prod_nonneg (fun i _=>hN ls i)
  have hFinal : pathMean Q (fun y=>Φ (labs y))≤1 := by
    calc
      _≤Φ (chronologicalOrderedBirths h) := by
        apply fixed_good_count_literal_potential G T W cap Φ _ _ n h a hA
        · intro h U hU hAct
          let ls := chronologicalOrderedBirths h
          let i := who ls.length
          exact positive_read_potential_one_step (uniformRootLaw U hU) (F ls) (fun x=>F (ls++[x])) i
            (hN ls) (fun x=>hN (ls++[x])) (hKeep ls) (hMeanRoot h U hU hAct)
        · intro h x U k hk hAct B hB used hSub hDebt hc
          let ls := chronologicalOrderedBirths h++used
          let i := who ls.length
          exact positive_read_potential_one_step (uniformRootLaw B hB) (F ls) (fun y=>F (ls++[y])) i
            (hN ls) (fun y=>hN (ls++[y])) (hKeep ls) (hMeanChild h x U k hk hAct B hB used hSub hDebt hc)
      _=_ := by simp [Φ,F,hInit,connectorStateValue]
  let c := ∏ i,κ i
  have hC : 0≤c := prod_nonneg (fun i _=>(hκ i).le)
  have hPoint (y : Path (OrderedArrival W V) n) :
      (if ∀ i,st (labs y) i=.active 0 (z i) then (1:ℝ) else 0)≤c*Φ (labs y) := by
    by_cases hs : ∀ i,st (labs y) i=.active 0 (z i)
    · rw [ite_eq_left hs]
      change 1≤(∏ i,κ i)*(∏ i,F (labs y) i)
      rw [←prod_mul_distrib]
      have he (i : I) : κ i*F (labs y) i=1 := by
        simp only [F,hs i,connectorStateValue,connector_terminal]
        rw [ite_true]
        field_simp [(hκ i).ne']
      simp [he]
    · rw [ite_eq_right hs]
      exact mul_nonneg hC (hΦ _)
  calc
    _≤c*pathMean Q (fun y=>Φ (labs y)) := by
      rw [probability_eq_pathMean_indicator]
      unfold pathMean
      rw [mul_sum]
      apply sum_le_sum
      intro y _
      rw [mul_left_comm]
      by_cases he : ∀ i,st (labs y) i=.active 0 (z i)
      · have hh := hPoint y
        rw [ite_eq_left he] at hh
        have he' : ∀ i,st (chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a y))) i=.active 0 (z i) := he
        simp only [ite_eq_left he']
        exact mul_le_mul_of_nonneg_left hh (Q.nonneg y)
      · have he' : ¬∀ i,st (chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a y))) i=.active 0 (z i) := he
        simp only [ite_eq_right he',mul_zero]
        exact mul_nonneg (Q.nonneg y) (mul_nonneg hC (hΦ _))
    _≤_ := (mul_le_mul_of_nonneg_left hFinal hC).trans_eq (mul_one _)

#print axioms literal_connector_product_count_replay
end
end JSP960.CriticalQuery.FixedSample
