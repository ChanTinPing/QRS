module

public import CriticalQueryTrueNeighborArrival
public import CriticalQueryOrderedNearTimes
@[expose] public section

/-!
# True finite observation kernel with a per-center predictable stop
One global true law drives all histories. For an individual hidden center,
only its counted births are stopped before its own scan (which is the
single exceptional high-codegree row). No conditional independence
between its times or between different centers is required.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

inductive ArrivalAction (V : Type*) where
  | inactive
  | pop (x : V) (U : Finset V) (k : ℕ) (hk : k≤U.card)
  | root (U : Finset V) (hU : U.Nonempty)

abbrev Arrival := Option (Finset V ⊕ V)

def arrivalPointLaw (x : Arrival (V:=V)) : FiniteLaw (Arrival (V:=V)) where
  mass y := if y=x then 1 else 0
  nonneg y := by split <;> positivity
  total := by simp

def arrivalLaw (G : SimpleGraph V) [DecidableRel G.Adj] :
    ArrivalAction V→FiniteLaw (Arrival (V:=V))
  | .inactive => arrivalPointLaw none
  | .pop x U k hk => mapLaw (trueReadSubset U k hk (hostHits G x U)) (fun H=>some (.inl H))
  | .root U hU => mapLaw (uniformRootLaw U hU) (fun x=>some (.inr x))

def arrivalNeighborCount (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    Arrival (V:=V)→ℕ
  | none => 0
  | some (.inl H) => (H∩neighbors G w).card
  | some (.inr x) => if G.Adj w x then 1 else 0

def ActionBudget (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (B a : ℝ) :
    ArrivalAction V→Prop
  | .inactive => True
  | .pop x U k _ => x≠w ∧ codegreeOff G x w≤B ∧ B*((k:ℝ)/U.card)≤a
  | .root U _ => ((hostHits G w U).card:ℝ)/(U.card:ℝ)≤a

theorem action_factorial_budget (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (B a : ℝ)
    (hB : 0≤B) (ha : 0≤a) {q : ArrivalAction V} (hq : ActionBudget G w B a q) (j : ℕ) :
    pathMean (arrivalLaw G q) (fun z=>((arrivalNeighborCount G w z).choose j:ℝ))≤expCoeff a j := by
  cases q with
  | inactive =>
    simp only [arrivalLaw,pathMean,arrivalPointLaw,ite_mul,one_mul,zero_mul]
    rw [← sum_filter]
    have hSingle : (univ : Finset (Arrival (V:=V))).filter (fun x=>x=none)={none} := by ext x; simp
    rw [hSingle,sum_singleton]
    cases j with
    | zero => simp [arrivalNeighborCount,expCoeff]
    | succ j => simpa [arrivalNeighborCount] using (expCoeff_nonneg a ha (j+1))
  | pop x U k hk =>
    obtain ⟨hX,hC,hA⟩ := hq
    rw [arrivalLaw,pathMean_mapLaw]
    exact (true_pop_neighbor_factorial G x w hX U k hk j B hC).trans
      (expCoeff_mono _ a (mul_nonneg hB (by positivity)) hA j)
  | root U hU =>
    rw [arrivalLaw,pathMean_mapLaw]
    exact (true_root_neighbor_factorial G U hU w j).trans
      (expCoeff_mono _ a (by positivity) hq j)

def stoppedArrivals (G : SimpleGraph V) [DecidableRel G.Adj] (w : V)
    (good : List (Arrival (V:=V))→Prop) [DecidablePred good] :
    List (Arrival (V:=V))→Arrival (V:=V)→ℕ :=
  fun hs z=>if good hs then arrivalNeighborCount G w z else 0

theorem stopped_true_factorial (G : SimpleGraph V) [DecidableRel G.Adj] (w : V)
    (schedule : List (Arrival (V:=V))→ArrivalAction V)
    (good : List (Arrival (V:=V))→Prop) [DecidablePred good] (B a : ℝ)
    (hB : 0≤B) (ha : 0≤a) (h : ∀ hs,good hs→ActionBudget G w B a (schedule hs))
    (hs : List (Arrival (V:=V))) (j : ℕ) :
    pathMean (arrivalLaw G (schedule hs)) (fun z=>((stoppedArrivals G w good hs z).choose j:ℝ))
      ≤expCoeff a j := by
  by_cases hg : good hs
  · have hBudget := action_factorial_budget G w B a hB ha (h hs hg) j
    simpa only [stoppedArrivals,ite_eq_left hg] using hBudget
  · cases j with
    | zero => simp [stoppedArrivals,hg,pathMean,(arrivalLaw G (schedule hs)).total,expCoeff]
    | succ j =>
      simpa [stoppedArrivals,hg,pathMean] using expCoeff_nonneg a ha (j+1)

theorem stopped_actual_near_expectation (G : SimpleGraph V) [DecidableRel G.Adj] (w : V)
    (schedule : List (Arrival (V:=V))→ArrivalAction V)
    (good : List (Arrival (V:=V))→Prop) [DecidablePred good] (B a : ℝ)
    (hB : 0≤B) (ha : 0≤a) (h : ∀ hs,good hs→ActionBudget G w B a (schedule hs))
    (K W : ℕ) (hs : List (Arrival (V:=V))) :
    pathMean (pathLaw (fun hist=>arrivalLaw G (schedule hist)) hs K)
      (fun tr=>∑ u∈orderedNearTimes K W,
        timedChooseProduct (stoppedArrivals G w good) (tripleMultiplicity u.1 u.2.1 u.2.2) K 0 hs tr)
      ≤ (2*(K:ℝ)^2*(W+1))*a^3 :=
  true_ordered_near_time_expectation _ _ a ha
    (fun hst j _=>stopped_true_factorial G w schedule good B a hB ha h hst j) K W hs

#print axioms stopped_true_factorial
#print axioms stopped_actual_near_expectation
end
end JSP960.CriticalQuery.FixedSample
