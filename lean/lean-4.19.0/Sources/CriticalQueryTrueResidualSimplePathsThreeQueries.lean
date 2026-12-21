module

public import CriticalQueryTrueResidualSimplePathsSeedRoots
public import TerminalDegreeExactPhysicalAnswer
public import TerminalDegreeAdaptiveDoubleChernoff
public import CriticalQueryTrueNeighborArrival
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits
open scoped Classical
noncomputable section
variable {g : Graph} {os : List Offer} {L m : ℕ} {V : Type*} [LinearOrder V]

/-- Conjunction of three raw evaluators in one ordered priority
realization; the indicators describe the same true scan. -/
theorem actual_P3_three_queries_one_terminal
    (hi : ∀ T∈os,Eligible g T) (hg : g.Nodup)
    (e : Fin m≃OfferType os) (clock : OfferType os→V) (ho : StrictMono (clock∘e))
    (t : V) (hT : ∀ a,clock a<t) (fuel : ℕ) (hf : m≤fuel)
    (z u v x : ℕ)
    (focus : Fin 3→Finset (HostEdge g))
    (hFocus : ∀ i,physicalFocus (focus i)={pathSeedRoot z u v x i}) :
    (∀ i : Fin 3,(canonicalVisits (rootCall (L:=L) i (focus i)) fuel t (fun o=>clock o.2)).2=true) ↔
      ∀ i, pathSeedRoot z u v x i∈(scan g (List.ofFn (fun j : Fin m=>(e j).1))).1 := by
  constructor <;> intro h i
  · have hi' := (degree_actual_ordered_raw_answer (L:=L) hi hg e clock ho t hT fuel hf i focus).mp (h i)
    rw [hFocus i] at hi'
    exact hi' _ (mem_singleton_self _)
  · apply (degree_actual_ordered_raw_answer (L:=L) hi hg e clock ho t hT fuel hf i focus).mpr
    rw [hFocus i]
    intro a ha
    rw [mem_singleton.mp ha]
    exact h i

open CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample

variable {W Ω : Type*} [Fintype W] [DecidableEq W] [Fintype Ω]

def pathSeedSurvives (G : SimpleGraph W) (x z : W) (q : W×W) : Bool :=
  decide (G.Adj z q.1 ∧ G.Adj q.1 q.2 ∧ G.Adj q.2 x)

theorem path_seed_true_fraction (G H : SimpleGraph W) (hHG : H≤G) (x z : W) (hxz : x≠z)
    (hQ : (residualSimpleThreeSeedRoster G x z).Nonempty) :
    terminalSeedDegreeFraction (uniformRootLaw (residualSimpleThreeSeedRoster G x z) hQ)
      (fun (_ : Unit) =>pathSeedSurvives H x z) ()=
      residualSimpleThreePaths H x z / residualSimpleThreePaths G x z := by
  let Q := residualSimpleThreeSeedRoster G x z
  let P := fun q : W×W=> H.Adj z q.1 ∧ H.Adj q.1 q.2 ∧ H.Adj q.2 x
  have hset : Q.filter P=residualSimpleThreeSeedRoster H x z :=
    residual_simple_seed_roster_live G H hHG x z
  unfold terminalSeedDegreeFraction probability
  simp only [pathSeedSurvives,decide_eq_true_eq]
  change (∑ q : W×W,if P q then (if q∈Q then 1/(Q.card:ℝ) else 0) else 0)=_
  have he (q : W×W) :
      (if P q then (if q∈Q then 1/(Q.card:ℝ) else 0) else 0)=
        (if q∈Q.filter P then 1/(Q.card:ℝ) else 0) := by
    by_cases h : P q <;> by_cases h' : q∈Q <;> simp [h,h']
  simp_rw [he]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,hset]
  rw [residual_simple_seed_roster_card H x z hxz]
  have hQc : (Q.card:ℝ)=residualSimpleThreePaths G x z := residual_simple_seed_roster_card G x z hxz
  rw [hQc]
  ring

theorem path_seed_count_double_chernoff
    (P : FiniteLaw Ω) (G : SimpleGraph W) (H : Ω→SimpleGraph W) (hHG : ∀ a,H a≤G)
    (x z : W) (hxz : x≠z) (hQ : (residualSimpleThreeSeedRoster G x z).Nonempty)
    (q δ : ℝ) (hq : 0≤q) (hδ : 0≤δ) (hδ3 : δ≤1/3) (N : ℕ) :
    let S := uniformRootLaw (residualSimpleThreeSeedRoster G x z) hQ
    let mark := fun a=>pathSeedSurvives (H a) x z
    (probability (terminalSeedWitnessLaw P S N)
      (fun u=>terminalTruthTrialCount mark N u≤(N:ℝ)*(1-2*δ)*q^3)≤
      Real.exp (-(N:ℝ)*q^3*δ^2/16)) →
    (probability (terminalSeedWitnessLaw P S N)
      (fun u=>(N:ℝ)*(1+2*δ)*q^3≤terminalTruthTrialCount mark N u)≤
      Real.exp (-(N:ℝ)*q^3*δ^2/16)) →
    probability P (fun a=>residualSimpleThreePaths (H a) x z /
      residualSimpleThreePaths G x z≤(1-3*δ)*q^3 ∨
      (1+3*δ)*q^3≤residualSimpleThreePaths (H a) x z /
      residualSimpleThreePaths G x z)≤4*Real.exp (-(N:ℝ)*q^3*δ^2/16) := by
  dsimp only
  intro hLower hUpper
  let S := uniformRootLaw (residualSimpleThreeSeedRoster G x z) hQ
  let mark := fun a=>pathSeedSurvives (H a) x z
  have he (a : Ω) : terminalSeedDegreeFraction S mark a=
      residualSimpleThreePaths (H a) x z/residualSimpleThreePaths G x z :=
    path_seed_true_fraction G (H a) (hHG a) x z hxz hQ
  simpa only [he] using actual_terminal_degree_double_chernoff P S mark (q^3) δ
    (pow_nonneg hq _) hδ hδ3 N hLower hUpper

end
end JSP960.TerminalDegreeAdaptive

