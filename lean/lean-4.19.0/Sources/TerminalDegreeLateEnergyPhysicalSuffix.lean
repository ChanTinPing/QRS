module

public import TerminalDegreeLateEnergyOriginalTransfer
public import TerminalDegreeLateEnergyTwoRoot
public import TerminalDegreePhysicalGrid
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture Catalog
open scoped Classical
noncomputable section

def lateDegreeHostRow (n : ℕ) (G : Graph) (v : Fin n) :=
  degreeSite (degreePhysicalGraph n G) v

def lateDegreePredictor (n : ℕ) (G : Graph) (Q : Fin n→Fin n→ℝ) (v : Fin n) :=
  ∑ y∈lateDegreeHostRow n G v,Q v y

def lateDegreeActual (n : ℕ) (G : Graph) (v : Fin n) :=
  degreeReal (degreePhysicalGraph n G) v

theorem late_degree_actual_bits (n : ℕ) (T : Finset Offer) (G : Graph)
    (w : SuffixRanks T G) (v : Fin n) :
    lateDegreeActual n (suffixTerminal T G w) v =
      ∑ y∈lateDegreeHostRow n G v,bit (decide ((degreePhysicalGraph n (suffixTerminal T G w)).Adj v y)) := by
  let A := lateDegreeHostRow n G v
  let B := lateDegreeHostRow n (suffixTerminal T G w) v
  have hSub : B⊆A := by
    intro y hy
    have h := (degree_physical_site_iff _ v y).mp hy
    have he := mem_of_mem_scan _ G (List.mem_toFinset.mp h.2)
    exact (degree_physical_site_iff _ v y).mpr ⟨h.1,List.mem_toFinset.mpr he⟩
  have hTest (y : Fin n) : y∈B↔(degreePhysicalGraph n (suffixTerminal T G w)).Adj v y :=
    degree_physical_site_iff _ v y
  change (B.card:ℝ)=∑ y∈A,bit (decide ((degreePhysicalGraph n (suffixTerminal T G w)).Adj v y))
  unfold bit
  simp only [decide_eq_true_eq,←hTest,←sum_filter]
  rw [filter_mem_eq_inter,inter_eq_right.mpr hSub]
  simp

theorem late_degree_terminal_bit_on_host (n : ℕ) (T : Finset Offer) (G : Graph)
    (w : SuffixRanks T G) (v y : Fin n) (hy : y∈lateDegreeHostRow n G v) :
    decide ((degreePhysicalGraph n (suffixTerminal T G w)).Adj v y)=
      decide (canonicalEdge v.val y.val∈suffixTerminal T G w) := by
  apply Bool.eq_iff_iff.mpr
  simp [degreePhysicalGraph,List.mem_toFinset,canonicalEdge,JSP960.BookJointSurvival.edge,
    (degree_physical_site_iff G v y).mp hy |>.1]
  exact ⟨decide_eq_true, of_decide_eq_true⟩

set_option maxHeartbeats 700000 in
theorem late_degree_physical_suffix_energy (n : ℕ) (T : Finset Offer) (G : Graph)
    (Q : Fin n→Fin n→ℝ) (R : Fin n→Fin n→Fin n→ℝ)
    (hQ : ∀ x y,0≤Q x y ∧ Q x y≤1)
    (hW : ∀ v y z,y∈lateDegreeHostRow n G v→z∈lateDegreeHostRow n G v→y≠z→
      let M y := prob (suffixLaw T G) (fun w=>decide (canonicalEdge v.val y.val∈suffixTerminal T G w))
      let J := prob (suffixLaw T G) (fun w=>decide (canonicalEdge v.val y.val∈suffixTerminal T G w ∧
        canonicalEdge v.val z.val∈suffixTerminal T G w))
      |M y-Q v y|≤R v y z ∧ |M z-Q v z|≤R v y z ∧ |J-Q v y*Q v z|≤R v y z) :
    PrefixMixture.mean (suffixLaw T G)
      (fun w=>∑ v,(lateDegreeActual n (suffixTerminal T G w) v-lateDegreePredictor n G Q v)^2)≤
      (∑ v,((lateDegreeHostRow n G v).card:ℝ))+
      3*∑ v,∑ y∈lateDegreeHostRow n G v,∑ z∈(lateDegreeHostRow n G v).erase y,R v y z := by
  let P := nativeFiniteOutcomeLaw (suffixLaw T G)
  let X (w : SuffixRanks T G) (v y : Fin n) :=
    bit (decide ((degreePhysicalGraph n (suffixTerminal T G w)).Adj v y))
  have hX (w : SuffixRanks T G) (v y : Fin n) : 0≤X w v y ∧ X w v y≤1 := by
    unfold X bit
    split <;> norm_num
  have hM (v y : Fin n) (hy : y∈lateDegreeHostRow n G v) :
      pathMean P (fun w=>X w v y)=
        prob (suffixLaw T G) (fun w=>decide (canonicalEdge v.val y.val∈suffixTerminal T G w)) := by
    unfold X P
    simp_rw [late_degree_terminal_bit_on_host n T G _ v y hy]
    exact native_finite_outcome_probability _ _
  have hJ (v y z : Fin n) (hy : y∈lateDegreeHostRow n G v) (hz : z∈lateDegreeHostRow n G v) :
      pathMean P (fun w=>X w v y*X w v z)=
        prob (suffixLaw T G) (fun w=>decide (canonicalEdge v.val y.val∈suffixTerminal T G w ∧
          canonicalEdge v.val z.val∈suffixTerminal T G w)) := by
    have hEq (w : SuffixRanks T G) :
        X w v y*X w v z=bit (decide (canonicalEdge v.val y.val∈suffixTerminal T G w ∧
          canonicalEdge v.val z.val∈suffixTerminal T G w)) := by
      unfold X
      rw [late_degree_terminal_bit_on_host n T G _ v y hy,late_degree_terminal_bit_on_host n T G _ v z hz]
      by_cases h1 : canonicalEdge v.val y.val∈suffixTerminal T G w <;>
        by_cases h2 : canonicalEdge v.val z.val∈suffixTerminal T G w <;> simp [h1,h2,bit]
    simp_rw [hEq]
    exact native_finite_outcome_probability _ _
  have h := terminal_degree_predictor_energy_companions P (lateDegreeHostRow n G) X Q R hX hQ
    (fun v y z hy hz hne=>by rw [hM v y hy,hM v z hz,hJ v y z hy hz]; exact hW v y z hy hz hne)
  rw [←terminal_late_outcome_mean_eq]
  refine le_trans (le_of_eq ?_) h
  apply congrArg (pathMean P)
  funext w
  apply sum_congr rfl
  intro v _
  rw [late_degree_actual_bits n T G w v,lateDegreePredictor,←sum_sub_distrib]

#print axioms late_degree_physical_suffix_energy
end
end JSP960.TerminalDegreeAdaptive
