module

public import TerminalDegreeActualCut
public import CriticalQueryTrueHostRWEndpoint
public import CriticalQueryPhysicalRawRateVector
public import CriticalQueryPhysicalHostCodegree
@[expose] public section

/-! Transfer native terminal degree control to the actual host used
in the marked FIFO, with stationary mean and variance explicit. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset JSP960.TerminalDegreeAdaptive JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM
noncomputable section

theorem degree_site_eq_physical_sample_neighbors {n : ℕ} (g : Graph)
    (hC : Canonical g) (u : Fin n) :
    degreeSite (degreePhysicalGraph n g) u=neighbors (physicalSampleHost n g) u := by
  ext v
  rw [degree_physical_site_iff]
  change (_ ∧ _) ↔ v∈hostHits (physicalSampleHost n g) u univ
  simp only [hostHits,mem_filter,mem_univ,true_and]
  change (u≠v ∧ edge u.val v.val∈g.toFinset)↔(u.val≠v.val ∧ adjacent g u.val v.val)
  have hUV : u≠v ↔ u.val≠v.val :=
    ⟨fun h he=>h (Fin.ext he),fun h he=>h (congrArg Fin.val he)⟩
  rw [hUV,List.mem_toFinset]
  apply and_congr_right
  intro _
  constructor
  · intro hm
    rcases le_total u.val v.val with h|h
    · exact Or.inl (by simpa only [edge_of_le h] using hm)
    · exact Or.inr (by simpa only [edge_comm u.val v.val,edge_of_le h] using hm)
  · rintro (h|h)
    · rw [edge_of_le (hC _ h).le]
      exact h
    · rw [edge_comm u.val v.val,edge_of_le (hC _ h).le]
      exact h

theorem native_terminal_host_degree_exact (n : ℕ) (r : OriginalRank n) (u : Fin n) :
    degreeReal (terminalSampleHost n r) u=
      (degree (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r) u.val:ℝ) := by
  let g := actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r
  let hC := physical_terminal_sampleHost_canonical n r
  have hND := physicalRankTerminal_nodup n r
  have hV (e : Edge) (he : e∈g) : e.2<n := (physicalRankTerminal_labels n r he).2
  change ((neighbors (physicalSampleHost n g) u).card:ℝ)=_
  rw [←degree_site_eq_physical_sample_neighbors g hC u,degree_physical_row_exact g hND hC hV u]

theorem regular_terminal_host_degree_recenter {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d κ : ℝ}
    (hd : 0<d) (hκ : 0≤κ) (hκ4 : κ≤1/4)
    (h : ∀ v, (1-κ)*d≤degreeReal G v ∧ degreeReal G v≤(1+κ)*d) :
    let D := forestActualMeanDegree (univ : Finset V) G
    (1-κ)*d≤D ∧ D≤(1+κ)*d ∧ 0<D ∧
    (∀ v,D/2≤degreeReal G v ∧ degreeReal G v≤2*D) ∧
    terminalRelativeDegreeVariance G≤(3*κ)^2 := by
  dsimp only
  let D := forestActualMeanDegree (univ : Finset V) G
  let N := (Fintype.card V:ℝ)
  have hN : 0<N := by
    change (0:ℝ)<(Fintype.card V:ℝ)
    exact_mod_cast (show 0<Fintype.card V from Fintype.card_pos)
  have hDeq : (∑ v,degreeReal G v)=N*D := by
    have H := forest_actual_mean_degree_eq (univ : Finset V) G
      (by simpa only [card_univ] using hN)
    simpa only [degreeReal_eq_forest_univ_degree,card_univ] using H
  have hDL : (1-κ)*d≤D := by
    have hB := Finset.sum_le_sum (s:=(univ : Finset V)) (fun v _=>(h v).1)
    rw [sum_const,card_univ,nsmul_eq_mul,hDeq] at hB
    exact le_of_mul_le_mul_left hB hN
  have hDU : D≤(1+κ)*d := by
    have hB := Finset.sum_le_sum (s:=(univ : Finset V)) (fun v _=>(h v).2)
    rw [sum_const,card_univ,nsmul_eq_mul,hDeq] at hB
    exact le_of_mul_le_mul_left hB hN
  have hD0 : 0<D := (mul_pos (by linarith) hd).trans_le hDL
  have hClose (v : V) : |1-degreeReal G v/D|≤3*κ := by
    have h1 : (1-3*κ)*D≤degreeReal G v := by
      have hC : (1-3*κ)*(1+κ)≤1-κ := by nlinarith [sq_nonneg κ]
      have hL := mul_le_mul_of_nonneg_left hDU (by linarith : 0≤1-3*κ)
      have hR := mul_le_mul_of_nonneg_right hC hd.le
      nlinarith only [hL,hR,(h v).1]
    have h2 : degreeReal G v≤(1+3*κ)*D := by
      have hP : 0≤κ*(1-3*κ) := mul_nonneg hκ (by linarith)
      have hC : 1+κ≤(1+3*κ)*(1-κ) := by nlinarith only [hP]
      have hL := mul_le_mul_of_nonneg_left hDL (by positivity : 0≤1+3*κ)
      have hR := mul_le_mul_of_nonneg_right hC hd.le
      nlinarith only [hL,hR,(h v).2]
    rw [abs_le]
    constructor
    · have hB := (div_le_iff₀ hD0).mpr h2
      linarith
    · have hB := (le_div_iff₀ hD0).mpr h1
      linarith
  refine ⟨hDL,hDU,hD0,?_,?_⟩
  · intro v
    have hA := mul_le_mul_of_nonneg_right (show (1+κ)/2≤1-κ by linarith) hd.le
    have hB := mul_le_mul_of_nonneg_right (show 1+κ≤2*(1-κ) by linarith) hd.le
    exact ⟨by linarith only [hA,hDU,(h v).1],by linarith only [hB,hDL,(h v).2]⟩
  · unfold terminalRelativeDegreeVariance forestUniformMean
    have hA := Finset.sum_le_sum (s:=(univ : Finset V)) (fun v _=>
      (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤3*κ)).mpr (hClose v))
    simp only [sq_abs,sum_const,card_univ,nsmul_eq_mul] at hA
    apply (div_le_iff₀ hN).mpr
    rw [mul_comm]
    exact hA

#print axioms native_terminal_host_degree_exact
#print axioms regular_terminal_host_degree_recenter
end
end JSP960.CriticalQuery.FixedSample
