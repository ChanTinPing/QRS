module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPredictorStepActual
public import BookPrivateCavitySameMStaticTrueDegreeGateHostVertexDrift
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_guarded_mean_const_le (T : Finset Offer) (good : ℕ→Graph→Prop)
    (c : ℝ) (hc : 0≤c) (n i : ℕ) (g : Graph) :
    guardedHostMean T good (fun _=>c) n i g≤c := by
  induction n generalizing i g with
  | zero =>
    simp only [guardedHostMean]
    split_ifs
    · exact le_rfl
    · exact hc
  | succ n ih =>
    by_cases hG : good i g
    · rw [guardedHostMean,ite_eq_left hG]
      by_cases hL : (liveProposals T g).Nonempty
      · have hL' : (0:ℝ)<(liveProposals T g).card := by exact_mod_cast card_pos.mpr hL
        apply (div_le_iff₀ hL').mpr
        exact (sum_le_sum fun u _=>ih (i+1) (removeOffer g u)).trans_eq (by simp [mul_comm])
      · simp [not_nonempty_iff_eq_empty.mp hL,hc]
    · simp [guardedHostMean,hG,hc]

theorem degree_gate_guarded_mean_restrict (T : Finset Offer) (A B : ℕ→Graph→Prop)
    (f : Graph→ℝ) (hf : ∀ g,0≤f g) (hAB : ∀ i g,A i g→B i g) (n i : ℕ) (g : Graph) :
    guardedHostMean T A f n i g≤guardedHostMean T B f n i g := by
  have hNon (n i : ℕ) (g : Graph) : 0≤guardedHostMean T B f n i g := by
    induction n generalizing i g with
    | zero => simp only [guardedHostMean]; split_ifs <;> simp [hf]
    | succ n ih =>
      simp only [guardedHostMean]
      split_ifs
      · exact div_nonneg (sum_nonneg fun u _=>ih (i+1) (removeOffer g u)) (by positivity)
      · exact le_rfl
  induction n generalizing i g with
  | zero =>
    by_cases h : A i g
    · simp [guardedHostMean,h,hAB i g h]
    · simpa only [guardedHostMean,ite_eq_right h] using hNon 0 i g
  | succ n ih =>
    by_cases h : A i g
    · simp only [guardedHostMean,ite_eq_left h,ite_eq_left (hAB i g h)]
      exact div_le_div_of_nonneg_right (sum_le_sum fun u _=>ih (i+1) (removeOffer g u)) (by positivity)
    · simpa only [guardedHostMean,ite_eq_right h] using hNon (n+1) i g

theorem degree_gate_actual_centered_early_drift (N i : ℕ) (base : Offer) (A : ℕ→Graph→Prop)
    (P D L : ℝ) (hP : 0≤P) (hD : 0≤D) (hL : 0<L)
    (hGeo : ∀ g,A i g→∀ e∈g,canonicalEdge e.1 e.2=e)
    (hFloor : ∀ g,A i g→L≤((liveProposals (physicalCompleteOffers N) g).card:ℝ))
    (hCap : ∀ g,A i g→∀ v : Fin N,((degreeGateVertexInventory g.toFinset v.val).card:ℝ)≤D)
    (hRaw : ∀ g,A i g→∀ e∈g.toFinset,|degreeGatePhysicalRawDrift N g base e|≤P) :
    let T := physicalCompleteOffers N
    let F := degreeGateCenteredInventoryScore N base
    guardedHostMean T A (fun g=>degreeGateVectorSq (degreeGateMeanStep
      (liveProposals T g) (degreeGatePhysicalPredictorStep F i g))) i 0 (physicalCompleteGraph N)
      ≤ (N:ℝ)*(D*P/L)^2 := by
  intro T F
  refine (degree_gate_guarded_mean_mono_terminal T A _ (fun _=>(N:ℝ)*(D*P/L)^2)
    i 0 (physicalCompleteGraph N) ?_).trans (degree_gate_guarded_mean_const_le _ _ _ (by positivity) _ _ _)
  intro g h
  have hg : A i g := by simpa using h
  have hLive := hFloor g hg
  have hLive0 := hL.trans_le hLive
  rw [show F=degreeGateCenteredInventoryScore N base from rfl,
    degree_gate_actual_centered_predictor_mean_eq N base g i (hGeo g (by simpa using hg))]
  refine (degree_gate_vector_center_energy_le _).trans ?_
  unfold degreeGateVectorSq

  calc
    _ ≤ ∑ _ : Fin N,(D*P/L)^2 := by
      apply sum_le_sum
      intro v _
      have hv : |∑ e∈degreeGateVertexInventory g.toFinset v.val,
          degreeGatePhysicalRawDrift N g base e/((liveProposals T g).card:ℝ)|≤D*P/L := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _∈degreeGateVertexInventory g.toFinset v.val,P/L := by
            apply sum_le_sum
            intro e he
            rw [abs_div,abs_of_pos hLive0]
            exact (div_le_div_of_nonneg_right (hRaw g hg e (mem_filter.mp he).1) hLive0.le).trans
              (div_le_div_of_nonneg_left hP hL hLive)
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul,mul_div_assoc]
            exact mul_le_mul_of_nonneg_right (hCap g hg v) (div_nonneg hP hL.le)
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg (show 0≤D*P/L from by positivity)] using hv)
    _ = _ := by simp

theorem degree_gate_actual_centered_late_drift (N i : ℕ) (base : Offer) (A : ℕ→Graph→Prop)
    (P Q D L : ℝ) (hP : 0≤P) (hD : 0≤D) (hL : 0<L)
    (hGeo : ∀ g,A i g→∀ e∈g,canonicalEdge e.1 e.2=e)
    (hFloor : ∀ g,A i g→L≤((liveProposals (physicalCompleteOffers N) g).card:ℝ))
    (hCap : ∀ g,A i g→∀ v : Fin N,((degreeGateVertexInventory g.toFinset v.val).card:ℝ)≤D)
    (hRaw : ∀ g,A i g→∀ e∈g.toFinset,|degreeGatePhysicalRawDrift N g base e|≤P)
    (hMean : guardedHostMean (physicalCompleteOffers N) A
      (fun g=>∑ e∈g.toFinset,|degreeGatePhysicalRawDrift N g base e|) i 0 (physicalCompleteGraph N)≤Q) :
    let T := physicalCompleteOffers N
    let F := degreeGateCenteredInventoryScore N base
    guardedHostMean T A (fun g=>degreeGateVectorSq (degreeGateMeanStep
      (liveProposals T g) (degreeGatePhysicalPredictorStep F i g))) i 0 (physicalCompleteGraph N)
      ≤ 2*D*(P*Q/L^2) := by
  intro T F
  let f (g : Graph) (v : Fin N) := ∑ e∈degreeGateVertexInventory g.toFinset v.val,
    degreeGatePhysicalRawDrift N g base e / ((liveProposals T g).card:ℝ)
  have hAbs := degree_gate_vertex_signed_absolute_divided_L2 T A i N (physicalCompleteGraph N)
    (fun g e=>degreeGatePhysicalRawDrift N g base e) List.toFinset P Q L D hRaw hMean hP hL hD hFloor hCap
  refine (degree_gate_guarded_mean_mono_terminal T A _ (fun g=>degreeGateVectorSq (f g))
    i 0 (physicalCompleteGraph N) ?_).trans hAbs
  intro g hg
  rw [show F=degreeGateCenteredInventoryScore N base from rfl,
    degree_gate_actual_centered_predictor_mean_eq N base g i (hGeo g (by simpa using hg))]
  exact degree_gate_vector_center_energy_le (f g)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
