module

public import RemovalTerminalLawEarlyTrackingBootstrap
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

/-- One accepted deletion, with the real pair count normalized by p².
The mean-field factor in the weighted step is 6/m-9/m². -/
theorem allPair_normalized_step (T : Finset Offer)
    (g : Graph) (e : Edge) (u : Offer) (m₀ : ℝ)
    (hnd : g.Nodup)
    (hm : 3 < (g.toFinset.card:ℝ)) :
    let m := (g.toFinset.card:ℝ);
    let C := ((allPairWedges T g e).card:ℝ);
    let p := m/m₀;
    let p' := (m-3)/m₀;
    ((allPairWedges T (removeOffer g u) e).card:ℝ)/p'^2-C/p^2 =
      ((6/m-9/m^2)*C-trackedLoss T g e u)/p'^2 := by
  let m := (g.toFinset.card:ℝ)
  let C := ((allPairWedges T g e).card:ℝ)
  have hA := allPairKilled_card T g hnd e u
  have hc : (allPairWedges T (removeOffer g u) e).card ≤ (allPairWedges T g e).card := by
    apply Finset.card_le_card
    intro w hw
    simp only [allPairWedges,Finset.mem_filter] at hw ⊢
    exact ⟨hw.1,hw.2.1,mem_of_mem_remove hw.2.2.1,mem_of_mem_remove hw.2.2.2⟩
  have hLoss := congrArg (fun x : ℕ => (x:ℝ)) hA

  rw [Nat.cast_sub hc] at hLoss
  change trackedLoss T g e u=C-((allPairWedges T (removeOffer g u) e).card:ℝ) at hLoss
  change _/((m-3)/m₀)^2-C/(m/m₀)^2 =
      ((6/m-9/m^2)*C-trackedLoss T g e u)/((m-3)/m₀)^2
  have hp : 0 < m := by linarith
  have hm' : 0 < m-3 := by linarith
  rw [hLoss]
  field_simp [hp.ne',hm'.ne']
  ring

/-- Sum the sharp normalized innovation variance across the accepted grid.
The extra inverse powers telescope without a factor of log-density. -/
theorem allPair_inverse_square_budget (m₀ : ℝ) (n : ℕ)
    (hm : 0 < m₀-3*(n:ℝ)) :
    (∑ i ∈ Finset.range n, 3/((m₀-3*(i:ℝ))*(m₀-3*((i+1:ℕ):ℝ))^2)) ≤
      1/(m₀-3*(n:ℝ))^2 - 1/m₀^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let m := m₀-3*(n:ℝ)
    let m' := m-3
    have hn : (m₀-3*((n+1:ℕ):ℝ)) = m' := by dsimp [m',m];push_cast;ring
    have hp' : 0 < m' := hn ▸ hm
    have hp : 0 < m := by dsimp [m'] at hp'; linarith
    have hh : 3/(m*m'^2) ≤ 1/m'^2-1/m^2 := by
      have he : 1/m'^2-1/m^2 = 3*(m+m')/(m^2*m'^2) := by
        field_simp [hp.ne',hp'.ne']
        dsimp [m']
        ring
      rw [he]
      have hf : 3/(m*m'^2)=3*m/(m^2*m'^2) := by
        field_simp [hp.ne',hp'.ne']

      rw [hf]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [Finset.sum_range_succ,hn]
    change _+3/(m*m'^2) ≤ _
    have h := ih hp
    change _ ≤ 1/m^2-1/m₀^2 at h
    linarith

/-- Algebraically separate signed arm residual and true deterministic
normalization curvature on the real history. -/
theorem allPair_normalized_drift_exact (T : Finset Offer) (F : Finset Edge)
    (g : Graph) (e : Edge) (m₀ : ℝ)
    (hm : g.toFinset.Nonempty) (hA : (ordinaryChoices T g F).Nonempty) :
    let m := (g.toFinset.card:ℝ);
    let C := ((allPairWedges T g e).card:ℝ);
    let p' := (m-3)/m₀;
    ((6/m-9/m^2)*C - trackedDrift T g F e)/p'^2 =
      -((9*C/m^2)+signedArmCorrection T F g e/((ordinaryChoices T g F).card:ℝ))/p'^2 := by
  dsimp
  rw [actual_tracking_signed_drift T F g e hm hA]
  ring

end JSP960.RemovalTerminalLaw
