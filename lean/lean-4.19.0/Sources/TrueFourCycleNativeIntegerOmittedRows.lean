module

public import TrueFourCycleNativeActualPairedSideShape
public import BookPrivateCavityIntegerBanned
@[expose] public section

/-! Uniform omitted-parent row bounds on the same integer cut
and same globally trimmed offer catalogue as the other cavity
estimates. The dynamically chosen parent is *not* globally banned. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 1700000 in
theorem omitted_row_uniform_upper_from_perturbed_catalog
    {g : Graph} {os : List Offer}
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (n : ℕ) {D r δ B P : ℝ}
    (hD : 0<D) (hr0 : 0<r) (hr : r≤1/4) (hδ : 0≤δ) (hB : 0≤B) (hP : 0≤P)
    (hE : ∀ s∈Icc 0 (normalizedFinalTime D),
      ‖NormedSpace.exp ℝ ((-s) • physicalTransition g os.toFinset hw D)‖≤P)
    (hCount : ∀ e,(((physicalCatalog g os.toFinset hw).offers e).card:ℝ)/D≤B)
    (hForce : ∀ e,|1-(((physicalCatalog g os.toFinset hw).offers e).card:ℝ)/D|≤δ)
    (hMin : ∀ e,2≤((physicalCatalog g os.toFinset hw).offers e).card)
    (hSmall : P*normalizedFinalTime D*
      (δ+B*(3*(8*normalizedFinalTime D/D)+400*r^2))+8*normalizedFinalTime D/D < r)
    (hDepth : 4*Real.exp 1*(B*D)≤n)
    (hErr : (B*D)*(1/2:ℝ)^n≤r*benchmark D 1) :
    let C := physicalCatalog g os.toFinset hw
    ∀ e p,p∈C.offers e→∀ t∈Icc (0:ℝ) 1,C.omit (C.depthHit n) e p t≤(1+5*r)*benchmark D t := by
  intro C e p hp t ht
  have hCard (i : CutEdge g) : ((C.offers i).card:ℝ)≤B*D := (div_le_iff₀ hD).mp (hCount i)
  obtain ⟨M,hM,hV,_,_⟩ := exists_continuous_pairedOnUnit C (B:=B*D) (mul_nonneg hB hD.le) hCard
  have hChild := cutCatalog_child_nonempty os.toFinset.attach (physicalFace g os.toFinset hw)
    (physicalFace_card g os.toFinset hw) hMin
  have hWin (s : ℝ) (hs : s∈Icc (0:ℝ) (normalizedFinalTime D)) :
      ‖incZ C M D s‖+‖incU C M D s‖≤r := by
    exact (true_cavity_logtime_stable C (cutCatalog_incidence _ _ _) hChild M hM hV
      hD hr0 hr hδ hB hP hE hCount hForce hSmall s hs).trans hSmall.le
  have hInf := (cavity_omit_uniform_upper C M hM hV hChild hD (by linarith) hWin e p hp ht).1
  have hPow := depthEnvelope_linear (B*D) n (mul_nonneg hB hD.le) hDepth
  have hError := ((abs_le.mp (finite_omit_error C M hM hV (mul_nonneg hB hD.le)
    hCard n e p ht)).2.trans (mul_le_mul_of_nonneg_left hPow (mul_nonneg hB hD.le))).trans
      (hErr.trans (mul_le_mul_of_nonneg_left (benchmark_decreasing_to_final hD.le ht) hr0.le))
  have hExp := Real.exp_bound (show |r|≤1 by rw [abs_of_pos hr0]; linarith) (n:=1) (by norm_num)
  norm_num [Finset.sum_range_succ] at hExp
  have hRatio : Real.exp r/(1-r)≤1+4*r := by
    apply (div_le_iff₀ (show 0<1-r by linarith)).mpr
    rw [abs_of_pos hr0] at hExp
    nlinarith [mul_nonneg hr0.le (show 0≤1-4*r by linarith), (abs_le.mp hExp).2]
  have hC := hInf.trans (mul_le_mul_of_nonneg_right hRatio (benchmark_pos hD.le ht.1).le)
  linarith

set_option maxHeartbeats 2500000 in
theorem eventually_banned_omitted_rows_from_base_semigroup {a : ℝ} (ha : 0<a) (ha1 : a≤1) :
    ∀ᶠ x : ℝ in atTop,∀ (g : Graph) (full : Finset Offer) (sub : List Offer)
      (_hwF : ∀ T∈full,Eligible g T) (_hwS : ∀ T∈sub.toFinset,Eligible g T),
      sub.toFinset⊆full →
      ∀ D δ J P : ℝ,x^a≤D→D≤x→0≤δ→δ≤x^(-a)→0≤J→J≤x^(a/4)→
        0≤P→P≤x^(a/16)→
        (∀ s∈Icc 0 (normalizedFinalTime D),
          ‖NormedSpace.exp ℝ ((-s) • physicalTransition g full _hwF D)‖≤P) →
        (∀ e : CutEdge g,((incidence (full\sub.toFinset) e.val).card:ℝ)≤J) →
        (∀ e : CutEdge g,|((incidence full e.val).card:ℝ)-D|≤δ*D) →
        ∀ n : ℕ,8*Real.exp 1*D≤n →
        let C := physicalCatalog g sub.toFinset _hwS
        ∀ e p,p∈C.offers e→∀ t∈Icc (0:ℝ) 1,
          C.omit (C.depthHit n) e p t≤(1+5*x^(-a/4))*benchmark D t := by
  have hCut := eventually_linear_cutoff_error ha ha1
  have hSt := eventually_banned_scalar_stability ha
  have hLog := Asymptotics.IsLittleO.bound (isLittleO_log_rpow_atTop (show 0<a/16 by linarith))
    (show (0:ℝ)<1 by norm_num)
  have hDsmall := (tendsto_rpow_atTop ha).eventually_ge_atTop 4
  filter_upwards [hCut,hSt,hLog,hDsmall,eventually_ge_atTop (3:ℝ)] with
    x hCutx hStx hLogx hDx hx g full sub hwF hwS hSub D δ J P hDlo hDhi hδ0 hδ hJ0 hJ hP0 hP
    hOrig hPer hLive n hDepth
  let S := normalizedFinalTime D
  let Q := P*Real.exp (P*S*(2*J/D))
  have hx1 : 1≤x := by linarith
  have hx0 : 0<x := by linarith
  have hD4 : 4≤D := hDx.trans hDlo
  have hD0 : 0<D := by linarith
  have hS0 : 0≤S := (normalizedFinalTime_pos hD0).le
  rw [Real.norm_of_nonneg (Real.log_nonneg hx1),Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),one_mul] at hLogx
  have hS := (normalizedFinalTime_le_log hx hD0 hDhi).trans hLogx
  obtain ⟨hd0,hdHalf,hQ0,_,hBudget⟩ := hStx D S P δ J hDlo hS0 hS hP0 hP hδ0 hδ hJ0 hJ
  have hSem := physical_banned_semigroup_bound g full hwF sub.toFinset hSub hwS hD0 hJ0 hP0 hPer hOrig
  obtain ⟨hC,hFr,hMin⟩ := physical_banned_counts g full sub.toFinset hSub hwS hD0 hD4 hdHalf hPer hLive
  obtain ⟨hr0,hr4,hErr⟩ := hCutx D n hDlo hDhi hDepth
  exact omitted_row_uniform_upper_from_perturbed_catalog hwS n hD0 hr0 hr4 hd0 (by norm_num) hQ0
    hSem hC hFr hMin hBudget (by linarith) (by linarith only [hErr])

set_option maxHeartbeats 2800000 in
theorem eventually_sharedIntegerCut_banned_omitted_rows {a : ℝ} (ha : 0<a)
    (haε : a ≤ 2*(1/10000000000:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (g : Graph) (os sub : List Offer)
        (_hwF : ∀ t ∈ os.toFinset,Eligible g t)
        (_hwS : ∀ t ∈ sub.toFinset,Eligible g t),
      let x := (N:ℝ)
      let H := actualCut (1/10000000000:ℝ) N
      let m₀ := (N.choose 2:ℝ)
      let D := wheelCutDensity N m₀ H
      sub.toFinset⊆os.toFinset →
      (∀ t,Eligible g t→t∈os.toFinset) →
      (∀ e∈g.toFinset,e.1<e.2) → (∀ e∈g.toFinset,e.2<N) →
      (∀ e∈g.toFinset,|((edgeHitChoices os.toFinset e).card:ℝ)-D|≤x^(-a)*D) →
      wheelGuard N H (2^(33+1)-3) m₀ (x^(-a/4)) H g →
      ∀ (_w : CutEdge g) (J : ℝ),0≤J→J≤x^(a/4) →
      (∀ e : CutEdge g,((incidence (os.toFinset\sub.toFinset) e.val).card:ℝ)≤J) →
      ∀ n : ℕ,8*Real.exp 1*D≤n →
      let C := physicalCatalog g sub.toFinset _hwS
      ∀ e p,p∈C.offers e→∀ t∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p t≤(1+5*x^(-a/4))*benchmark D t := by
  have hcast : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsem := eventually_sharedIntegerCut_semigroup ha (show 0<a/16 by linarith)
    (by linarith only [ha,haε])
  have hbase := hcast.eventually (eventually_banned_omitted_rows_from_base_semigroup ha (by linarith only [haε]))
  filter_upwards [hsem,hbase,eventually_ge_atTop (12:ℕ)] with N hsemN hbaseN hN
  intro g os sub hwF hwS
  dsimp only
  intro hSub hPool hSort hBound hRow hWheel w J hJ0 hJ hBanned
  let x : ℝ := N
  let H := actualCut (1/10000000000:ℝ) N
  let D := wheelCutDensity N (N.choose 2:ℝ) H
  have hx1 : 1≤x := by change (1:ℝ)≤(N:ℝ); exact_mod_cast (show 1≤N by omega)
  have hx0 : 0≤x := by positivity
  have hScale := wheel_integerCut_corridor hN (show 0≤(1/10000000000:ℝ) by norm_num)
    (by norm_num) H le_rfl
  have hD : x^a≤D := (Real.rpow_le_rpow_of_exponent_le hx1 haε).trans hScale.2.2.1
  apply hbaseN g os.toFinset sub hwF hwS hSub D (x^(-a)) J (x^(a/16)) hD hScale.2.2.2
    (Real.rpow_nonneg hx0 _) le_rfl hJ0 hJ (Real.rpow_nonneg hx0 _) le_rfl
    (hsemN g os hwF hPool hSort hBound hRow hWheel w) hBanned
  intro e
  have hE : edgeHitChoices os.toFinset e.val=incidence os.toFinset e.val := by
    ext t
    simp [edgeHitChoices,incidence,mem_faceEdges]
  rw [←hE]
  exact hRow e.val e.property

end
end JSP960.TrueFourCycle

