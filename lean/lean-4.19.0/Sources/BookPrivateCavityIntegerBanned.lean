module

public import BookPrivateCavityIntegerSemigroup
public import BookPrivateCavityBannedSingletonIntegration
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Asymptotics MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.Eager
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathEnvelope
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem eventually_sharedIntegerCut_semigroup
    {a v : ℝ} (ha : 0<a) (hv : 0<v) (haε : a/4≤2*(1/10000000000:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (g : Graph) (os : List Offer) (_hw : ∀ t ∈ os.toFinset, Eligible g t),
      let x := (N:ℝ)
      let H := actualCut (1/10000000000) N
      let m₀ := (N.choose 2:ℝ)
      let D := wheelCutDensity N m₀ H
      (∀ t, Eligible g t → t ∈ os.toFinset) →
      (∀ e ∈ g.toFinset,e.1 < e.2) → (∀ e ∈ g.toFinset,e.2 < N) →
      (∀ e ∈ g.toFinset, |((edgeHitChoices os.toFinset e).card:ℝ)-D| ≤ x^(-a)*D) →
      wheelGuard N H (2^(33+1)-3) m₀ (x^(-a/4)) H g →
      ∀ (_w : CutEdge g), ∀ t ∈ Icc 0 (normalizedFinalTime D),
        ‖NormedSpace.exp ℝ ((-t) • physicalTransition g os.toFinset _hw D)‖ ≤ x^v := by
  let γ : ℝ := (a/4)/(2*((2^(33+1):ℕ):ℝ))
  have hγ : 0<γ := by unfold γ; positivity
  obtain ⟨k,hk⟩ := exists_nat_ge ((8:ℝ)/γ)
  have hk' : 8≤γ*(k:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hγ).mp hk
  exact eventually_integerCut_semigroup ha hv (by norm_num) (by norm_num) haε 33 k
    (by norm_num) (by norm_num) hk'


theorem eventually_sharedIntegerCut_banned_singleton {a : ℝ} (ha : 0<a)
    (haε : a ≤ 2*(1/10000000000:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (g : Graph) (os sub : List Offer)
        (_hwF : ∀ t ∈ os.toFinset, Eligible g t)
        (_hwS : ∀ t ∈ sub.toFinset, Eligible g t),
      let x := (N:ℝ)
      let H := actualCut (1/10000000000:ℝ) N
      let m₀ := (N.choose 2:ℝ)
      let D := wheelCutDensity N m₀ H
      sub.toFinset ⊆ os.toFinset →
      (∀ t, Eligible g t → t ∈ os.toFinset) →
      (∀ e ∈ g.toFinset,e.1 < e.2) → (∀ e ∈ g.toFinset,e.2 < N) →
      (∀ e ∈ g.toFinset, |((edgeHitChoices os.toFinset e).card:ℝ)-D| ≤ x^(-a)*D) →
      wheelGuard N H (2^(33+1)-3) m₀ (x^(-a/4)) H g →
      ∀ (_w : CutEdge g) (J : ℝ), 0 ≤ J → J ≤ x^(a/4) →
      (∀ e : CutEdge g, ((incidence (os.toFinset \ sub.toFinset) e.1).card:ℝ) ≤ J) →
      ∀ (Root : Type*) [Fintype Root] (L n : ℕ),
      8*Real.exp 1*D ≤ n →
      ∀ (c : Call Root g sub L) (e : CutEdge g),
      c.focus = {e} → c.parent = none →
      (n = 0 ∨ c.history.back.length+(n-1) ≤ L) →
      ∀ t ∈ Icc 0 1,
        (1-3*x^(-a/4))*benchmark D t ≤ (callMass c n t).toReal ∧
        (callMass c n t).toReal ≤ (1+3*x^(-a/4))*benchmark D t := by
  have hcast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsem := eventually_sharedIntegerCut_semigroup ha (show 0<a/16 by linarith)
    (by linarith only [ha, haε])
  have hbase := hcast.eventually (eventually_banned_singleton_from_base_semigroup ha (by linarith only [haε]))
  filter_upwards [hsem,hbase,eventually_ge_atTop (12:ℕ)] with N hsemN hbaseN hN
  intro g os sub hwF hwS
  dsimp only
  intro hSub hpool hsort hbound hrow hwheel w J hJ0 hJ hBanned
  let x : ℝ := N
  let H := actualCut (1/10000000000:ℝ) N
  let D := wheelCutDensity N (N.choose 2:ℝ) H
  have hx1 : 1 ≤ x := by
    change (1:ℝ)≤(N:ℝ)
    exact_mod_cast (show 1≤N by omega)
  have hx0 : 0 ≤ x := by positivity
  have hScale := wheel_integerCut_corridor hN (show 0≤(1/10000000000:ℝ) by norm_num)
    (by norm_num) H le_rfl
  have hD : x^a ≤ D := (Real.rpow_le_rpow_of_exponent_le hx1 haε).trans hScale.2.2.1
  apply hbaseN g os.toFinset sub hwF hwS hSub D (x^(-a)) J (x^(a/16))
      hD hScale.2.2.2 (Real.rpow_nonneg hx0 _) le_rfl hJ0 hJ
      (Real.rpow_nonneg hx0 _) le_rfl (hsemN g os hwF hpool hsort hbound hrow hwheel w) hBanned
  intro e
  have hE : edgeHitChoices os.toFinset e.1 = incidence os.toFinset e.1 := by
    ext t
    simp [edgeHitChoices,incidence,mem_faceEdges]
  rw [←hE]
  exact hrow e.1 e.2

theorem eventually_sharedIntegerCut_banned_pair {a : ℝ} (ha : 0<a)
    (haε : a ≤ 2*(1/10000000000:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (g : Graph) (os sub : List Offer)
        (_hwF : ∀ t ∈ os.toFinset, Eligible g t)
        (_hwS : ∀ t ∈ sub.toFinset, Eligible g t),
      let x := (N:ℝ)
      let H := actualCut (1/10000000000:ℝ) N
      let m₀ := (N.choose 2:ℝ)
      let D := wheelCutDensity N m₀ H
      sub.toFinset ⊆ os.toFinset →
      (∀ t, Eligible g t → t ∈ os.toFinset) →
      (∀ e ∈ g.toFinset,e.1 < e.2) → (∀ e ∈ g.toFinset,e.2 < N) →
      (∀ e ∈ g.toFinset, |((edgeHitChoices os.toFinset e).card:ℝ)-D| ≤ x^(-a)*D) →
      wheelGuard N H (2^(33+1)-3) m₀ (x^(-a/4)) H g →
      ∀ (_w : CutEdge g) (J : ℝ), 0 ≤ J → J ≤ x^(a/4) →
      (∀ e : CutEdge g, ((incidence (os.toFinset \ sub.toFinset) e.1).card:ℝ) ≤ J) →
      ∀ (Root : Type*) [Fintype Root] (L n : ℕ),
      8*Real.exp 1*D ≤ n →
      ∀ (c : Call Root g sub L) (e f : CutEdge g),
      e ≠ f → c.focus = {e,f} → c.parent = none →
      (n = 0 ∨ c.history.back.length+(n-1) ≤ L) →
      ∀ parent : Offer, parent ∉ sub.toFinset →
      e.1 ∈ faceEdges parent → f.1 ∈ faceEdges parent →
      ∀ t ∈ Icc 0 1,
        (1-3*x^(-a/4))^2*weight D t ≤ (callMass c n t).toReal ∧
        (callMass c n t).toReal ≤ (1+3*x^(-a/4))^2*weight D t := by
  have hcast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsem := eventually_sharedIntegerCut_semigroup ha (show 0<a/16 by linarith)
    (by linarith only [ha, haε])
  have hbase := hcast.eventually (eventually_banned_pair_from_base_semigroup ha (by linarith only [haε]))
  filter_upwards [hsem,hbase,eventually_ge_atTop (12:ℕ)] with N hsemN hbaseN hN
  intro g os sub hwF hwS
  dsimp only
  intro hSub hpool hsort hbound hrow hwheel w J hJ0 hJ hBanned
  let x : ℝ := N
  let H := actualCut (1/10000000000:ℝ) N
  let D := wheelCutDensity N (N.choose 2:ℝ) H
  have hx1 : 1 ≤ x := by
    change (1:ℝ)≤(N:ℝ)
    exact_mod_cast (show 1≤N by omega)
  have hx0 : 0 ≤ x := by positivity
  have hScale := wheel_integerCut_corridor hN (show 0≤(1/10000000000:ℝ) by norm_num)
    (by norm_num) H le_rfl
  have hD : x^a ≤ D := (Real.rpow_le_rpow_of_exponent_le hx1 haε).trans hScale.2.2.1
  apply hbaseN g os.toFinset sub hwF hwS hSub D (x^(-a)) J (x^(a/16))
      hD hScale.2.2.2 (Real.rpow_nonneg hx0 _) le_rfl hJ0 hJ
      (Real.rpow_nonneg hx0 _) le_rfl (hsemN g os hwF hpool hsort hbound hrow hwheel w) hBanned
  intro e
  have hE : edgeHitChoices os.toFinset e.1 = incidence os.toFinset e.1 := by
    ext t
    simp [edgeHitChoices,incidence,mem_faceEdges]
  rw [←hE]
  exact hrow e.1 e.2

end JSP960.BookPrivateCavity

