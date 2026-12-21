module

public import BookPrivateCavitySpectralAsymptotic
public import BookPrivateCavityLinearDepth
public import BookPrivateCavityWheelRecalibration
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Asymptotics MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.Eager
open scoped BigOperators ENNReal
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem eventually_linear_cutoff_error {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : ℝ) (n : ℕ),
      x^a ≤ D → D ≤ x → 8*Real.exp 1*D ≤ n →
      let r := x^(-a/4)
      0 < r ∧ r ≤ 1/4 ∧
      2*r*benchmark D 1+2*D*(1/2:ℝ)^n ≤ (3*r)*benchmark D 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog := IsLittleO.bound (isLittleO_log_rpow_atTop ha)
    (show 0 < Real.log 2/3 by positivity)
  have hxquarter := (tendsto_rpow_atTop (show 0 < a/4 by linarith)).eventually_ge_atTop 4
  filter_upwards [hLog,hxquarter,eventually_ge_atTop (16:ℝ)] with x hlog hx4 hx D n hD hDx hn
  let r := x^(-a/4)
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hxa : 0 < x^a := Real.rpow_pos_of_pos hx0 _
  have hD0 : 0 < D := hxa.trans_le hD
  have hr0 : 0 < r := Real.rpow_pos_of_pos hx0 _
  have hr4 : r ≤ 1/4 := by
    unfold r
    rw [neg_div,Real.rpow_neg hx0.le,← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx4
  have hxn : x^a ≤ n := by
    have he := Real.add_one_le_exp 1
    have hh : 1 ≤ 8*Real.exp 1 := by linarith
    exact hD.trans ((le_mul_of_one_le_left hD0.le hh).trans hn)
  have hge : (1/2:ℝ)^n ≤ x^(-3:ℝ) := by
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1),Real.norm_of_nonneg hxa.le] at hlog
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (show (0:ℝ)<1/2 by norm_num),
      Real.rpow_def_of_pos hx0,Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hxn hlog2.le
    nlinarith only [h,hlog]
  have hb : 1/(2*x) ≤ benchmark D 1 := by
    unfold benchmark
    rw [← one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    simp only [mul_one]
    nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) hx0.le]
  have hR : 4*x^(-1:ℝ) ≤ r := by
    change 4*x^(-1:ℝ) ≤ x^(-a/4)
    have h := Real.rpow_le_rpow_of_exponent_le hx1 (show (-1/4:ℝ) ≤ -a/4 by linarith)
    refine le_trans ?_ h
    have h4x : 4 ≤ x^(3/4:ℝ) := by
      exact hx4.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
    have hh := mul_le_mul_of_nonneg_right h4x (Real.rpow_nonneg hx0.le (-1:ℝ))
    rwa [← Real.rpow_add hx0,show (3/4:ℝ)+-1=-1/4 by norm_num] at hh
  have hSmall : 2*D*(1/2:ℝ)^n ≤ r*benchmark D 1 := by
    calc
      _ ≤ 2*x*x^(-3:ℝ) := by
        exact mul_le_mul (by linarith) hge (by positivity) (by positivity)
      _ = (4*x^(-1:ℝ))*(1/(2*x)) := by
        rw [Real.rpow_neg hx0.le,Real.rpow_neg hx0.le,Real.rpow_one,
          show x^(3:ℝ)=x^3 by exact_mod_cast (Real.rpow_natCast x 3)]
        field_simp [hx0.ne']
        ring
      _ ≤ _ := mul_le_mul hR hb (by positivity) hr0.le
  exact ⟨hr0,hr4,by linarith only [hSmall]⟩

theorem physical_resource_sqrt_le {N : ℕ} {g : Graph}
    (hSorted : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hBounds : ∀ e ∈ g.toFinset, e.2 < N) :
    Real.sqrt (Fintype.card (CutEdge g)) ≤ (N:ℝ) := by
  let f (e : CutEdge g) : Fin N × Fin N :=
    (⟨e.1.1,(hSorted _ e.2).trans (hBounds _ e.2)⟩,⟨e.1.2,hBounds _ e.2⟩)
  have hfin : Fintype.card (CutEdge g) ≤ N*N := by
    have hi : Function.Injective f := by
      intro u v h
      apply Subtype.ext
      exact Prod.ext (congrArg (fun z : Fin N × Fin N => z.1.1) h)
        (congrArg (fun z : Fin N × Fin N => z.2.1) h)
    simpa using Fintype.card_le_of_injective f hi
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by positivity, by rw [pow_two]; exact_mod_cast hfin⟩

/-- Complete deterministic route from physical live codegrees and wheel
counts to the canonical independent private book law, at linear depth. -/
theorem eventually_wheels_to_canonical_private_book
    (j k : ℕ) {a s : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (has : a ≤ s)
    (hj : 3 ≤ 2^(j+1)) (hsize : 1 ≤ s*((2^j-1:ℕ):ℝ))
    (hk : 8 ≤ (a/(2*((2^(j+1):ℕ):ℝ)))*(k:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (g : Graph) (os : List Offer) (_hw : ∀ a ∈ os.toFinset, Eligible g a),
      ∀ (D δ η : ℝ),
      (N:ℝ)^s ≤ D → D ≤ (N:ℝ) → 0 ≤ δ → δ ≤ (N:ℝ)^(-a) → η ≤ (N:ℝ)^(-a) →
      (∀ a, Eligible g a → a ∈ os.toFinset) →
      (∀ e ∈ g.toFinset, e.1 < e.2) → (∀ e ∈ g.toFinset, e.2 < N) →
      (∀ e ∈ g.toFinset, |((edgeHitChoices os.toFinset e).card:ℝ)-D| ≤ δ*D) →
      (∀ u : GraphVertex g, ∀ b : ℕ, b+3 < 2^(j+1) →
        ((motifLive (Finset.univ : Finset (WheelEmbedding N b u.1)) wheelRequired g).card:ℝ) ≤
          2*D^(b+3)) →
      (∀ u : GraphVertex g,
        ((motifLive (Finset.univ : Finset (WheelEmbedding N (2^(j+1)-3) u.1))
          wheelRequired g).card:ℝ) ≤ (1+η)*D^(2^(j+1))) →
      ∀ (_w : CutEdge g) (Root : Type*) [Fintype Root] [DecidableEq Root] (L n : ℕ),
      n-1 ≤ L → 8*Real.exp 1*D ≤ n →
      ∀ (tags : List Root) (e : Root → CutEdge g),
      let E := 3*(N:ℝ)^(-a/4)
      let J := tags.toFinset
      let mass := ((Measure.pi (fun _ : Address Root g os L => clockMeasure))
        {get | ((book (fun o => catalog (nextCall o)) n
          (rootInput tags (fun tag => {e tag}) (1:ℝ))).run get).2 = true}).toReal
      (1-E)^J.card ≤ mass / benchmark D 1 ^ J.card ∧
      mass / benchmark D 1 ^ J.card ≤ (1+E)^J.card := by
  classical
  let γ := a/(2*((2^(j+1):ℕ):ℝ))
  have hγ : 0 < γ := by unfold γ; positivity
  have hγa : γ ≤ a := by
    have hh : (1:ℝ) ≤ ((2^(j+1):ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2^(j+1) by omega)
    unfold γ
    apply (div_le_iff₀ (show 0 < 2*((2^(j+1):ℕ):ℝ) by positivity)).mpr
    nlinarith [mul_nonneg ha.le (show 0 ≤ 2*((2^(j+1):ℕ):ℝ)-1 by linarith)]
  have hNcast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsp := hNcast.eventually (eventually_actual_cavity_stability_budget k ha hγ hγa hk)
  have htrace := hNcast.eventually (eventually_wheel_trace_budget j (show (0:ℝ) ≤ 2 by norm_num) ha has hsize)
  have hcut := hNcast.eventually (eventually_linear_cutoff_error ha ha1)
  have hD4 := hNcast.eventually ((tendsto_rpow_atTop ha).eventually_ge_atTop 4)
  have hδHalf := hNcast.eventually ((tendsto_rpow_atTop ha).eventually_ge_atTop 2)
  filter_upwards [hsp,htrace,hcut,hD4,hδHalf,eventually_ge_atTop (1:ℕ)] with
    N hspN htraceN hcutN hD4N hδHalfN hN g os hw D δ η hD hDm hδ0 hδ hη
    hpool hsort hbounds hguard hwheel hmain w Root iF iD L n hn hDepth tags e
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0:ℝ) < N := by linarith
  have hDa := (Real.rpow_le_rpow_of_exponent_le hN1 has).trans hD
  have hDmin : 4 ≤ D := hD4N.trans hDa
  have hDpos : 0 < D := by linarith
  have hδhalf : δ ≤ 1/2 := by
    refine hδ.trans ?_
    rw [Real.rpow_neg hNp.le,← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hδHalfN
  obtain ⟨hc,hf,hm⟩ := physical_counts_from_live_guard g os.toFinset hw hDpos hδhalf hDmin hguard
  let Δ := ⌊2*D⌋₊
  have hΔ1 : 1 ≤ Δ := (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith)
  have hΔ2 : (Δ:ℝ) ≤ 2*D := Nat.floor_le (by positivity)
  have hHi (e : Edge) (he : e ∈ g.toFinset) : (edgeHitChoices os.toFinset e).card ≤ Δ := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    have hh := (abs_le.mp (hguard e he)).2
    have h := mul_le_mul_of_nonneg_right hδhalf hDpos.le
    linarith
  let β := (N:ℝ)^(-γ)
  let r := (N:ℝ)^(-a/4)
  have hβ : 0 ≤ β := Real.rpow_nonneg hNp.le _
  have hNo (e : CutEdge g) := (hsort e.1 e.2).ne
  have hLoc (u : GraphVertex g) :
      ‖localLinkDiscrepancy (physicalTransition g os.toFinset hw D)
        (graphLeft g) (graphRight g) u‖ ≤ δ+β := by
    apply physical_link_discrepancy_of_trace g os.toFinset hw hDpos hδ0 hβ hNo hf u j
    rw [physicalLink_trace_walk]
    have hβ' : β = (N:ℝ)^(-a/(2*((2^(j+1):ℕ):ℝ))) := by unfold β γ; rw [neg_div]
    have hBudget := htraceN D η δ hD hη hδ0 hδ
    rw [← hβ'] at hBudget
    exact physical_dyadic_walk_bound_of_wheels N j hj g os.toFinset hw hpool hsort hbounds u
      (by linarith) hΔ1 hΔ2 hHi (by norm_num) (hwheel u)
      ((div_le_iff₀ (pow_pos hDpos _)).mpr (hmain u)) hBudget
  have hGlobal := physical_local_link_to_resource g os.toFinset hw D hNo (add_nonneg hδ0 hβ) hLoc
  have hSmall := hspN (CutEdge g) D δ β (physical_resource_sqrt_le hsort hbounds)
    hDa hDm hδ0 hδ hβ le_rfl
  dsimp only at hSmall
  obtain ⟨hr,hr4,hε⟩ := hcutN D n hDa hDm hDepth
  have hε1 : 3*r ≤ 1 := by change r ≤ 1/4 at hr4; linarith
  let : Nonempty (GraphVertex g) := ⟨graphLeft g w⟩
  let A := (physicalCatalog g os.toFinset hw).toPrivateIncidence (cutCatalog_incidence _ _ _)
  have hS := (normalizedFinalTime_pos hDpos).le
  have hNon := spectralBudget_nonneg (CutEdge g) hS (show (0:ℝ) ≤ 2 by norm_num)
    (show 0 ≤ 2*(δ+β) by positivity) k
  apply canonical_private_book_calibrated_linear hw tags e n (Or.inr hn) hDpos hr hr4 hδ0
    (by norm_num) hNon _ hc hf hm hSmall _ hε hε1
  · apply transition_spectral_semigroup A (graphLeft g) (graphRight g) (graphDegree_pos g)
      hS hDpos (by norm_num) (by positivity) _ hGlobal k
    intro i
    have hcard : (A.faces i).card = ((physicalCatalog g os.toFinset hw).offers i).card :=
      toPrivateIncidence_card (physicalCatalog g os.toFinset hw) (cutCatalog_incidence _ _ _) i
    rw [hcard]
    exact hc i
  · linarith

end JSP960.BookPrivateCavity

