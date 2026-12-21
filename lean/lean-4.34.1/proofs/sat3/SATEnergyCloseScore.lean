module

public import SATEnergyCavityReduction
public import Response.SAT.Compact
@[expose] public section

/-! Uniform comparison on the compact calibrated law space.
No rate of convergence of the moment window in (9) is needed. -/
noncomputable section
open scoped Classical Topology
open MeasureTheory Filter
namespace Response.SATModel.ReverseReport.Cavity
open SAT EnergyBridge.WindowTrace
abbrev Couplings := {ν // Calibrated ρ₀ ν} × {κ // Calibrated σ₀ κ}

def q (p : Couplings) : ChannelLaw := p.1.val
def r (p : Couplings) : ChannelLaw := p.2.val
def r0 (p : Couplings) : ChannelLaw := pushPair mult_cont (q p) (q p)
def remainder (p : Couplings) := rest (q p) (r p) - rest (q p) (r0 p)

theorem q_cont : Continuous q := continuous_subtypeVal.comp continuous_fst
theorem r_cont : Continuous r := continuous_subtypeVal.comp continuous_snd
theorem remain_cont : Continuous remainder := by
  have h : MC q := MC.of_cont q_cont
  have hq (p : Couplings) : Calibrated ρ₀ (q p) := p.1.property
  have hr (p : Couplings) : Calibrated σ₀ (r p) := p.2.property
  exact (h.rest_cont (MC.of_cont r_cont) hq hr).sub
    (h.rest_cont h.product hq (fun p => (hq p).push (hq p) mult_cont mult_affine))

theorem small_rest (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ p : Couplings,
      Close m δ (q p) (r p) → remainder p < ε := by
  by_contra! hn
  choose w hw he using fun m : ℕ => hn m (1/((m:ℝ)+1)) (by positivity)
  let _ : CompactSpace {ν // Calibrated ρ₀ ν} := isCompact_iff_compactSpace.mp (channel_compact ρ₀)
  let _ : CompactSpace {κ // Calibrated σ₀ κ} := isCompact_iff_compactSpace.mp (channel_compact σ₀)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let p := (U.map w).lim
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hw' : Tendsto w U (𝓝 p) := (U.map w).le_nhds_lim
  have hm : r p = r0 p := by
    apply mixed_ext
    intro i j
    have hc := (((mixed_cont i j).comp r_cont).sub (((mixed_cont i j).comp q_cont).pow 2)).abs
    have hh : |mixed (r p) i j - (mixed (q p) i j)^2| ≤ 0 := by
      apply le_of_tendsto_of_tendsto ((hc.tendsto _).comp hw')
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).mono_left hu)
      filter_upwards [hu (eventually_ge_atTop i),hu (eventually_ge_atTop j)] with n hi hj
      exact hw n i j hi hj
    rw [r0,mult_mixed,←sq]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
  have hn' := ge_of_tendsto ((remain_cont.tendsto _).comp hw') (Eventually.of_forall he)
  rw [remainder,hm,sub_self] at hn'
  exact (not_le.mpr hε) hn'

theorem near_score (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ ν κ, Calibrated ρ₀ ν → Calibrated σ₀ κ →
      Close m δ ν κ → physical ν κ ≤ score Boundary.rate ν + ε := by
  obtain ⟨m,δ,hδ,h⟩ := small_rest ε hε
  refine ⟨m,δ,hδ,fun ν κ hν hκ hk => ?_⟩
  have hp : rest ν κ - rest ν (pushPair mult_cont ν ν) < ε := h (⟨ν,hν⟩,⟨κ,hκ⟩) hk
  rw [←physical_product]
  unfold physical
  unfold rest at hp
  linarith only [hp]

/-- Cost target remaining after (9). The actual common lifting
    witnesses must not be optimized independently in each term. -/
def VertexEstimate : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (Γ : SignedReports n) (h : CountableBayes n Γ) (K : Cavity.Arms n),
      (∀ s, reportError h.fixed K.read s ≤ δ) →
      ∃ ν κ, Nonempty (VPost K ν) ∧ Nonempty (CPost K κ) ∧
        Calibrated ρ₀ ν ∧ Calibrated σ₀ κ ∧ countableFee Γ ≤ physical ν κ + ε

def Directional : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (Γ : SignedReports n) (h : CountableBayes n Γ),
    ∃ K : Cavity.Arms n, ∀ s, reportError h.fixed K.read s ≤ ε

def extfn {A B X : Type} (f : A → B) (u : A → X) (x : X) (b : B) : X :=
  if h : ∃ a, f a = b then u h.choose else x

theorem ext_read {A B X : Type} (f : A → B) (u : A → X) (x : X)
    (h : ∀ a b, f a = f b → u a = u b) (a : A) :
    extfn f u x (f a) = u a := by
  unfold extfn
  split
  next hx => exact h _ a hx.choose_spec
  next hx => exact (hx ⟨a,rfl⟩).elim

theorem directional (h : SingleSide) : Directional := by
  intro ε hε
  filter_upwards [h ε hε] with d hd
  intro Γ hb
  obtain ⟨K,hK,he⟩ := hd Γ hb.fixed
  let L := fun a : EnergyBridge.SignedLiteralEdgeReport d => (a.1,edgeLastVariable d a.2)
  let R := fun a : EnergyBridge.SignedLiteralEdgeReport d => edgeLastClause d a.2
  let W : Cavity.Arms d := ⟨fun b t i => extfn L (K false) (Γ false) (b,t,i),
    fun t i => extfn R (K true) (Γ true) (t,i)⟩
  have hw : W.read = K := by
    funext s j
    cases s
    · exact ext_read L (K false) (Γ false)
        (fun a b h => hK.variable a b (Prod.mk.inj h).1 (Prod.mk.inj h).2) j
    · exact ext_read R (K true) (Γ true) hK.clause j
  exact ⟨W,hw.symm ▸ he⟩

theorem fixed_score (hs : SingleSide) (hp : Products) (hv : VertexEstimate)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ d : ℕ in atTop, FixedPrice d ε := by
  obtain ⟨m,γ,hγ,hm⟩ := near_score (ε/2) (by positivity)
  obtain ⟨δ,hδ,hp'⟩ := hp m γ hγ
  obtain ⟨a,ha,hv'⟩ := hv (ε/2) (by positivity)
  filter_upwards [directional hs (min δ a) (lt_min hδ ha), hp', hv'] with d hd hp'' hv''
  intro Γ h b hb
  obtain ⟨K,hK⟩ := hd Γ h
  obtain ⟨ν,κ,⟨v⟩,⟨c⟩,hν,hκ,he⟩ := hv'' Γ h K (fun s => (hK s).trans (min_le_right _ _))
  have hw := hp'' Γ h K (fun s => (hK s).trans (min_le_left _ _)) ν κ v c
  linarith only [he,hm ν κ hν hκ hw,hb.2 ν hν]

#print axioms near_score
#print axioms fixed_score
end Response.SATModel.ReverseReport.Cavity
