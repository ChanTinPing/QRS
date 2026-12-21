module

public import ERResidualRaw
public import ERPublicScale
@[expose] public section

/-! The stock, collision and coverage costs after the physical cut.
The number of removed siblings is fixed before the row limit. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins

def cutTolerance (l i t : ℕ) : ℝ :=
  2*(radius i+((t+1:ℕ):ℝ))/((reserveSlots l i+t-1:ℕ):ℝ)

theorem cut_depth (l t : ℕ) :
    Tendsto (fun i => ((reserveSlots l i+t-1:ℕ):ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ (hiddenDepth_top l)
  intro i
  exact Nat.cast_le.mpr (le_trans (Nat.le_add_right _ _) (reserve_after_cut l i t))

theorem cut_tolerance_zero (l t : ℕ) : Tendsto (fun i => cutTolerance l i t) atTop (𝓝 0) := by
  have lim : Tendsto (fun i => radius i / ((reserveSlots l i+t-1:ℕ):ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => by unfold radius; positivity) (fun i => ?_) tolerance_limit
    apply (div_le_iff₀ (by exact_mod_cast cut_pos l i t : (0:ℝ)<(reserveSlots l i+t-1:ℕ))).2
    refine (tolerance_bound l i).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (le_trans (Nat.le_add_right _ _) (reserve_after_cut l i t))) (tol_pos _)
  have h : Tendsto (fun i => ((t+1:ℕ):ℝ)/((reserveSlots l i+t-1:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (cut_depth l t)
  simpa only [cutTolerance,mul_div_assoc,add_div,add_zero,mul_zero] using (lim.add h).const_mul (2:ℝ)

theorem cut_rate_zero (l t : ℕ) (C : ℝ) :
    Tendsto (fun i => 3*C*(t*cutTolerance l i t +
      2*((t:ℝ)^2/((reserveSlots l i+t-1:ℕ):ℝ)) + t*(2*(clipScale i)⁻¹))) atTop (𝓝 0) := by
  have h : Tendsto (fun i => (t:ℝ)^2/((reserveSlots l i+t-1:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (cut_depth l t)
  simpa only [Pi.inv_apply,mul_zero,add_zero] using ((((cut_tolerance_zero l t).const_mul (t:ℝ)).add
    (h.const_mul (2:ℝ))).add ((clip_top.inv_tendsto_atTop.const_mul (2:ℝ)).const_mul (t:ℝ))).const_mul (3*C)

theorem cut_coverage (A : Type) [Fintype A] {l i n t : ℕ}
    (bound : (Fintype.card (Slots (n*B l) × A):ℝ) / reserveSlots l i ≤
      (depths i:ℝ)*(clipScale i)⁻¹^4)
    {S I : Type} [Fintype S] [Fintype I]
    (hs : Fintype.card S ≤ Fintype.card (Slots (n*B l)))
    (hi : Fintype.card I = reserveSlots l i+t-1) :
    (Fintype.card (S×A):ℝ)/Fintype.card I ≤ 2*depths i*(clipScale i)⁻¹^4 := by
  have lower : (0:ℝ) < reserveSlots l i := by
    exact_mod_cast (show 0 < reserveSlots l i from by unfold reserveSlots; have := B_pos l; omega)
  have hh : (reserveSlots l i:ℝ) ≤ 2*(Fintype.card I:ℝ) := by
    have := reserve_after_cut l i t
    exact_mod_cast (show reserveSlots l i ≤ 2*Fintype.card I from by unfold reserveSlots at *; omega)
  have hi' : (0:ℝ) < Fintype.card I := by linarith
  rw [div_le_iff₀ hi']
  have b := (div_le_iff₀ lower).mp bound
  refine le_trans ?_ (le_trans b ?_)
  · rw [Fintype.card_prod,Fintype.card_prod]
    exact_mod_cast Nat.mul_le_mul_right (Fintype.card A) hs
  · convert mul_le_mul_of_nonneg_left hh
      (show 0 ≤ (depths i:ℝ)*(clipScale i)⁻¹^4 by positivity) using 1
    ring

theorem cut_raw [Nonempty A] {d : ℝ} (hd : 0 < d) (l t : ℕ)
    (p : Probe.Law A) (hp : ∀ a, 0 < p.w a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ j ≤ N d l i,
      ∀ {I S L W U V F : Type} {rev : A → A} {h : ℕ}
      [Fintype I] [Fintype S] [Fintype L] [Fintype W] [Fintype U] [Fintype V] [Fintype F]
      [Nonempty I] [Nonempty S] [NeZero (depths i)]
      (M : SingleWindowData rev I S L W U V h)
      (P : Packet A F t) (letter : F → A) (test : UnitTest A),
      Fintype.card S ≤ Fintype.card (Slots (j*B l)) →
      Fintype.card I = reserveSlots l i+t-1 →
      M.RelativeStock p (cutTolerance l i t) →
      avg (pinHistory M (depths i)) (fun a => rawError M p P letter test (pinBelief M a)) < ε := by
  obtain ⟨C,hC,hc⟩ := finite_cap p t
  filter_upwards [clip_top.eventually (eventually_gt_atTop 0),clip_balance hd A l,
    (cut_rate_zero l t C).eventually (gt_mem_nhds hε)] with i pos budget small
  intro j hj I S L W U V F rev h _ _ _ _ _ _ _ _ _ _ M P letter test hs hi near
  refine lt_of_le_of_lt (raw_average M p P letter test _ near hp (inv_pos.mpr pos)
    hC hc (cut_coverage A (budget j hj) hs hi)) ?_
  rw [hi]
  exact small

#print axioms cut_raw
#print axioms cut_rate_zero
#print axioms cut_coverage
end Response.ERLower.Macro
