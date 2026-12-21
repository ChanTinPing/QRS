module

public import ERResidualRow
@[expose] public section

/-! Physical old-only row comparison at every fixed residual
degree. The short-prefix guard and the typed star are explicit. -/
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

open Response.SATGraph.Pairing
variable [Nonempty A]

set_option maxHeartbeats 600000 in
theorem cut_prediction {d : ℝ} (hd : 0 < d) (l t : ℕ)
    (p : Probe.Law A) {p₀ : ℝ} (hp : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a)
    (test : UnitTest A) (F : (A → ℝ) →ᵇ ℝ) (hF : ∀ x, F x = test.val x)
    (g : (Channel A) →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ j ≤ N d l i,
      ∀ {Z₀ Y J S : Type} {rev : A → A} {m h : ℕ}
      [Fintype Z₀] [Fintype Y] [Fintype J] [DecidableEq J] {root : J} [Fintype S] [NeZero (depths i)]
      (b : SingleStage rev Z₀ Y S (m+t) h (reserveSlots l i))
      (_ : b.requests = p) (_ : ∀ a, p.w (rev a) = p.w a)
      (hS : Fintype.card S ≤ Fintype.card (Slots (j*B l)))
      (R : Finset S) (r : S) (hr : r ∈ R)
      (e : Fin t ≃ SiblingSlots R r) (T : Z₀ → Prop)
      (hH : 0 < reserveSlots l i)
      (safe : bad (prefixLaw (after b.q (keep T)) b.requests m)
        (oldBandEvent (rev:=rev) R b.words b.requests (radius i+(t+1:ℕ))) < 1)
      (fit : ∀ x : Z₀ × (Fin m → A),
        oldBandEvent (rev:=rev) R b.words b.requests (radius i+(t+1:ℕ)) x →
        ∀ s, orbitDemand rev (requestCensus rev x.2) s ≤ slotCount (keptWord R (b.words x.1)) s)
      (fresh : Probe.Law (J → A)) (order : Fin t ≃ OtherPorts root),
      let u := trueShortOldStage b R r hr e T (radius i+(t+1:ℕ)) hH safe fit
      letI : NeZero (reserveSlots l i + t - 1) := ⟨(cut_pos l i t).ne'⟩
      letI : Nonempty (OldSlots R) := Fintype.card_pos_iff.mp (by
        rw [u.size]; have := cut_pos l i t; omega)
      |realRows u fresh order test (depths i) g.toContinuousMap -
        iidRows u p fresh F (depths i) g.toContinuousMap root| ≤ ε := by
  let δ := ε / (1+‖g‖)
  have den : 0 < 1+‖g‖ := by positivity
  have hδ : 0 < δ := div_pos hε den
  have hh : δ + ‖g‖*δ = ε := by rw [← one_add_mul]; unfold δ; field_simp
  have hg (x) : |g.toContinuousMap x| ≤ ‖g‖ := by
    rw [← Real.norm_eq_abs]
    exact g.norm_coe_le_norm x
  have hp' : ∀ a, 0 < p.w a := fun a => hp.trans_le (hp₀ a)
  let a := Classical.arbitrary A
  have h1 := (hp₀ a).trans (max_one p a)
  filter_upwards [cut_move hd l t hp h1 g.toContinuousMap hδ,
    row_prediction p test F g.toContinuousMap hd l t hp' hF (norm_nonneg g) hg hδ] with i step pred
  intro j hj Z₀ Y J S rev m h _ _ _ _ root _ _ b eq sym hS R r hr e T hH safe fit fresh order u
  let _ : NeZero (reserveSlots l i + t - 1) := ⟨(cut_pos l i t).ne'⟩
  let _ : Nonempty (OldSlots R) := Fintype.card_pos_iff.mp (by
    rw [u.size]; have := cut_pos l i t; omega)
  refine le_trans ?_ hh.le
  refine pred j hj sym u fresh order ((Fintype.card_subtype_le _).trans hS) rfl ?_ ?_
  · have near := old_stage_relative_stock b R r hr e T _ hH safe fit
    rw [eq] at near
    exact near
  · exact step j hj t le_rfl b (by rw [eq]; exact hp₀) hS R r hr e T hH safe fit fresh (otherWord order)

#print axioms cut_prediction
end Response.ERLower.Macro
