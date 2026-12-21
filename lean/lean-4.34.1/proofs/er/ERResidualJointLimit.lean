module

public import ERResidualMonomial
@[expose] public section

/-! The unscaled finite mixed moment on the true short row.
All reported posteriors are computed before averaging. -/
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

variable [Nonempty A] {Z₀ Y S J : Type}
  [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S] [Fintype J] [DecidableEq J]
  {m H t : ℕ} [NeZero H] {rev : A → A} (u : SingleStage rev Z₀ Y S m 0 H)
  (p : Probe.Law A) {root : J} (fresh : Probe.Law (J → A)) (e : Fin t ≃ OtherPorts root)
  (T : ℕ) [NeZero T] (j : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ)

def observedRows :=
  avg u.rowLaw fun y => observedMonomial (emptyFrame u y) fresh e T j g

theorem rows_unscaled :
    |observedRows u fresh e T j g -
      iidRows u p fresh (clippedMonomial j) T g.toContinuousMap root| =
    testSize j * |realRows u fresh e (unitMonomial j) T g.toContinuousMap -
      iidRows u p fresh (scaledMonomial j) T g.toContinuousMap root| := by
  rw [← abs_of_pos (testSize_pos j),← abs_mul,mul_sub]
  unfold realRows observedRows iidRows
  rw [← Probe.scale,← Probe.scale]
  simp_rw [real_unscaled,independent_unscaled]

open Response.SATGraph.Pairing
set_option maxHeartbeats 500000 in
theorem cut_joint_limit {d : ℝ} (hd : 0 < d) (l t : ℕ)
    (p : Probe.Law A) {p₀ : ℝ} (hp : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a)
    (a : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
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
      |observedRows u fresh order (depths i) a g -
        iidRows u p fresh (clippedMonomial a) (depths i) g.toContinuousMap root| ≤ ε := by
  have rate := cut_prediction hd l t p hp hp₀ (unitMonomial a) (scaledMonomial a)
    (scaledMonomial_read a) g (div_pos hε (testSize_pos a))
  filter_upwards [rate] with i step
  intro j hj Z₀ Y J S rev m h _ _ _ _ root _ _ b eq sym hS R r hr e T hH safe fit fresh order u
  let _ : NeZero (reserveSlots l i + t - 1) := ⟨(cut_pos l i t).ne'⟩
  let _ : Nonempty (OldSlots R) := Fintype.card_pos_iff.mp (by
    rw [u.size]; have := cut_pos l i t; omega)
  rw [rows_unscaled,mul_comm]
  exact (le_div_iff₀ (testSize_pos a)).mp
    (step j hj b eq sym hS R r hr e T hH safe fit fresh order)

#print axioms cut_joint_limit
end Response.ERLower.Macro
