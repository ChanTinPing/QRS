module

public import ERResidualReverse
@[expose] public section

/-! Both terms are now evaluated on the same post-attachment record
with a common old channel. The iid predictor no longer appears. -/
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
variable [Nonempty A] {Z₀ Y S : Type}
  [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
  {m H : ℕ} [NeZero H] {rev : A → A} (u : SingleStage rev Z₀ Y S m 0 H)
  {l k : ℕ} {d : ℝ} (hd : 0 < d) (π : Stars l A k)
  (T : ℕ) [NeZero T] (a : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ)
  (τ : FactoryPort l) (order : Fin τ.1.val ≃ OtherPorts τ.2)

def postRows :=
  avg u.rowLaw fun y =>
    let M := emptyFrame u y
    postPrice M (tagWord π τ.1) (oldOffer M (otherWord order)) T (socketPrice hd π rev a g τ)

def postGap :=
  observedRows u (tagWord π τ.1) order T a g - postRows u hd π T a g τ order

theorem post_bound :
    |postGap u hd π T a g τ order| ≤
      |observedRows u (tagWord π τ.1) order T a g -
        iidRows u (marginal hd π) (tagWord π τ.1) (clippedMonomial a) T g.toContinuousMap τ.2| +
      rowMove u (tagWord π τ.1) (otherWord order) T (socketPrice hd π rev a g τ).toContinuousMap := by
  unfold postGap
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [iidRows,postRows,← Reverse.avg_sub]
  apply Reverse.avg_abs
  intro y
  exact return_motion (emptyFrame u y) (tagWord π τ.1) (oldOffer _ (otherWord order)) T hd π a g τ

set_option maxHeartbeats 650000 in
theorem cut_post (hd : 0 < d) (π : Stars l A k) (rev : A → A)
    (a : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ) (τ : FactoryPort l)
    {p₀ : ℝ} (hp : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ (marginal hd π).w a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ j ≤ N d l i,
      ∀ {Z₀ Y S : Type} {m h : ℕ}
      [Fintype Z₀] [Fintype Y] [Fintype S] [NeZero (depths i)]
      (b : SingleStage rev Z₀ Y S (m+τ.1.val) h (reserveSlots l i))
      (_ : b.requests = (marginal hd π)) (_ : ∀ a, (marginal hd π).w (rev a) = (marginal hd π).w a)
      (hS : Fintype.card S ≤ Fintype.card (Slots (j*B l)))
      (R : Finset S) (r : S) (hr : r ∈ R)
      (e : Fin τ.1.val ≃ SiblingSlots R r) (T : Z₀ → Prop)
      (hH : 0 < reserveSlots l i)
      (safe : bad (prefixLaw (after b.q (keep T)) b.requests m)
        (oldBandEvent (rev:=rev) R b.words b.requests (radius i+(τ.1.val+1:ℕ))) < 1)
      (fit : ∀ x : Z₀ × (Fin m → A),
        oldBandEvent (rev:=rev) R b.words b.requests (radius i+(τ.1.val+1:ℕ)) x →
        ∀ s, orbitDemand rev (requestCensus rev x.2) s ≤ slotCount (keptWord R (b.words x.1)) s)
      (order : Fin τ.1.val ≃ OtherPorts τ.2),
      let u := trueShortOldStage b R r hr e T (radius i+(τ.1.val+1:ℕ)) hH safe fit
      letI : NeZero (reserveSlots l i + τ.1.val - 1) := ⟨(cut_pos l i τ.1.val).ne'⟩
      letI : Nonempty (OldSlots R) := Fintype.card_pos_iff.mp (by
        rw [u.size]; have := cut_pos l i τ.1.val; omega)
      |postGap u hd π (depths i) a g τ order| ≤ ε := by
  let p := marginal hd π
  have h1 := (hp₀ (Classical.arbitrary A)).trans (max_one p _)
  filter_upwards [cut_joint_limit hd l τ.1.val p hp hp₀ a g (half_pos hε),
    cut_move hd l τ.1.val hp h1 (socketPrice hd π rev a g τ).toContinuousMap (half_pos hε)]
      with i price move
  intro j hj Z₀ Y S m h _ _ _ _ b eq sym hS R r hr e V hH safe fit order u
  let _ : NeZero (reserveSlots l i + τ.1.val - 1) := ⟨(cut_pos l i τ.1.val).ne'⟩
  let _ : Nonempty (OldSlots R) := Fintype.card_pos_iff.mp (by
    rw [u.size]; have := cut_pos l i τ.1.val; omega)
  refine (post_bound u hd π (depths i) a g τ order).trans ?_
  exact (add_le_add (price j hj b eq sym hS R r hr e V hH safe fit (tagWord π τ.1) order)
    (move j hj τ.1.val le_rfl b (by rw [eq]; exact hp₀) hS R r hr e V hH safe fit
      (tagWord π τ.1) (otherWord order))).trans_eq (add_halves ε)

#print axioms cut_post
end Response.ERLower.Macro
