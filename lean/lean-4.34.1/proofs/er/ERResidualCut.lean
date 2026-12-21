module

public import ERResidualOld
@[expose] public section

/-! The full old row law after the physical cut. All public tags and
graphs share a single modulus, including residual degree zero. -/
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

theorem reserve_after_cut (l i t : ℕ) :
    hiddenPairs l i+B l ≤ reserveSlots l i + t - 1 := by
  unfold reserveSlots
  have := B_pos l
  omega

theorem cut_pos (l i t : ℕ) : 0 < reserveSlots l i + t - 1 :=
  lt_of_lt_of_le (by have := B_pos l; omega) (reserve_after_cut l i t)

section
variable {S Z₀ Y F : Type} [Fintype Z₀] [Fintype Y] [Fintype F] [Fintype S]
   {rev : A → A} {m H t : ℕ}
   (b : SingleStage rev Z₀ Y S m 0 H)

def emptyFrame (y : b.Row) :=
  oldPoolFrame (b.posterior y) (fun w => b.tags w.val) (fun w => b.state w.val) y.val.2
    (fun w => congrArg Prod.snd w.property) (b.holeNumbering y)

def rowMove [NeZero H] [Nonempty S] (fresh : Probe.Law F) (word : F → Fin t → A)
    (T : ℕ) [NeZero T] (g : C(Channel A,ℝ)) :=
  avg b.rowLaw fun y => jointGap (emptyFrame b y) fresh (oldOffer (emptyFrame b y) word) T g
end


theorem row_move {d : ℝ} (hd : 0 < d) (l K : ℕ) {p₀ : ℝ} (hp : 0 < p₀) (hp₁ : p₀ ≤ 1)
    (g : C(Channel A,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ j ≤ N d l i, ∀ t ≤ K,
      ∀ {Z₀ Y F S : Type} {rev : A → A} {m H : ℕ}
      [Fintype Z₀] [Fintype Y] [Fintype F] [Fintype S] [NeZero (depths i)] [Nonempty S] [NeZero H]
      (b : SingleStage rev Z₀ Y S m 0 H)
      (fresh : Probe.Law F) (word : F → Fin t → A),
      Fintype.card S ≤ Fintype.card (Slots (j*B l)) → H = reserveSlots l i + t - 1 →
      (∀ w a, actualOldFloor l p₀ i + t ≤ (b.state w).stock a) →
      rowMove b fresh word (depths i) g ≤ ε := by
  filter_upwards [old_move hd l K hp hp₁ g hε] with i step
  intro j hj t ht Z₀ Y F S rev m H _ _ _ _ _ _ _ b fresh word hs hH room
  unfold rowMove
  refine (Probe.mono b.rowLaw fun y => ?_).trans_eq (avg_const _ ε)
  exact (step j hj t ht (emptyFrame b y) fresh word hs ((Fintype.card_fin _).trans hH)
    (fun w a => room w.val a)).le

set_option maxHeartbeats 550000 in
theorem cut_move {d : ℝ} (hd : 0 < d) (l K : ℕ) {p₀ : ℝ} (hp : 0 < p₀) (hp₁ : p₀ ≤ 1)
    (g : C(Channel A,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ j ≤ N d l i, ∀ t ≤ K,
      ∀ {Z₀ Y F S : Type} {rev : A → A} {m h : ℕ}
      [Fintype Z₀] [Fintype Y] [Fintype F] [Fintype S] [NeZero (depths i)]
      (b : SingleStage rev Z₀ Y S (m+t) h (reserveSlots l i))
      (_ : ∀ a, p₀ ≤ b.requests.w a)
      (hS : Fintype.card S ≤ Fintype.card (Slots (j*B l)))
      (R : Finset S) (r : S) (hr : r ∈ R)
      (e : Fin t ≃ SiblingSlots R r) (T : Z₀ → Prop)
      (hH : 0 < reserveSlots l i)
      (safe : bad (prefixLaw (after b.q (keep T)) b.requests m)
        (oldBandEvent (rev:=rev) R b.words b.requests (radius i+(t+1:ℕ))) < 1)
      (fit : ∀ x : Z₀ × (Fin m → A),
        oldBandEvent (rev:=rev) R b.words b.requests (radius i+(t+1:ℕ)) x →
        ∀ s, orbitDemand rev (requestCensus rev x.2) s ≤ slotCount (keptWord R (b.words x.1)) s)
      (fresh : Probe.Law F) (word : F → Fin t → A),
      let u := trueShortOldStage b R r hr e T (radius i+(t+1:ℕ)) hH safe fit
      letI : NeZero (reserveSlots l i + t - 1) := ⟨(cut_pos l i t).ne'⟩
      letI : Nonempty (OldSlots R) := Fintype.card_pos_iff.mp (by
        rw [u.size]; have := cut_pos l i t; omega)
      rowMove u fresh word (depths i) g ≤ ε := by
  filter_upwards [row_move hd l K hp hp₁ g hε,actual_late_old_budget l K hp hp₁] with i step budget
  intro j hj t ht Z₀ Y F S rev m h _ _ _ _ _ b hp' hS R r hr e T hH safe fit fresh word u
  let _ : NeZero (reserveSlots l i + t - 1) := ⟨(cut_pos l i t).ne'⟩
  let _ : Nonempty (OldSlots R) := Fintype.card_pos_iff.mp (by
    rw [u.size]; have := cut_pos l i t; omega)
  refine step j hj t ht u fresh word ((Fintype.card_subtype_le _).trans hS) rfl ?_
  intro w a
  refine old_stage_common_room b R r hr e T _ hH safe fit hp' ?_ w a
  refine (budget t ht).2.1.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
  rw [u.size,Nat.cast_add (2*m),add_sub_cancel_left]
  exact Nat.cast_le.mpr (reserve_after_cut l i t)

#print axioms cut_move
end Response.ERLower.Macro
