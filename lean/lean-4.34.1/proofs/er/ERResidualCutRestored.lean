module

public import ERResidualRestoredRead
@[expose] public section

/-! Uniform replacement on the restored physical output of a true short stage. -/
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

set_option maxHeartbeats 650000 in
theorem cut_restored (hd : 0 < d) (π : Stars l A k) (rev : A → A)
    (a : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ) (τ : FactoryPort l)
    {p₀ : ℝ} (hp : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ (marginal hd π).w a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ j ≤ N d l i,
      ∀ {Z₀ Y S : Type} {m h : ℕ}
      [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S] [NeZero (depths i)] [NeZero (reserveSlots l i)]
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
      |letterGap (depths i) (reserveSlots l i) r a g (socketPrice hd π rev a g τ)
        (restoredJoint R r hr e order u (depths i) (tagWord π τ.1))| ≤ ε := by
  have h1 := (hp₀ (Classical.arbitrary A)).trans (max_one (marginal hd π) _)
  filter_upwards [cut_post hd π rev a g τ hp hp₀ (half_pos hε),
    move_both l τ.1.val a g (socketPrice hd π rev a g τ) (half_pos hε),
    actual_late_old_budget l τ.1.val hp h1] with i price move budget
  intro j hj Z₀ Y S m h _ _ _ _ _ _ b eq sym hS R r hr e V hH safe fit order u
  let _ : NeZero (reserveSlots l i + τ.1.val - 1) := ⟨(cut_pos l i τ.1.val).ne'⟩
  let _ : Nonempty (OldSlots R) := Fintype.card_pos_iff.mp (by
    rw [u.size]; have := cut_pos l i τ.1.val; omega)
  have room : ∀ x : u.Hidden, ∀ s, τ.1.val ≤ (u.state x).stock s := by
    intro x s
    refine (Nat.le_add_left _ (actualOldFloor l p₀ i)).trans ?_
    refine old_stage_common_room b R r hr e V _ hH safe fit (by rw [eq]; exact hp₀) ?_ x s
    refine (budget τ.1.val le_rfl).2.1.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
    rw [u.size,Nat.cast_add (2*m),add_sub_cancel_left]
    exact Nat.cast_le.mpr (reserve_after_cut l i τ.1.val)
  have h := restored_move R r hr e order u (depths i) (tagWord π τ.1) room
    (reserveSlots l i) (by omega) a g (socketPrice hd π rev a g τ) move
  rw [short_read_post] at h
  have q := price j hj b eq sym hS R r hr e V hH safe fit order
  have triangle (x y : ℝ) (h : |x-y| ≤ ε/2) (q : |y| ≤ ε/2) : |x| ≤ ε := by
    linarith [abs_sub_abs_le_abs_sub x y]
  exact triangle _ _ h q

#print axioms cut_restored
end Response.ERLower.Macro
