module

public import ERResidualGather
public import ERResidualBack
public import ERResidualGenerate
@[expose] public section

/-! Supported short observations attach all siblings to distinct old holes. -/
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

variable {Z₀ Y S J : Type} {rev : A → A} {m H t : ℕ}
  (R : Finset S) (r : S) (hr : r ∈ R)
  (e : Fin t ≃ SiblingSlots R r)
  [DecidableEq J] {root : J} (order : Fin t ≃ OtherPorts root)
variable [Fintype S] [Fintype Z₀] [Fintype Y]
  (u : SingleStage rev Z₀ Y (OldSlots R) m 0 H) (T : ℕ)
  [Fintype J] [Nonempty A] [NeZero H] [NeZero T] [Nonempty (OldSlots R)]
  (fresh : Probe.Law (J → A))

set_option maxHeartbeats 400000

theorem short_bound {X : Type} [Fintype X] [Nonempty X] (b : SingleStage rev Z₀ Y X m 0 H)
    (room : ∀ x : b.Hidden, ∀ a, t ≤ (b.state x).stock a)
    (f : (Σ _ : b.Row, Σ _ : ActualPins T X A, Fin t → Fin H) → ℝ)
    {C : ℝ} (hf : ∀ z, Function.Injective z.2.2 → f z ≤ C) :
    avg (gatherSeen order T fresh b) f ≤ C := by
  let F (y : b.Row) (a : ActualPins T X A) (l : Fin t → Fin H) (_ : b.Inside y × (J → A)) :=
    f ⟨y,a,l⟩
  have eq := gather_avg order T fresh b F
  simp only [F,avg_const] at eq
  rw [eq]
  refine (Probe.mono _ fun y => ?_).trans_eq (avg_const _ C)
  refine (Probe.mono _ fun w => ?_).trans_eq (avg_const _ C)
  refine (Probe.mono _ fun v => ?_).trans_eq (avg_const _ C)
  let M := emptyFrame b y
  let _ : Nonempty (Pairing.Attachment (M.pool w) (otherWord order v)) :=
    buffer_attachment _ _ (fun a => by rw [Fintype.card_fin]; exact room w.val a)
  let g (l : Fin t → Fin H) :=
    avg (actualStagePins b T (b.raw w.val)) fun a => f ⟨y,a,l⟩
  let h (l : Fin t → X) :=
    if Function.Injective l then C else g (Function.invFun M.numbering ∘ l)
  have he := (onePoolTable (A:=A) M.numbering).rows M.words w (M.pool w)
    (onePoolTable_exact M.holes _ (M.common w)) (otherWord order v) h
  refine le_trans ?_ (he.trans_le ?_)
  · apply Probe.mono
    intro l
    change g l ≤ h (M.numbering ∘ l)
    unfold h
    split
    next hi =>
      have hl : Function.Injective l := Function.Injective.of_comp hi
      exact (Probe.mono _ fun a => hf ⟨y,a,l⟩ hl).trans_eq (avg_const _ C)
    next =>
      have hinv : Function.invFun M.numbering ∘ (M.numbering ∘ l) = l :=
        funext fun i => Function.leftInverse_invFun M.numbering.injective (l i)
      rw [hinv]
  · exact (Probe.mono _ fun a => (ite_eq_left a.inj).le).trans_eq (avg_const _ C)

#print axioms short_bound
end Response.ERLower.Macro
