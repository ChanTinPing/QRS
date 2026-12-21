module

public import ERResidualAgreement
public import ERResidualGuardedBound
public import ERReportActualD2
@[expose] public section

/-! The only remaining identification concerns the guarded finite experiment. -/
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

open Response.SATGraph.Pairing Response.Observation
variable [Nonempty A] {l k : ℕ} {d : ℝ}


theorem matched_short {Z₀ Y S : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
    {rev : A → A} {n h i : ℕ} [NeZero (depths i)]
    (π : Stars l A k) (τ : FactoryPort l) (b : SingleStage rev Z₀ Y S (n+τ.1.val) h (reserveSlots l i))
    (R : Finset S) (r : S) (hr : r ∈ R) (e : Fin τ.1.val ≃ SiblingSlots R r)
    (order : Fin τ.1.val ≃ OtherPorts τ.2) [Nonempty (OldSlots R)]
    [NeZero (reserveSlots l i+τ.1.val-1)] (V : Z₀ → Prop) (hH : 0 < reserveSlots l i)
    (tag : S → Y → FactoryPort l) {p₀ : ℝ} (hp₀ : ∀ s, p₀ ≤ b.requests.w s)
    (slack : (τ.1.val:ℝ)+2*(radius i+(τ.1.val+1:ℕ)) ≤
      ((Fintype.card (OldSlots R):ℝ)-((2*n:ℕ):ℝ))*p₀)
    (safe : bad (prefixLaw (after b.q (keep V)) b.requests n)
        (oldBandEvent (rev:=rev) R b.words b.requests (radius i+(τ.1.val+1:ℕ))) < 1)
    (same : Matches (T:=depths i) π τ b R r hr e order V (radius i+(τ.1.val+1:ℕ)) hH)
    {δ : ℝ} (close : guardedDistance b (depths i) R r hr V
      (radius i+(τ.1.val+1:ℕ)) tag τ ≤ δ) :
    HasShort π rev i τ b r δ (letterNomination b (depths i) tag r τ) := by
  let fit := fun (x : Z₀ × (Fin n → A))
      (hx : oldBandEvent (rev:=rev) R b.words b.requests (radius i+(τ.1.val+1:ℕ)) x) (s : A) =>
    (Nat.le_add_right _ _).trans
      (short_guard_physical_attachment_room b R r hr e hH hp₀ slack x hx s)
  refine ⟨R,hr,e,V,hH,safe,fit,order,?_⟩
  unfold guardedDistance at close
  rw [same safe fit] at close
  exact close

#print axioms matched_short
end Response.ERLower.Macro
