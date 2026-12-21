module

public import ERResidualCutRestored
@[expose] public section

/-! A small L1 distance to one such restored output suffices, uniformly in the physical location. -/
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
variable [Nonempty A] {l k : ℕ} {d : ℝ}

def HasShort (π : Stars l A k) (rev : A → A) (i : ℕ) [NeZero (depths i)]
    {Y S : Type} [Fintype Y] [Fintype S] {Z₀ : Type} [Fintype Z₀] {m h : ℕ}
    (τ : FactoryPort l) (b : SingleStage rev Z₀ Y S (m+τ.1.val) h (reserveSlots l i))
    (r : S) (δ : ℝ) (J : Probe.Law (PhysicalRecord (depths i) Y S A × (S → A))) : Prop :=
    ∃ (R : Finset S) (hr : r ∈ R)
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
      posteriorL1 J (restoredJoint R r hr e order u (depths i) (tagWord π τ.1)) ≤ δ

set_option maxHeartbeats 650000 in
theorem cut_transfer (hd : 0 < d) (π : Stars l A k) (rev : A → A)
    (a : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ) (τ : FactoryPort l)
    {p₀ : ℝ} (hp : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ (marginal hd π).w a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ j ≤ N d l i,
      ∀ {Z₀ Y S : Type} {m h : ℕ}
      [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S] [NeZero (depths i)] [NeZero (reserveSlots l i)]
      (b : SingleStage rev Z₀ Y S (m+τ.1.val) h (reserveSlots l i))
      (_ : b.requests = (marginal hd π)) (_ : ∀ a, (marginal hd π).w (rev a) = (marginal hd π).w a)
      (_hS : Fintype.card S ≤ Fintype.card (Slots (j*B l)))
      (r : S) (J : Probe.Law (PhysicalRecord (depths i) Y S A × (S → A))),
      HasShort π rev i τ b r δ J →
      |letterGap (depths i) (reserveSlots l i) r a g (socketPrice hd π rev a g τ) J| ≤ ε := by
  obtain ⟨δ,hδ,transfer⟩ := letters_transfer a g (socketPrice hd π rev a g τ) (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [cut_restored hd π rev a g τ hp hp₀ (half_pos hε)] with i core
  intro j hj Z₀ Y S m h _ _ _ _ _ _ b eq sym hS r J ok
  obtain ⟨R,hr,e,T,hH,safe,fit,idx,close⟩ := ok
  have good := core j hj b eq sym hS R r hr e T hH safe fit idx
  have triangle (x y : ℝ) (h : |x-y| < ε/2) (q : |y| ≤ ε/2) : |x| ≤ ε := by
    linarith [abs_sub_abs_le_abs_sub x y]
  exact triangle _ _ (transfer (depths i) (reserveSlots l i) r J _ close) good

#print axioms cut_transfer
end Response.ERLower.Macro
