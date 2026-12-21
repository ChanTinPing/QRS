module

public import ERResidualFresh
@[expose] public section

/-! Average the fresh-port estimate over the actual labelled graph,
retaining the uniform paid drift of the multiplier. -/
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
  (test : UnitTest A) (F : (A → ℝ) →ᵇ ℝ)
  (T : ℕ) [NeZero T] (g : C(Channel A,ℝ))

def realRows :=
  avg u.rowLaw fun y => realRead (emptyFrame u y) fresh e test T g

def iidRows (root : J) :=
  avg u.rowLaw fun y => independentRead (emptyFrame u y) p fresh F T g root

theorem row_prediction {d : ℝ} (hd : 0 < d) (l t : ℕ)
    (hp : ∀ a, 0 < p.w a) (hF : ∀ x, F x = test.val x)
    {G : ℝ} (hG : 0 ≤ G) (hg : ∀ x, |g x| ≤ G) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ j ≤ N d l i,
      ∀ {Z₀ Y S J : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
      [Fintype J] [DecidableEq J] {root : J} {m H : ℕ} [NeZero H] [NeZero (depths i)]
      {rev : A → A} (_ : ∀ a, p.w (rev a) = p.w a)
      (u : SingleStage rev Z₀ Y S m 0 H)
      (fresh : Probe.Law (J → A)) (e : Fin t ≃ OtherPorts root),
      Fintype.card S ≤ Fintype.card (Slots (j*B l)) → H = reserveSlots l i+t-1 →
      u.NearStock p (cutTolerance l i t) →
      rowMove u fresh (otherWord e) (depths i) g ≤ δ →
      |realRows u fresh e test (depths i) g - iidRows u p fresh F (depths i) g root| ≤ δ+G*δ := by
  filter_upwards [cut_raw hd l t p hp hδ] with i pred
  intro j hj Z₁ Y₁ S₁ J₁ _ _ _ _ _ _ root m H _ _ rev sym u fresh e hs hi near paid
  unfold realRows iidRows
  rw [← Reverse.avg_sub]
  refine le_trans ?_ (add_le_add_left paid (G*δ))
  unfold rowMove
  conv_rhs => rhs; rw [← avg_const u.rowLaw (G*δ)]
  rw [← Probe.add]
  apply Reverse.avg_abs
  intro y
  let M := emptyFrame u y
  have h : M.RelativeStock p (cutTolerance l i t) := by
    intro w a
    change |((u.state w.val).stock a:ℝ)/(Fintype.card (Fin H):ℝ)-p.w a|≤_
    simpa only [Fintype.card_fin] using near w.val a
  refine (fresh_difference M p sym fresh e test F hF (depths i) g hg).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pred j hj M (openPacket rev fresh e) (fun w => w root) test hs
      ((Fintype.card_fin _).trans hi) h).le hG)

#print axioms row_prediction
end Response.ERLower.Macro
