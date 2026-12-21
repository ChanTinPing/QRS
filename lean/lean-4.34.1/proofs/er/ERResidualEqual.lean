module

public import ERResidualFreshPool
public import ERResidualOldPool
public import ERResidualResamples
@[expose] public section

/-! Identify the guarded reattachment with the restored letter law. -/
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



set_option maxHeartbeats 950000 in
theorem matches_of_swap {Z₀ Y S : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
    {rev : A → A} {n h H T : ℕ} [NeZero T]
    (π : Stars l A k) (τ : FactoryPort l) (b : SingleStage rev Z₀ Y S (n+τ.1.val) h H)
    (R : Finset S) (r : S) (hr : r ∈ R) (e : Fin τ.1.val ≃ SiblingSlots R r)
    (order : Fin τ.1.val ≃ OtherPorts τ.2) [Nonempty (OldSlots R)] [NeZero (H+τ.1.val-1)]
    (V : Z₀ → Prop) (a : ℝ) (hH : 0 < H) {p₀ : ℝ}
    (hp₀ : ∀ s, p₀ ≤ b.requests.w s)
    (slack : RoomFor R τ.1.val n a p₀)
    (v : Z₀ → Fin (τ.1.val+1) → A)
    (hv : ∀ x, ReadsStar R r e order (b.words x) (v x))
    (resample : Resamples π τ.1 b R V a v) :
    Matches (T:=T) π τ b R r hr e order V a hH := by
  intro safe fit
  let u := trueShortOldStage b R r hr e V a hH safe fit
  have room (x : u.Hidden) (s : A) : τ.1.val ≤ (u.state x).stock s := by
    simpa only [zero_add] using old_stage_common_room b R r hr e V a hH safe fit
      (L:=0) (K:=τ.1.val) hp₀ (by rw [zero_add]; exact slack) x s
  apply law_ext
  intro F
  refine (old_pool R r hr e order T F b V a hH safe fit v hv
    (fun x => short_guard_physical_attachment_room b R r hr e hH hp₀ slack x.val x.property)).trans ?_
  exact (resample (pooledRead R r hr e order T F rev)).trans
    (fresh_pool R r hr e order T F b V a hH safe fit (tagWord π τ.1) room).symm

theorem guard_agrees (hd : 0 < d) (π : Stars l A k) (rev : A → A) :
    GuardAgrees hd π rev := by
  intro j n H T ρ _ _ z b r _ _ a hH p₀ _ hp₀ slack
  exact matches_of_swap π ⟨z,nominalPortAddress r z⟩ b.trial (trueNominalStar r z) r
    (true_nominal_root_mem r z) (trueNominalSiblings r z) (nominalFreshCoordinates r z)
    (physicalNominationGuard z b r) a hH hp₀ slack
    (fun x => physicalFresh r z (b.trial.words x)) (fun _ => reads_nominal r z _)
    (resamples_nominal z b r a)

#print axioms guard_agrees
end Response.ERLower.Macro
