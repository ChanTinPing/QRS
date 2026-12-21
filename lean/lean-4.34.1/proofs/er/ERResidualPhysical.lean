module

public import ERResidualMatch
public import ERResidualNamedL1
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


set_option maxHeartbeats 980000 in
theorem physical_comparison (hd : 0 < d) (π : Stars l A k) (rev : A → A)
    {p₀ : ℝ} (hp : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ (marginal hd π).w a)
    (agree : GuardAgrees hd π rev) :
    PhysicalComparison hd π rev := by
  rintro ⟨z,p⟩ δ hδ
  have h1 := (hp₀ (Classical.arbitrary A)).trans (max_one (marginal hd π) _)
  have hz : Tendsto (lossTail A) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using loss_rapid A 0
  filter_upwards [named_guarded hd π rev z hp hp₀ hδ,guard_slack (A:=A) l z.val hp h1,
    actual_late_typed_geometry l z.val hp,actual_nominal_old_band_uniform hd π rev,
    hz.eventually (gt_mem_nhds (actual_public_degree_floor_pos hd l))] with i joint budget geom band small
  intro j hj lo _ _ _ b r support
  have port := supported_physical_nomination_port b r z p support
  subst p
  have hn : 0 < firstCount l i j z.val := (geom j z.val lo le_rfl).2.1
  have hi := Nat.pos_of_ne_zero (NeZero.ne (reserveSlots l i))
  let R := trueNominalStar r z
  let hr := true_nominal_root_mem r z
  let e := trueNominalSiblings r z
  let V := physicalNominationGuard z b r
  let _ : Nonempty (OldSlots R) := physical_old_nonempty b.trial R r hr e hi hn
  let _ : NeZero (reserveSlots l i + z.val - 1) := ⟨(cut_pos l i z.val).ne'⟩
  have hsafe := (band j (firstCount l i j z.val) z.val (hiddenPairs l i+B l) hj
    (by unfold firstCount; omega) hn b r z R hr e).trans_lt
      ((div_lt_one (actual_public_degree_floor_pos hd l)).mpr small)
  have slack := budget b.trial R r hr e
  have same := agree (T:=depths i) z b r (radius i+(z.val+1:ℕ)) hi hp hp₀ slack
  exact matched_short π ⟨z,nominalPortAddress r z⟩ b.trial R r hr e
    (nominalFreshCoordinates r z) V hi socketAt hp₀ slack hsafe same (joint j hj lo b r)

#print axioms physical_comparison
end Response.ERLower.Macro
