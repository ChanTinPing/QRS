module

public import SATEnergyFixedWindowBank
@[expose] public section

/-! Pointwise comparison of the actual coded finite repair against the
observer on visible words. The only features of the decoding map needed
are preservation of literal signs and of the incoming warning bit. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 235000
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Schedule RepairClockInput FixedBank
attribute [local instance 2500] bankFin
attribute [local instance] listSpace listSingle

namespace FixedBank
variable {Y B : Type} (dec : Bool × Y → Bool × B) (hit : Y → Bool) (testHit : B → Bool)
  (hS : ∀ x, (dec x).1 = x.1) (hH : ∀ x, testHit (dec x).2 = hit x.2)

include hS hH in
theorem decoded_hard (w : CountedReport (Bool × Y)) :
    hardMarkFromWordHits testHit (rawRead dec w) = hardMarkFromWordHits hit w := by
  have he (b : Bool) : signedWordSeesHit testHit (rawRead dec w) b ↔ signedWordSeesHit hit w b := by
    simp only [signedWordSeesHit,rawRead,hS,hH]
  simp only [hardMarkFromWordHits,he]

include hS in
theorem decoded_packet (N : Address → ℕ) (l : List (LogEntry (Bool × Y))) :
    edgePacket N (l.map (Post.entry dec)) = edgePacket N l := by
  simp only [edgePacket,List.map_map,Function.comp_def,emit,Post.entry,Post.vis,
    projectWordPort,rawRead,hS]
  rfl

include hS hH in
theorem decoded_mark (N : Address → ℕ) (l : List (LogEntry (Bool × Y))) :
    markPacket N testHit (l.map (Post.entry dec)) = markPacket N hit l := by
  have he : (hardEntry N testHit) ∘ (Post.entry dec) = hardEntry N hit := by
    funext z
    simp only [Function.comp_apply,Post.entry,Post.vis,projectWordPort,hardEntry,
      decoded_hard dec hit testHit hS hH]
  simp only [markPacket,List.filterMap_map,he]
end FixedBank

theorem no_abort {X : Type} {u L : ℕ} (l : List (ReadStep X u)) (hl : l.length ≤ L) :
    NominalEvent.abort ∉ decodeEvents L (padded L (l.map (fun r => NominalEvent.got r.2))) := by
  unfold padded
  rw [decodeEvents_encode _ _ (by simp only [List.length_map,List.length_append,List.length_replicate]; omega)]
  simp [List.mem_replicate]

namespace Frame
variable {Y B : Type} (s : Frame Y) (δ : UnitInterval) (caps : List ℕ) (L : ℕ)
  (dec : Bool × Y → Bool × B) (hit : Y → Bool) (testHit : B → Bool)
  (hS : ∀ x, (dec x).1 = x.1) (hH : ∀ x, testHit (dec x).2 = hit x.2)

include hS hH in
theorem packet_dominates :
    s.Dominates (2*caps.sum+2) L (codedPacketRepairProbe s.names (s.hard hit) δ caps L)
      (FixedBank.law δ caps L) (fun i => Post.pull dec (FixedBank.test δ caps L testHit i)) := by
  intro x j l h hl
  let d := 2*caps.sum+2
  obtain ⟨N,hn⟩ := ordinals _ (s.unique_names x j d h) 0
  let a := (l.map s.annotate).map (Post.entry dec)
  have hv : Valid L a N := by
    apply valid_ordinal
    · unfold a
      rw [List.map_map,List.map_map]
      exact hn
    · simpa only [a,List.length_map] using hl
  refine le_trans ?_ (play_le δ caps L testHit a (projectWordPort dec (s.clause x j)) N hv)
  unfold a
  rw [decoded_packet dec hS,decoded_mark dec hit testHit hS hH]
  unfold codedPacketRepairProbe packetRepairProbe
  rw [ite_eq_right (no_abort l hl),s.decode_actual x j d h N hn hl]
  rw [← s.emit_all N x j d h,← s.mark_all N hit x j d h]
  unfold score privateBankAvg FixedBank.law
  apply le_of_eq
  apply congrArg (Probe.avg _)
  funext z
  simp only [play,decide_eq_true_eq]
  change (if _ then (1:ℝ) else 0) = (if _ then 1 else 0)
  rfl

#print axioms packet_dominates
end Frame

abbrev visibleHit (d : ℕ) (x : LiteralEdgeReport d) := x.2.2
abbrev finiteHit (m : ℕ) (x : Payload m) := x.2.2

theorem packet_repair (d : ℕ) (e : LiteralEdgeReport d ↪ ℕ) (pad : X d) (m D N : ℕ)
    [NeZero (MacroN d e m N)] (h : ActualProfileSlack d D N (keepReport d e m))
    (δ : UnitInterval) (caps : List ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ L : ℕ, ∀ᶠ t : ℕ in atTop, (Redraw.factory newDraw d e m D N h).repairs t ≤ (Boundary.density+1) *
        (Probe.avg (FixedBank.law δ caps L) (fun i => (decodedInteger d e pad (2*caps.sum+2) m D N).real
          (observe (2*caps.sum+2) (FixedBank.test δ caps L (visibleHit d) i))) + η) := by
  let s := fittedFrame d D N (keep_meas d e m) h
  let L := 3 * (max 3 (s.u*3)+1)^(2*caps.sum+3)
  exact ⟨L,fit_repair d e pad m D N h δ caps η hη L (s.hard (finiteHit m))
    (FixedBank.law δ caps L) (FixedBank.test δ caps L (visibleHit d)) (test_perm δ caps L (visibleHit d)) le_rfl
    (s.packet_dominates δ caps L (unkeep d e pad m) (finiteHit m) (visibleHit d)
      (fun _ => rfl) (fun _ => rfl))⟩

def NativeComparison : Prop :=
  ∀ (δ : UnitInterval) (_ : 0 < δ.val) (caps : List ℕ) (η : ℝ) (_ : 0 < η),
    ∀ᶠ d : ℕ in atTop, ∀ (pad : X d) (L : ℕ),
      Probe.avg (FixedBank.law δ caps L) (fun i => (complete (native d pad) (2*caps.sum+2) none).real
        (observe (2*caps.sum+2) (FixedBank.test δ caps L (visibleHit d) i))) ≤
        (actualRootClockLaw δ).real (cappedRootFailure caps) + η

theorem native_transport (h : NativeComparison) : Redraw.ClockTransport newDraw := by
  intro δ hδ caps η hη
  filter_upwards [h δ hδ caps η hη] with d hd
  intro e pad
  apply Eventually.of_forall
  intro m
  apply Eventually.of_forall
  intro D
  apply Eventually.of_forall
  intro N hm hs
  let _ := hm
  obtain ⟨L,hL⟩ := packet_repair d e pad m D N hs δ caps η hη
  exact ⟨Bank caps L,inferInstance,FixedBank.law δ caps L,fun i =>
    observe (2*caps.sum+2) (FixedBank.test δ caps L (visibleHit d) i),hL,hd pad L⟩

#print axioms packet_repair
#print axioms native_transport
end Response.SATModel.EnergyBridge.WindowTrace
end
