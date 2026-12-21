module

public import SATEnergyActualRead
@[expose] public section

/-!
# An old-owner collision is charged against the actual colour reservoir

A physical matching can reach an old variable or clause by a NEW
socket. Such a collision is distinct from simply reusing a pinned socket.
For a visited owner set V and owner degree bound D, the total weight of
these sockets in one full-colour draw is at most D*|V|/class-size.
The physical reader may stop on a collision, with an arbitrary bounded
value; the comparison still holds at each actual adaptive prefix.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.SATGraph

theorem owner_stock_bound {S V : Type} [Fintype S] (owner : S → V)
    (seen : Finset V) (d : ℕ)
    (hdeg : ∀ v ∈ seen, (Finset.univ.filter (fun s => owner s = v)).card ≤ d) :
    (Finset.univ.filter (fun s => owner s ∈ seen)).card ≤ seen.card * d := by
  have he : (Finset.univ.filter (fun s => owner s ∈ seen)) =
      seen.biUnion (fun v => Finset.univ.filter (fun s => owner s = v)) := by
    ext s
    simp
  rw [he]
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum hdeg).trans_eq ?_)
  simp

theorem class_old_owner_card {S A V : Type} [Fintype S] (rev : A → A)
    (col : S → A) (owner : S → V) (seen : Finset V) (d : ℕ)
    (hdeg : ∀ v ∈ seen, (Finset.univ.filter (fun s => owner s = v)).card ≤ d)
    (x : S) :
    (Finset.univ.filter (fun y : FullOpposite rev col x => owner y.val ∈ seen)).card ≤ seen.card*d := by
  refine (Finset.card_le_card_of_injOn (fun y : FullOpposite rev col x => y.val) ?_ ?_).trans
    (owner_stock_bound owner seen d hdeg)
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
  · intro a _ b _ h
    exact Subtype.ext h

theorem uniform_indicator_mass {Y : Type} [Fintype Y] [Nonempty Y] (b : Y → Prop) [DecidablePred b] :
    Probe.avg (Probe.uniform Y) (fun y => if b y then (1:ℝ) else 0) =
      ((Finset.univ.filter b).card : ℝ) / Fintype.card Y := by
  classical
  unfold Probe.avg
  simp only [Probe.uniform,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  simp [div_eq_mul_inv]

theorem uniform_collision_read_gap {Y : Type} [Fintype Y] [Nonempty Y]
    (b : Y → Prop) [DecidablePred b] (good : Y → ℝ) (miss : ℝ)
    (hg0 : ∀ y, 0 ≤ good y) (hg1 : ∀ y, good y ≤ 1) (hm0 : 0 ≤ miss) (hm1 : miss ≤ 1) :
    |Probe.avg (Probe.uniform Y) (fun y => if b y then miss else good y) -
      Probe.avg (Probe.uniform Y) good| ≤
      ((Finset.univ.filter b).card : ℝ) / Fintype.card Y := by
  refine (avg_abs_diff _ _ _).trans ?_
  rw [← uniform_indicator_mass]
  apply Probe.mono
  intro y
  by_cases hb : b y
  · simp only [hb,ite_true]
    rw [abs_le]
    exact ⟨by linarith [hg1 y],by linarith [hg0 y]⟩
  · simp [hb]

variable {S A V : Type} [Fintype S] [Fintype A]
variable {rev : A → A} {col : S → A} {stock : A → ℕ}
variable {pins : Finset S} {record : S → S}

set_option maxHeartbeats 600000 in
/-- One actual physical read versus a fresh full-colour read, on the same
old history. The three terms charge, respectively, genuine hole stock,
pinned opposite sockets, and new sockets of already-visited owners. -/
theorem actual_pinned_owner_read_gap (x : S) (hx : x ∉ pins) (hdiff : rev (col x) ≠ col x)
    (hrecord : ∀ u ∈ pins, record u ∈ pins)
    [Nonempty (PinnedPool rev col stock pins record)]
    [Nonempty (MatchedAt (rev := rev) (col := col) (stock := stock) (pins := pins) (record := record) x)]
    [Nonempty (UnseenPartner rev col pins x)] [Nonempty (FullOpposite rev col x)]
    (owner : S → V) (seen : Finset V) (d : ℕ)
    (hdeg : ∀ v ∈ seen, (Finset.univ.filter (fun s => owner s = v)).card ≤ d)
    (good : S → ℝ) (miss : ℝ) (hole : PinnedPool rev col stock pins record → ℝ)
    (hg0 : ∀ s, 0 ≤ good s) (hg1 : ∀ s, good s ≤ 1)
    (hm0 : 0 ≤ miss) (hm1 : miss ≤ 1)
    (hh0 : ∀ P, 0 ≤ hole P) (hh1 : ∀ P, hole P ≤ 1) :
    |Probe.avg (Probe.uniform (PinnedPool rev col stock pins record))
        (fun P => if P.val.val.Hole x then hole P else
          if owner (P.val.val.mate x) ∈ seen then miss else good (P.val.val.mate x)) -
      Probe.avg (Probe.uniform (FullOpposite rev col x)) (fun y => good y.val)| ≤
      (stock (col x) : ℝ) / Fintype.card (UnseenColour col pins (col x)) +
      ((blockedOpposite rev col x pins).card : ℝ) / Fintype.card (FullOpposite rev col x) +
      ((seen.card*d : ℕ) : ℝ) / Fintype.card (FullOpposite rev col x) := by
  let guarded : S → ℝ := fun s => if owner s ∈ seen then miss else good s
  have g0 (s : S) : 0 ≤ guarded s := by unfold guarded; split_ifs <;> first | exact hm0 | exact hg0 s
  have g1 (s : S) : guarded s ≤ 1 := by unfold guarded; split_ifs <;> first | exact hm1 | exact hg1 s
  let a := Probe.avg (Probe.uniform (PinnedPool rev col stock pins record))
    (fun P => if P.val.val.Hole x then hole P else guarded (P.val.val.mate x))
  let b := Probe.avg (Probe.uniform (FullOpposite rev col x)) (fun y => guarded y.val)
  let c := Probe.avg (Probe.uniform (FullOpposite rev col x)) (fun y => good y.val)
  change |a-c| ≤ _
  refine (abs_sub_le _ b _).trans (add_le_add ?_ ?_)
  · exact actual_pinned_read_gap x hx hdiff hrecord guarded hole g0 g1 hh0 hh1
  · unfold b c guarded
    refine (uniform_collision_read_gap (fun y : FullOpposite rev col x => owner y.val ∈ seen)
      (fun y => good y.val) miss (fun y => hg0 y.val) (fun y => hg1 y.val) hm0 hm1).trans ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (class_old_owner_card rev col owner seen d hdeg x))
      (Nat.cast_nonneg _)

#print axioms owner_stock_bound
#print axioms class_old_owner_card
#print axioms uniform_indicator_mass
#print axioms actual_pinned_owner_read_gap
end Response.SATModel.EnergyBridge
