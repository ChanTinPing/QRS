module

public import SATEnergyOwnerCollision
public import SATEnergyAdaptivePool
@[expose] public section

/-!
# Query the original pool after the realized adaptive transcript

This combines the actual transcript disintegration with the old-owner,
hole, and depletion charges. The next source is chosen by the displayed
history. Adequate physical source stock gives the live-match witnesses,
so they are not assumed separately.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.ER.Pins Response.SATGraph

theorem uniform_avg_equiv {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (e : A ≃ B) (f : B → ℝ) :
    Probe.avg (Probe.uniform A) (fun a => f (e a)) = Probe.avg (Probe.uniform B) f := by
  unfold Probe.avg
  refine Fintype.sum_equiv e _ _ (fun a => ?_)
  simp only [Probe.uniform,Fintype.card_congr e]

variable {S A V : Type} [Fintype S] [Fintype A] {rev : A → A} {col : S → A} {stock : A → ℕ}

theorem live_stock_witness {pins : Finset S} {record : S → S}
    [Nonempty (PinnedPool rev col stock pins record)] (x : S) (hx : x ∉ pins)
    (hclosed : ∀ z ∈ pins, record z ∈ pins)
    (hstock : stock (col x) < Fintype.card (UnseenColour col pins (col x))) :
    Nonempty (MatchedAt (rev := rev) (col := col) (stock := stock)
        (pins := pins) (record := record) x) := by
  by_contra h
  have allHole (Q : PinnedPool rev col stock pins record) : Q.val.val.Hole x := by
    by_contra hn
    exact h ⟨⟨Q,hn⟩⟩
  have hmass : Probe.avg (Probe.uniform (PinnedPool rev col stock pins record)) (poolHoleBill x) = 1 := by
    have hf : poolHoleBill x = (fun _ : PinnedPool rev col stock pins record => (1:ℝ)) := by
      funext Q
      simp [poolHoleBill,allHole Q]
    rw [hf,Probe.avg_const]
  have hle := uniform_pinned_hole_bound (rev := rev) (col := col) (stock := stock)
    (pins := pins) (record := record) hclosed (col x)
    (⟨x,rfl,hx⟩ : UnseenColour col pins (col x))
  rw [hmass] at hle
  exact (not_lt_of_ge hle) ((div_lt_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hstock))).mpr
    (Nat.cast_lt.mpr hstock))

theorem available_unseen_opposite {pins : Finset S} {record : S → S}
    [Nonempty (PinnedPool rev col stock pins record)] (x : S) (hx : x ∉ pins)
    (hclosed : ∀ z ∈ pins, record z ∈ pins)
    (hstock : stock (col x) < Fintype.card (UnseenColour col pins (col x))) :
    Nonempty (UnseenPartner rev col pins x) :=
  (live_stock_witness (stock := stock) x hx hclosed hstock).map (physicalMate x hx hclosed)

abbrev traceSource (P : Pairing.Pool rev col stock) (next : List (S × S) → S) (n : ℕ) : S :=
  next (mateTrace P.val next n)

set_option maxHeartbeats 900000 in
theorem actual_adaptive_owner_read_gap (P : Pairing.Pool rev col stock)
    (next : List (S × S) → S) (n : ℕ)
    (fresh : traceSource P next n ∉ tracePins P.val next n)
    (opposite : rev (col (traceSource P next n)) ≠ col (traceSource P next n))
    (stockSmall : stock (col (traceSource P next n)) <
      Fintype.card (UnseenColour col (tracePins P.val next n) (col (traceSource P next n))))
    (owner : S → V) (seen : Finset V) (d : ℕ)
    (hdeg : ∀ v ∈ seen, (Finset.univ.filter (fun s => owner s = v)).card ≤ d)
    (good : S → ℝ) (miss hole : ℝ)
    (hg0 : ∀ s, 0 ≤ good s) (hg1 : ∀ s, good s ≤ 1)
    (hm0 : 0 ≤ miss) (hm1 : miss ≤ 1) (hh0 : 0 ≤ hole) (hh1 : hole ≤ 1) :
    letI : Nonempty (Pairing.Pool rev col stock) := ⟨P⟩
    let x := traceSource P next n
    let old := tracePins P.val next n
    letI : Nonempty (PinnedPool rev col stock old P.val.mate) := ⟨⟨P,fun _ _ => rfl⟩⟩
    letI : Nonempty (FullOpposite rev col x) :=
      (available_unseen_opposite (stock := stock) x fresh (tracePins_closed P.val next n)
        stockSmall).map (fun y => ⟨y.val,y.property.1⟩)
    |Probe.avg (Pins.after (Probe.uniform (Pairing.Pool rev col stock))
         (keep (fun Q => mateTrace Q.val next n = mateTrace P.val next n)))
        (fun Q => if Q.val.Hole x then hole else
          if owner (Q.val.mate x) ∈ seen then miss else good (Q.val.mate x)) -
      Probe.avg (Probe.uniform (FullOpposite rev col x)) (fun y => good y.val)| ≤
       (stock (col x) : ℝ) / Fintype.card (UnseenColour col old (col x)) +
       ((blockedOpposite rev col x old).card : ℝ) / Fintype.card (FullOpposite rev col x) +
       ((seen.card*d : ℕ) : ℝ) / Fintype.card (FullOpposite rev col x) := by
  dsimp only
  let x := traceSource P next n
  let old := tracePins P.val next n
  let _ : Nonempty (Pairing.Pool rev col stock) := ⟨P⟩
  let _ : Nonempty (PinnedPool rev col stock old P.val.mate) := ⟨⟨P,fun _ _ => rfl⟩⟩
  have hclosed : ∀ z ∈ old, P.val.mate z ∈ old := tracePins_closed P.val next n
  let _ : Nonempty (MatchedAt (rev := rev) (col := col) (stock := stock)
      (pins := old) (record := P.val.mate) x) :=
    live_stock_witness (stock := stock) x fresh hclosed stockSmall
  let _ : Nonempty (UnseenPartner rev col old x) :=
    available_unseen_opposite (stock := stock) x fresh hclosed stockSmall
  let _ : Nonempty (FullOpposite rev col x) :=
    (available_unseen_opposite (stock := stock) x fresh hclosed stockSmall).map
      (fun y => ⟨y.val,y.property.1⟩)
  let target (Q : Pairing.Pool rev col stock) : ℝ := if Q.val.Hole x then hole else
    if owner (Q.val.mate x) ∈ seen then miss else good (Q.val.mate x)
  let _ : Nonempty {Q : Pairing.Pool rev col stock //
       mateTrace Q.val next n = mateTrace P.val next n} := ⟨⟨P,rfl⟩⟩
  have hread : Probe.avg (Pins.after (Probe.uniform (Pairing.Pool rev col stock))
        (keep (fun Q => mateTrace Q.val next n = mateTrace P.val next n))) target =
      Probe.avg (Probe.uniform (PinnedPool rev col stock old P.val.mate)) (fun Q => target Q.val) := by
    rw [uniform_actual_history_fibre]
    let ee := adaptive_pool_equiv P next n
    have h := uniform_avg_equiv ee (fun Q => target Q.val)
    exact Eq.trans (uniform_same_fintype _ _ _) h
  change |Probe.avg (Pins.after (Probe.uniform (Pairing.Pool rev col stock))
    (keep (fun Q => mateTrace Q.val next n = mateTrace P.val next n))) target -
    Probe.avg (Probe.uniform (FullOpposite rev col x)) (fun y => good y.val)| ≤ _
  rw [hread]
  exact actual_pinned_owner_read_gap x fresh opposite hclosed owner seen d hdeg good miss
    (fun _ => hole) hg0 hg1 hm0 hm1 (fun _ => hh0) (fun _ => hh1)

#print axioms uniform_avg_equiv
#print axioms live_stock_witness
#print axioms available_unseen_opposite
#print axioms actual_adaptive_owner_read_gap
end Response.SATModel.EnergyBridge
