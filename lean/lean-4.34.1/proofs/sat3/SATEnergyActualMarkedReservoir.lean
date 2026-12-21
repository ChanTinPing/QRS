module

public import SATEnergyAdaptiveLocal
@[expose] public section

/-!
# The marked reservoir read for the actual finite matching

An opposite-color socket sampled uniformly from its full reservoir
has a whole-word/position label histogram. Replace that histogram by
a prescribed typed branching transition, paying the real counts up
to total variation; retain all three original charges for holes,
pins, and old owners in the actual adaptive experiment.
-/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
namespace Response.SATModel.EnergyBridge

section Marked
variable {X Z : Type} [Fintype X] [Nonempty X] [Fintype Z] (tag : X → Z)

def markCount (z : Z) : ℕ := (Finset.univ.filter (fun x : X => tag x=z)).card

theorem uniformMarkCount_weight (z : Z) :
    (Response.SATGraph.push (Probe.uniform X) tag).w z =
      (markCount tag z : ℝ) / Fintype.card X := by
  let f := fun t : Z => if t=z then (1:ℝ) else 0
  have he (q : Probe.Law Z) : Probe.avg q f = q.w z := by
    unfold Probe.avg f
    simp [mul_ite]
  rw [← he,Response.SATGraph.avg_push]
  unfold f markCount
  exact uniform_indicator_mass (fun x => tag x=z)

theorem avg_abs_sub_halfL1 {q p : Probe.Law Z} (g : Z → ℝ)
    (h₀ : ∀ z,0≤g z) (h₁ : ∀ z,g z≤1) :
    |Probe.avg q g-Probe.avg p g| ≤ (∑ z,|q.w z-p.w z|)/2 := by
  have hnorm : ∑ z,(q.w z-p.w z) = 0 := by rw [sum_sub_distrib,q.total,p.total,sub_self]
  have he : Probe.avg q g-Probe.avg p g = ∑ z,(q.w z-p.w z)*(g z-1/2) := by
    unfold Probe.avg
    simp only [mul_sub,sub_mul,sum_sub_distrib]
    rw [← sum_mul,← sum_mul,q.total,p.total,sub_self,sub_zero]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have hR : (∑ z,|q.w z-p.w z|)/2 = ∑ z,|q.w z-p.w z| * (1/2:ℝ) := by
    rw [← Finset.sum_mul]
    ring
  rw [hR]
  apply sum_le_sum
  intro z _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [h₀ z],by linarith [h₁ z]⟩

theorem uniformMarkedGap (q : Probe.Law Z) (g : Z → ℝ)
    (h₀ : ∀ z,0≤g z) (h₁ : ∀ z,g z≤1) :
    |Probe.avg (Probe.uniform X) (fun x => g (tag x))-Probe.avg q g| ≤
      (∑ z,|(markCount tag z : ℝ) / Fintype.card X-q.w z|)/2 := by
  rw [← Response.SATGraph.avg_push]
  have h := avg_abs_sub_halfL1 (q := Response.SATGraph.push (Probe.uniform X) tag) (p := q) g h₀ h₁
  simpa only [uniformMarkCount_weight] using h
end Marked

variable {S A V Z : Type} [Fintype S] [Fintype A] [Fintype Z] {rev : A → A} {col : S → A} {stock : A → ℕ}

set_option maxHeartbeats 1200000 in
theorem actual_adaptive_marked_read_gap (P : Pairing.Pool rev col stock)
    (next : List (S × S) → S) (n : ℕ)
    (fresh : traceSource P next n ∉ tracePins P.val next n)
    (opposite : rev (col (traceSource P next n)) ≠ col (traceSource P next n))
    (stockSmall : stock (col (traceSource P next n)) <
      Fintype.card (UnseenColour col (tracePins P.val next n) (col (traceSource P next n))))
    (owner : S → V) (seen : Finset V) (d : ℕ)
    (hdeg : ∀ v ∈ seen, (Finset.univ.filter (fun s => owner s = v)).card ≤ d)
    (tag : S → Z) (q : Probe.Law Z) (g : Z → ℝ) (miss hole : ℝ)
    (hg0 : ∀ z,0≤g z) (hg1 : ∀ z,g z≤1)
    (hm0 : 0≤miss) (hm1 : miss≤1) (hh0 : 0≤hole) (hh1 : hole≤1) :
    letI : Nonempty (Pairing.Pool rev col stock) := ⟨P⟩
    let x := traceSource P next n
    let old := tracePins P.val next n
    |Probe.avg (Pins.after (Probe.uniform (Pairing.Pool rev col stock))
         (keep (fun Q => mateTrace Q.val next n = mateTrace P.val next n)))
        (fun Q => if Q.val.Hole x then hole else
          if owner (Q.val.mate x) ∈ seen then miss else g (tag (Q.val.mate x))) -
      Probe.avg q g| ≤
       ((stock (col x) : ℝ) / Fintype.card (UnseenColour col old (col x)) +
       ((blockedOpposite rev col x old).card : ℝ) / Fintype.card (FullOpposite rev col x) +
       ((seen.card*d : ℕ) : ℝ) / Fintype.card (FullOpposite rev col x)) +
       (∑ z,|(markCount (fun y : FullOpposite rev col x => tag y.val) z : ℝ) /
          Fintype.card (FullOpposite rev col x)-q.w z|)/2 := by
  let x := traceSource P next n
  let old := tracePins P.val next n
  let _ : Nonempty (Pairing.Pool rev col stock) := ⟨P⟩
  let _ : Nonempty (PinnedPool rev col stock old P.val.mate) := ⟨⟨P,fun _ _ => rfl⟩⟩
  let _ : Nonempty (FullOpposite rev col x) :=
    (available_unseen_opposite (stock := stock) x fresh (tracePins_closed P.val next n) stockSmall).map
      (fun y => ⟨y.val,y.property.1⟩)
  have hOld := actual_adaptive_owner_read_gap P next n fresh opposite stockSmall owner seen d hdeg
    (fun s => g (tag s)) miss hole (fun s => hg0 (tag s)) (fun s => hg1 (tag s)) hm0 hm1 hh0 hh1
  have hMark := uniformMarkedGap (fun y : FullOpposite rev col x => tag y.val) q g hg0 hg1
  refine (abs_sub_le _ (Probe.avg (Probe.uniform (FullOpposite rev col x)) (fun y => g (tag y.val))) _).trans ?_
  exact add_le_add hOld hMark

#print axioms uniformMarkCount_weight
#print axioms actual_adaptive_marked_read_gap
end Response.SATModel.EnergyBridge
