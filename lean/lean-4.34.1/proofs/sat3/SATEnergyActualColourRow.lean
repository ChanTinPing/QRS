module

public import SATEnergyActualMarkedReservoir
public import SATEnergyAdaptiveMarkBudget
@[expose] public section

/-!
# One real physical read charged to its full-reservoir conditional mark law

The full fibre row is a separate exact law of the original macro tape.
Writing discrete class sizes with `Nat.card` makes the interface
independent of irrelevant decidable equality implementation choices.
The actual queried source and observed prefix are unchanged.
-/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Pins Response.SATGraph
namespace Response.SATModel.EnergyBridge

variable {S C V Z A : Type} [Fintype S] [Fintype C] [Fintype Z] [Fintype A]
variable {rev : C → C} {col : S → C} {stock : C → ℕ}

set_option maxHeartbeats 1400000 in
theorem actual_adaptive_colourRow (P : Pairing.Pool rev col stock)
    (next : List (S × S) → S) (j : ℕ) (x : S) (old : Finset S)
    (hx : x=traceSource P next j) (ho : old=tracePins P.val next j)
    (fresh : x∉old) (opposite : rev (col x)≠col x)
    (hs : stock (col x)<Nat.card (UnseenColour col old (col x)))
    (owner : S → V) (seen : Finset V) (d : ℕ)
    (hdeg : ∀ v∈seen,(univ.filter fun s => owner s=v).card≤d)
    (tag : S → Z) (colour : Z → A) (p q : Probe.Law Z) (a : A)
    (ha : 0<(Response.SATGraph.push q colour).w a)
    (full : Nonempty (FullOpposite rev col x))
    (full_read : letI : Nonempty (FullOpposite rev col x) := full
      ∀ f : Z → ℝ, Probe.avg (Probe.uniform (FullOpposite rev col x)) (fun y => f (tag y.val)) =
        Probe.avg (colorConditional colour p a) f)
    (g : Z → ℝ) (miss hole : ℝ) (hg₀ : ∀ z,0≤g z) (hg₁ : ∀ z,g z≤1)
    (hm₀ : 0≤miss) (hm₁ : miss≤1) (hh₀ : 0≤hole) (hh₁ : hole≤1) :
    letI : Nonempty (Pairing.Pool rev col stock) := ⟨P⟩
    |Probe.avg (Pins.after (Probe.uniform (Pairing.Pool rev col stock))
      (keep (fun Q => mateTrace Q.val next j=mateTrace P.val next j)))
        (fun Q => if Q.val.Hole x then hole else
          if owner (Q.val.mate x)∈seen then miss else g (tag (Q.val.mate x))) -
      Probe.avg (colorConditional colour q a) g| ≤
      ((stock (col x):ℝ)/Nat.card (UnseenColour col old (col x)) +
        ((blockedOpposite rev col x old).card:ℝ)/Nat.card (FullOpposite rev col x) +
        ((seen.card*d:ℕ):ℝ)/Nat.card (FullOpposite rev col x)) +
      colorMarkBudget colour p q := by
  subst x
  subst old
  let _ := full
  have h := actual_adaptive_owner_read_gap P next j fresh opposite
    (by simpa only [← Nat.card_eq_fintype_card] using hs)
    owner seen d hdeg (fun s => g (tag s)) miss hole
    (fun s => hg₀ _) (fun s => hg₁ _) hm₀ hm₁ hh₀ hh₁
  dsimp only at h ⊢
  simp only [← Nat.card_eq_fintype_card,full_read g] at h
  refine (abs_sub_le _ (Probe.avg (colorConditional colour p a) g) _).trans (add_le_add h ?_)
  exact (avg_abs_sub_halfL1 g hg₀ hg₁).trans (markedRowTV_adaptive_le colour p q a ha)

#print axioms actual_adaptive_colourRow
end Response.SATModel.EnergyBridge
