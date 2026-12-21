module

public import ZigzagCrossField
@[expose] public section

/-! The logarithmic interaction of two tagged residues after subtracting
their separate effective exponents. No asymptotic remainder is included
in this algebraic identity. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue
variable {n b : ℕ} {P Q : Finset (Block n)} {V V' : Block n}

def residueBase (P : Finset (Block n)) (V : Block n) (b : ℕ) (β z t : ℝ) :=
  -((internal P).card:ℝ)*log 2 - β*(topBlocks P b).card - z*expected V.card b -
    ((internal P).card:ℝ)*t + ((inside V).card:ℝ)*t^2/2

def residueInteraction (P Q : Finset (Block n)) (V V' : Block n) (b : ℕ) (β z t u : ℝ) :=
  let C := V ∩ V'
  let g := ((internal P ∩ internal Q).card:ℝ)
  let w := ((internal P ∩ inside V').card:ℝ) + (internal Q ∩ inside V).card
  let j := ((topBlocks P b ∩ topBlocks Q b).card:ℝ)
  let k := ((containedTop P C b).card:ℝ) + (containedTop Q C b).card
  g*log 2 - β*(k-2*j) + z^2*expected C.card b -
    (w-2*g)*t + (w-g)*u + ((inside C).card:ℝ)*(t^2-2*t*u+u^2/2)

set_option maxHeartbeats 700000 in
theorem cross_effective (p : ∀ U ∈ P, U ⊆ V) (q : ∀ U ∈ Q, U ⊆ V')
    (pd : (P : Set (Block n)).PairwiseDisjoint id) (qd : (Q : Set (Block n)).PairwiseDisjoint id)
    (pc : ∀ D ∈ P, D.card ≤ b) (qc : ∀ D ∈ Q, D.card ≤ b)
    (hv : V.card = V'.card) (hb : 2 ≤ b) (θ β : ℝ) :
    let z := 1-exp (-β)
    let t := θ/2 + edgePrice b V.card z
    let u := edgePrice b (V ∩ V').card (z^2)
    taggedEffectiveExponent (internal P ∪ internal Q) (crossField V V' θ)
        (crossTag (b:=b) V V' β) -
      residueBase P V b β z t - residueBase Q V' b β z t =
      residueInteraction P Q V V' b β z t u := by
  intro z t u
  obtain ⟨he,hq⟩ := effective_cross_sums p q hv hb θ β
  have hc : ((internal P ∪ internal Q).card:ℝ) =
      ((internal P).card:ℝ) + (internal Q).card - (internal P ∩ internal Q).card := by
    rw [eq_sub_iff_add_eq,← Nat.cast_add,card_union_add_card_inter,Nat.cast_add]
  unfold taggedEffectiveExponent
  change -((internal P ∪ internal Q).card:ℝ)*log 2 -
    (∑ s ∈ forcedTags (internal P ∪ internal Q) univ (fun s : Label n b => inside s.val),
      crossTag V V' β s) - fairIntensity (b:=b) (crossProb V V' β) -
    (∑ e ∈ internal P ∪ internal Q,
      (crossField V V' θ e/2 + fairEdgeIntensity (b:=b) (crossProb V V' β) e)) +
    (∑ e ∈ ER.pairs n, (crossField V V' θ e +
      2*fairEdgeIntensity (b:=b) (crossProb V V' β) e)^2)/8 - _ - _ = _
  rw [hc,forced_cross_sum p q pd qd pc qc hb,crossIntensity,he,hq]
  unfold residueBase residueInteraction u t z
  ring

#print axioms cross_effective
end Response.Zigzag.Replica.FibreRepair
