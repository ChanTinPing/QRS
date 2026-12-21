module

public import RemovalTerminalLawEarlyTrackingBFLOuterPins
public import RemovalTerminalLawEarlyTrackingCenteredExtension
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

/-- If each tested edge has codegree in [c−r,c+r], the actual extension
loss differs from k c times the current count by the explicit pair
overlap budget, before dividing by the number of live triangles. -/
theorem rootedExtension_corridor_loss {I : Type*} (R : Finset I) (S : I→Finset Edge)
    (T : Finset Offer) (g : Graph) (hnd : g.Nodup)
    (k : ℕ) (hcard : ∀ x∈liveRootedExtensions R S g,(S x).card=k)
    (c r : ℝ) (hrow : ∀ e∈g.toFinset,
      c-r≤((trackingWedges T g e).card:ℝ) ∧ ((trackingWedges T g e).card:ℝ)≤c+r) :
    let W := ((liveRootedExtensions R S g).card:ℝ)
    let loss := ∑ u ∈ liveProposals T g,
      (W-((liveRootedExtensions R S (removeOffer g u)).card:ℝ))
    W*(k*(c-r)-(k.choose 2:ℝ))≤loss ∧ loss≤W*k*(c+r) := by
  let W := liveRootedExtensions R S g
  have calcSum (b : ℝ) : (∑ x ∈ W, ∑ _e ∈ S x, b)=(W.card:ℝ)*k*b := by
    simp only [Finset.sum_const,nsmul_eq_mul]
    have H : (∑ x ∈ W,((S x).card:ℝ)*b)=∑ _x ∈ W,(k:ℝ)*b :=
      Finset.sum_congr rfl (fun x hx => by rw [hcard x hx])
    change _ = (W.card:ℝ)*k*b
    rw [H,Finset.sum_const,nsmul_eq_mul]
    ring
  have HH := extensionSum_incidence R S g (fun e => ((trackingWedges T g e).card:ℝ))
  let total := ∑ x ∈ W, ∑ e ∈ S x, ((trackingWedges T g e).card:ℝ)
  have hlow : (W.card:ℝ)*k*(c-r)≤total := by
    rw [←calcSum]
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro e he
    exact (hrow e (List.mem_toFinset.mpr ((Finset.mem_filter.mp hx).2 e he))).1
  have hupp : total≤(W.card:ℝ)*k*(c+r) := by
    rw [←calcSum]
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro e he
    exact (hrow e (List.mem_toFinset.mpr ((Finset.mem_filter.mp hx).2 e he))).2
  have H := rootedExtension_drift_numerator R S T g hnd
  rw [←HH] at H
  change _ = total - _ + _ at H
  have hOverlap := extension_overlap_budget R S T g k hcard
  change _≤_ ∧ _≤_ at hOverlap
  dsimp only
  rw [H]
  constructor
  · calc
      _ = (W.card:ℝ)*k*(c-r)-(W.card:ℝ)*(k.choose 2:ℝ) := by ring
      _ ≤ _ := by linarith only [hlow,hOverlap.2]
  · linarith only [hupp,hOverlap.1]

end JSP960.RemovalTerminalLaw
