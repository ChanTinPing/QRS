module

public import CriticalQueryMarkedRateAccounting
public import CriticalQueryActualColorReadout
@[expose] public section

/-!
# One-call comparison of the finite visible FIFO trace
A geometry estimate need only bound one real predictable cost process;
it can be tracked under the true deletion host and true FIFO. There is
no need to control it under the independent reference or under the
auxiliary lifted process on hidden labels.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {A Z : Type*} [Fintype A] [Fintype Z] [DecidableEq A]

def costSum (cost : List (A×Z)→ℝ) : List (A×Z)→ℝ
  | [] => 0
  | _::h => costSum cost h + cost h

theorem observableBill_le_cost (K : List (A×Z)→FiniteLaw (A×Z)) (L : List A→FiniteLaw A)
    (cost : List (A×Z)→ℝ)
    (hlocal : ∀ h, hsq (mapLaw (K h) Prod.fst) (L (h.map Prod.fst)) ≤ cost h)
    (h : List (A×Z)) :
    observableBill K L h ≤ costSum cost h := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    exact add_le_add ih (hlocal h)

theorem failMass_le_of_good_subset {X : Type*} [Fintype X] (P : FiniteLaw X)
    (A B : X→Prop) (h : ∀ x, B x → A x) : failMass P A ≤ failMass P B := by
  unfold failMass
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [mem_filter,mem_univ,true_and] at hx ⊢
    exact fun hb => hx (h x hb)
  · intro x _ _
    exact P.nonneg x

/-- The proof only needs a local conditional bound and an actual pathwise
sum which is small in probability; there is no expectation/UI assumption. -/
theorem visible_FIFO_budget (K : List (A×Z)→FiniteLaw (A×Z)) (L : List A→FiniteLaw A)
    (z0 : Z) (cost : List (A×Z)→ℝ)
    (hlocal : ∀ h, hsq (mapLaw (K h) Prod.fst) (L (h.map Prod.fst)) ≤ cost h)
    (n : ℕ) (e : ℝ) (he : 0≤e) :
    EventTVBound (pushMass (mapPath Prod.fst n) (pathLaw K [] n).mass) (pathLaw L [] n).mass
      (failMass (pathLaw K [] n) (fun w => costSum cost (finalHistory n [] w) ≤ e)+√e) := by
  have h := visible_path_TV K L z0 e he n
  have hw : visiblePathFail K L n e ≤
      failMass (pathLaw K [] n) (fun w => costSum cost (finalHistory n [] w) ≤ e) :=
    failMass_le_of_good_subset _ _ _ (fun w hw => (observableBill_le_cost K L cost hlocal _).trans hw)
  exact fun S => (h S).trans (add_le_add_right hw _)

end
end JSP960.CriticalQuery.Predictable

namespace JSP960.CriticalQuery.Poissonization
open Finset Predictable FixedSample
noncomputable section
variable {V J : Type*} [DecidableEq V] [Fintype J] [DecidableEq J]

/-- At one fine history the actual conditional marked emission is the
ordered fixed-size sample projected through the actual color label. The
equality is on every atom, not just positive nonoverflow ones. -/
theorem actual_history_ideal_step (W : Finset V) (r : ℕ) (ys : List (Observation V))
    (hy : feasible W r ys) (hp : sliceMean W r (eagerWeight (fun _ => 1) ys) ≠ 0)
    (k : ℕ) (hk : (traceCursor W r ys).2=k+1) (xs : List V) (hn : xs.Nodup)
    (hu : ∀ x∈xs,x∈(traceCursor W r ys).1)
    (hm : xs.length<(traceCursor W r ys).1.card)
    (hfull : k+1<(traceCursor W r ys).1.card)
    (c : Fin xs.length→Option J) (L : ℕ)
    (b : Option J→ℝ) (hb : ∀ i, 0≤b i) (h : ℝ) (h0 : 0<h)
    (haa : h≤(bucketSize c none:ℝ)*(((k:ℝ)+1)/(traceCursor W r ys).1.card))
    (hbb : h≤b none)
    (P : FiniteLaw (Option J→Option (Fin (L+2))))
    (hs : ∀ a, P.mass a =
      sliceMean W r (eagerWeight (fun S => if markedEval c L (readBits xs S)=a then 1 else 0) ys) /
        sliceMean W r (eagerWeight (fun _ => 1) ys)) :
    let N := (traceCursor W r ys).1.card
    let q : ℝ := ((k:ℝ)+1)/N
    let a : Option J→ℝ := fun i => bucketSize c i*q
    hsq P (poiColors b hb L) ≤
      8*((xs.length:ℝ)/((N:ℝ)-xs.length)) + 4*xs.length*q^2 +
      2*((a none-b none)^2/(4*h) + ∑ j : J, |a (some j)-b (some j)|) := by
  have he : P = mapLaw
      (bitsLaw (traceCursor W r ys).1 (traceCursor W r ys).2 xs (traceCursor_quota W r ys hy))
      (markedEval c L) := by
    apply eqLaw_of_mass
    funext a
    exact (hs a).trans (mapped_bits_after_actual_history W r ys hy hp xs (markedEval c L) a).symm
  rw [he]
  have heq : bitsLaw (traceCursor W r ys).1 (traceCursor W r ys).2 xs (traceCursor_quota W r ys hy) =
      bitsLaw (traceCursor W r ys).1 (k+1) xs hfull.le := by
    apply eqLaw_of_mass
    funext a
    simp only [bitsLaw,hk]
  rw [heq]
  exact real_marked_batch_ideal _ k xs hn hu hm hfull c L b hb h h0 haa hbb

#print axioms visible_FIFO_budget
#print axioms actual_history_ideal_step
end
end JSP960.CriticalQuery.Poissonization
