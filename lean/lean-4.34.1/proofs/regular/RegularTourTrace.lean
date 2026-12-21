module

public import RegularMeanMap
public import RegularStarTrace
@[expose] public section

/-! The transfer-matrix value holds for every socket tour, including
the two exceptional lengths. -/
open Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

namespace Marked

variable {N k n L : ℕ} {p : ℝ} (g : FixedInput (Fin k) n p)

include g in
theorem tour_weight (z : Long.Tour N (n+1) (L+1)) (y : Fin N → Star k (n+1)) :
    weight (starKernel p k n) y (Long.pins z) =
    ∏ i, starKernel p k n (z.2 i 0) (z.2 (i+1) 1) (y (z.1 i)) (y (z.1 (i+1))) := by
  rw [weight,Long.pins,prod_image (Long.edge_inj z).injOn]
  refine prod_congr rfl fun i _ => ?_
  unfold Long.edge Long.orient
  split
  · rfl
  · exact congrArg (· / ((n+1:ℕ):ℝ))
      (charge_symm p g (portPair (y (z.1 (i+1))) (z.2 (i+1) 1)) (portPair (y (z.1 i)) (z.2 i 0)))

include g in
theorem tour_trace (z : Long.Tour N (n+1) (L+1)) :
    mean (starLaw p) (fun y => weight (starKernel p k n) y (Long.pins z)) =
      Matrix.trace ((Slot.step (Fin k) n p)^(L+1)) / ((n+1:ℕ):ℝ)^(L+1) := by
  let a (i) := z.2 i 1
  let b (i) := z.2 i 0
  have h (i) : a i ≠ b i := (z.2 i).injective.ne (by decide)
  rw [← ring_expectation p L a b h]
  refine Eq.trans ?_ (mean_embedding (fun w : Star k (n+1) => starLaw p w)
    (star_total g.star_pos) z.1 (fun y => ∏ i,
      starKernel p k n (b i) (a (i+1)) (y i) (y (i+1))))
  exact congrArg (mean (fun w : Star k (n+1) => starLaw p w)) (funext (tour_weight g z))

private def pairInj {α : Type} (a b : α) (h : a ≠ b) : Fin 2 ↪ α :=
  ⟨fun i => if i = 0 then a else b,by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h,Ne.symm h]⟩

theorem as_tour {d : ℕ} (i : ℕ) (P : Pattern N d) (hp : P ∈ rings N d i) :
    ∃ z : Long.Tour N d (i+1), Long.pins z = P := by
  match i with
  | 0 =>
    obtain ⟨v,a,b,h,rfl⟩ := mem_shortPins_zero.mp hp
    let z : Long.Tour N d 1 :=
      (⟨fun _ => v,fun _ _ _ => Subsingleton.elim _ _⟩,fun _ => pairInj b a h.ne')
    refine ⟨z,?_⟩
    rw [Long.pins,show (univ : Finset (Fin 1)) = {0} by decide,image_singleton]
    change {Long.orient (v,b) (v,a)} = _
    simp [Long.orient]
  | 1 =>
    obtain ⟨v,w,a,b,c,e,hv,hab,hce,rfl⟩ := mem_shortPins_one.mp hp
    let z : Long.Tour N d 2 :=
      (pairInj v w hv.ne,fun i => if i = 0 then pairInj a b hab.ne else pairInj e c (Ne.symm hce))
    refine ⟨z,?_⟩
    rw [Long.pins,show (univ : Finset (Fin 2)) = {0,1} by decide,image_insert,image_singleton]
    change {Long.orient (v,a) (w,c),Long.orient (w,e) (v,b)} = _
    simp [Long.orient,hv,hv.not_gt]
  | i+2 => exact mem_longPins.mp hp

include g in
theorem rings_trace (o : Fin k) (i : ℕ) (P : Pattern N (n+1)) (h : P ∈ rings N (n+1) i)
    {u : ℕ} (hn : n = u+1) :
    mean (starLaw p) (fun y => weight (starKernel p k n) y P) =
      (1 + traceExcess (Channel.spectrum o p u) i) / ((n+1:ℕ):ℝ)^(i+1) := by
  subst n
  obtain ⟨z,rfl⟩ := as_tour i P h
  rw [tour_trace g,Channel.traces o g]

#print axioms rings_trace
end Marked
end Response.Regular.PairingLimit
