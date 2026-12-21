module

public import RegularTourTrace
public import RegularSlotChange
public import RegularMenuRule
@[expose] public section

/-! The residual trace is a fixed finite sum independent of the labels,
orientation and sockets used to describe a particular cycle. -/
open Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

namespace Marked

variable {N k n L : ℕ} {p : ℝ} (g : FixedInput (Fin k) n p)

private theorem linked_iff (z : Long.Tour N (n+1) (L+1)) (hL : 2 < L+1)
    (y : Fin N → Star k (n+1)) :
    menuRule k (n+1) N (Long.pins z) y ↔ linked (y ∘ z.1) := by
  rw [menuRule,Long.pins_card,or_iff_right hL.not_ge]
  constructor
  · intro h i
    obtain ⟨c,hc,hc'⟩ := h _ (Long.edge_mem z i)
    unfold Long.edge Long.orient at hc hc'
    split at hc <;> rename_i hh
    · rw [ite_eq_left hh] at hc'
      exact ⟨c,hc,hc'⟩
    · rw [ite_eq_right hh] at hc'
      exact ⟨c,hc',hc⟩
  · intro h e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨c,hc,hc'⟩ := h i
    unfold Long.edge Long.orient
    split
    · exact ⟨c,hc,hc'⟩
    · exact ⟨c,hc',hc⟩

include g in
theorem linked_tour (z : Long.Tour N (n+1) (L+1)) (hL : 2 < L+1) :
    mean (starLaw p) (localWeight (starKernel p k n) (Long.pins z)
      (menuRule k (n+1) N (Long.pins z))) =
      linkedMean p k (fun i => z.2 i 1) (fun i => z.2 i 0) := by
  let f (y : Fin (L+1) → Star k (n+1)) :=
    if linked y then ringProduct p k (fun i => z.2 i 1) (fun i => z.2 i 0) y else 0
  refine Eq.trans ?_ (mean_embedding (fun w : Star k (n+1) => starLaw p w)
    (star_total g.star_pos) z.1 f)
  refine congrArg (mean (fun w : Star k (n+1) => starLaw p w)) (funext fun y => ?_)
  exact if_congr (linked_iff z hL y) (tour_weight g z y) rfl

def residualValue (k u : ℕ) (p : ℝ) (i : ℕ) :=
  if i < 2 then 0 else
    ((u+2:ℕ):ℝ)^(i+1) * linkedMean (n:=u+1) (L:=i) p k (fun _ => 1) (fun _ => 0)

theorem cycle_values {u : ℕ} (a : FixedInput (Fin k) (u+1) p) (o : Fin k) :
    CycleValues (starLaw p) (starKernel p k (u+1)) (menuRule k (u+2))
      (Channel.spectrum o p u) (residualValue k u p) := by
  refine ⟨star_total a.star_pos,fun _ _ P _ => menu_reads P,
    fun _ i P h => rings_trace a o i P h rfl,?_⟩
  intro N i P h
  by_cases hi : i < 2
  · rw [ite_eq_left hi,← rings_trace a o i P h rfl]
    refine congrArg (mean (fun w : Star k (u+2) => starLaw p w)) (funext fun y => ?_)
    exact ite_eq_left (Or.inl (by rw [(rings_circuit i P h).2]; omega))
  obtain ⟨z,rfl⟩ := as_tour i P h
  rw [linked_tour a z (by omega),ite_eq_right hi,residualValue,ite_eq_right hi,
    mul_div_cancel_left₀ _ (by positivity)]
  exact linked_invariant _ _ _ _ _ _ (fun i => (z.2 i).injective.ne (by decide))
    (fun _ => one_ne_zero)

#print axioms cycle_values
end Marked
end Response.Regular.PairingLimit
