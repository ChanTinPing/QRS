module

public import CriticalQueryActualLatePhysicalInventory
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_late_event_tail_of_supported_implication {X : Type*} [Fintype X]
    (P : FiniteLaw X) (A B : X→Prop) [DecidablePred A] [DecidablePred B]
    (h : ∀ x,0<P.mass x → A x → B x) : eventMass P A≤eventMass P B := by
  unfold eventMass
  simp only [sum_filter]
  apply sum_le_sum
  intro x _
  by_cases hx : 0<P.mass x
  · by_cases hA : A x
    · rw [ite_eq_left hA,ite_eq_left (h x hx hA)]
    · rw [ite_eq_right hA]
      split
      · exact (P.nonneg _)
      · exact le_rfl
  · have hz : P.mass x=0 := le_antisymm (le_of_not_gt hx) (P.nonneg _)
    simp [hz]

theorem actual_late_physical_width_roots_tail
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card)
    (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (K M : ℕ) (hK : 0<K) (hKW : K≤Wh.K) (hW : Wh.cap≤W+2)
    (δ t ℓ : ℝ) (hδ : 0≤δ) (ht : 0≤t) (hCrit : |(Wh.r:ℝ)*p-1|≤δ)
    (hM : δ≤(M:ℝ)*p) (hℓ : 0≤ℓ) (hℓK : ℓ≤(K:ℝ)) :
    let T := initCanonical univ Wh.r hr
    let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
      cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
    let Z := intervalThreshold ((Wh.cap:ℝ)+1) 1 (K:ℝ) ℓ
    let E := (Wh.r:ℝ)*Real.exp ((Wh.r:ℝ)*p*(Real.exp t-1)-t*Wh.cap)
    eventMass (pathLaw (orderedLiftKernel G T W L) [] K) (fun w=>∃ m : Fin (K+1),
      let S := orderedFineCursor G T W (finalHistory m.val [] (takeTape K m.val (Nat.le_of_lt_succ m.isLt) w))
      1+2*Z+(M:ℝ)*δ+(K:ℝ)*E < ((active S.state.queue).length:ℝ) ∨
        1+Z+(K:ℝ)*(δ+((K*(Wh.cap+1):ℕ):ℝ)*p+E)<(S.state.roots.card:ℝ))≤
      (2*((K:ℝ)+1))*Real.exp (-ℓ) := by
  classical
  let T := initCanonical univ Wh.r hr
  let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let Z := intervalThreshold ((Wh.cap:ℝ)+1) 1 (K:ℝ) ℓ
  let E := (Wh.r:ℝ)*Real.exp ((Wh.r:ℝ)*p*(Real.exp t-1)-t*Wh.cap)
  let Q := 1+2*Z+(M:ℝ)*δ+(K:ℝ)*E
  let J := 1+Z+(K:ℝ)*(δ+((K*(Wh.cap+1):ℕ):ℝ)*p+E)
  let bad (w : Path (IntegerAction W) K) := ∃ m : Fin (K+1),
    let h := finalHistory m.val [] (takeTape K m.val (Nat.le_of_lt_succ m.isLt) w)
    Q < ((ordinalFromCounts h).queue.length:ℝ) ∨ J < (ordinalCountRestarts h:ℝ)
  have hBudget := (Nat.mul_le_mul_right (Wh.cap+1) hKW).trans Wh.quota
  have H := literal_reference_count_width_roots_tail (W:=W) Wh.cap Wh.r K M p hp hp1
      hK hW hBudget δ t ℓ hδ ht hCrit hM hℓ hℓK
  change eventMass (pathLaw L [] K) bad≤_ at H
  have hMarg := actual_ordered_lift_count_event_exact G T W L K [] bad
  simp only [List.map_nil] at hMarg
  rw [←hMarg] at H
  apply le_trans _ H
  apply actual_late_event_tail_of_supported_implication
  intro w hw hB
  obtain ⟨m,hB⟩:=hB
  refine ⟨m,?_⟩
  have hI := actual_late_inventory_on_prefix G Wh W d hr p hp hp1 K m.val
    (Nat.le_of_lt_succ m.isLt) hKW w hw
  dsimp only at hI hB ⊢
  rw [←hI.1,←hI.2]
  exact hB

#print axioms actual_late_physical_width_roots_tail
end
end JSP960.CriticalQuery.FixedSample
