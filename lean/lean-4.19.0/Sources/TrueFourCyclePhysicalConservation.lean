module

public import TrueFourCycleSingleGateJoint
@[expose] public section

/-! Mass conservation for one physical edge and the cause-specific mixed
time representation. Here the deleted graph and accepted list are the
two outputs of the original simultaneous triangle-removal scan. -/
namespace JSP960.TrueFourCycle
open TerminalInvariants RemovalProcess RemovalTerminalLaw MeasureTheory Filter Set
open scoped BigOperators
noncomputable section
local instance : BEq Edge := instBEqOfDecidableEq
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem scan_history_sublist (g : Graph) (L : List Offer) :
    (scan g L).2.Sublist L := by
  induction L generalizing g with
  | nil => simp [scan]
  | cons T rest ih =>
    by_cases h : Eligible g T
    · simpa only [scan,if_pos h] using (ih (removeOffer g T)).cons_cons T
    · simpa only [scan,if_neg h] using (ih g).cons T

theorem gate_acceptance_insert (g : Graph) (past rest : List Offer) (T : Offer)
    (ha : T ∉ past) (hb : T ∉ rest) :
    T ∈ (scan g (past ++ T :: rest)).2 ↔ Eligible (scan g past).1 T := by
  rw [scan_append]
  dsimp only
  have hn : T ∉ (scan g past).2 := fun h => ha ((scan_history_sublist g past).subset h)
  by_cases h : Eligible (scan g past).1 T
  · simp [List.mem_append,scan,h,hn]
  · have hn' : T ∉ (scan (scan g past).1 rest).2 := fun h => hb
      ((scan_history_sublist (scan g past).1 rest).subset h)
    simp [List.mem_append,scan,h,hn,hn']

/-- The clock of a fixed type is the unique possible cause of its
acceptance. Temporarily disabling that type does not change any other
clock, and leaves its pre-arrival eligibility unchanged. -/
theorem raw_gate_acceptance (roster : List Offer) (clock : Offer → ℝ)
    (T : Offer) (g : Graph) (hr : roster.Nodup) (hT : T ∉ roster)
    (hi : Set.InjOn clock {u | u ∈ roster}) (s t : ℝ)
    (hs : ∀ u ∈ roster, clock u ≠ s) :
    T ∈ (scan g (openedOrder (T :: roster) (gateClock clock T s) t)).2 ↔
      s ≤ t ∧ Eligible (scan g
        (beforeClock clock (openedOrder roster clock t) s)).1 T := by
  rw [openedOrder_gate roster clock T hr hT hi s t hs]
  have hOff : T ∉ openedOrder roster clock t := fun h =>
    hT ((mem_openedOrder roster clock t T).mp h).1
  by_cases hst : s ≤ t
  · simp only [if_pos hst,hst,true_and]
    apply gate_acceptance_insert g
    · intro h
      exact hOff (List.mem_of_mem_filter h)
    · intro h
      exact hOff (List.mem_of_mem_filter h)
  · simp only [if_neg hst,hst,false_and,iff_false]
    exact fun h => hOff ((scan_history_sublist g _).subset h)

private theorem one_step_resource_loss (g : Graph) (hg : g.Nodup)
    (T : Offer) (h : Eligible g T) (e : Edge) :
    pind (e ∈ g) - pind (e ∈ removeOffer g T) = pind (e ∈ T.edges) := by
  by_cases he : e ∈ T.edges
  · have hs := eligible_iff_edges.mp h e he
    have hn := not_mem_remove_of_touched hg he
    norm_num [pind,he,hs,hn]
  · have hiff : e ∈ removeOffer g T ↔ e ∈ g :=
      ⟨mem_of_mem_remove,fun h => remove_preserves_untouched h he⟩
    by_cases hs : e ∈ g
    · have hs' := hiff.mpr hs
      norm_num [pind,he,hs,hs']
    · have hs' : e ∉ removeOffer g T := fun hm => hs (hiff.mp hm)
      norm_num [pind,he,hs,hs']

/-- Conservation of one physical edge on any input tape, with no
independence and no probability assumptions. All accepted types which
consume that edge appear with coefficient one, never with multiplicity. -/
theorem scan_resource_conservation (g : Graph) (hg : g.Nodup)
    (L : List Offer) (e : Edge) :
    pind (e ∈ g) - pind (e ∈ (scan g L).1) =
      ((scan g L).2.map (fun T => pind (e ∈ T.edges))).sum := by
  induction L generalizing g with
  | nil =>
    change pind (e ∈ g) - pind (e ∈ g) = 0
    exact sub_self _
  | cons T rest ih =>
    by_cases h : Eligible g T
    · simp only [scan,h,if_true,List.map_cons,List.sum_cons]
      have h1 := one_step_resource_loss g hg T h e
      have h2 := ih (removeOffer g T) (remove_nodup hg T)
      linarith
    · simpa only [scan,h,if_false] using ih g hg

private theorem listSum_eq_toFinset {ι : Type*} [DecidableEq ι] (L : List ι)
    (h : L.Nodup) (f : ι → ℝ) :
    (L.map f).sum = ∑ i ∈ L.toFinset, f i := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.nodup_cons] at h
    rw [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert (by simpa using h.1),
      ih h.2]

/-- The same conservation sum indexed by all proposed types, suitable
for linearity of the continuous expectation (and for conditioning each
summand on its particular gate clock). -/
theorem scan_resource_conservation_finset (g : Graph) (hg : g.Nodup)
    (T : Finset Offer) (L : List Offer) (hL : L.Nodup)
    (hsub : ∀ u ∈ L, u ∈ T) (e : Edge) :
    pind (e ∈ g) - pind (e ∈ (scan g L).1) =
      ∑ u ∈ T, pind (e ∈ u.edges ∧ u ∈ (scan g L).2) := by
  rw [scan_resource_conservation g hg L e,
    listSum_eq_toFinset _ ((hL.sublist (scan_history_sublist g L))) _]
  have hSet : T.filter (fun u => u ∈ (scan g L).2) = (scan g L).2.toFinset := by
    ext u
    simp only [Finset.mem_filter,List.mem_toFinset,and_iff_right_iff_imp]
    exact fun h => hsub u ((scan_history_sublist g L).subset h)
  rw [←hSet,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u ∈ (scan g L).2 <;> by_cases he : e ∈ u.edges <;> simp [pind,hu,he]

/-- Actual cutoff-time conservation, without freezing either the order
or the number of open proposals. -/
theorem raw_resource_conservation (S : Finset Offer) (clock : Offer → ℝ)
    (g : Graph) (hg : g.Nodup) (e : Edge) (t : ℝ) :
    pind (e ∈ g) - offSurvival S.toList clock g e t =
      ∑ u ∈ S, pind (e ∈ u.edges ∧ u ∈ (scan g (openedOrder S.toList clock t)).2) := by
  exact scan_resource_conservation_finset g hg S _ (openedOrder_nodup (Finset.nodup_toList S) _ _)
    (fun u hu => Finset.mem_toList.mp ((mem_openedOrder S.toList clock t u).mp hu).1) e

end
end JSP960.TrueFourCycle
