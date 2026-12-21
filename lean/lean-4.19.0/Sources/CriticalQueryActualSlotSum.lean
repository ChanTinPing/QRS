module

public import CriticalQueryActualDeepSlot
public import CriticalQueryAdaptiveBinBudget
@[expose] public section

/-! Total active-rank error, with the untouched short root cohorts charged
once per actual restart, not once per possible shape or endpoint. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FIFO FixedSample TrueChronology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_raw_slot_error_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : CanonicalCursor V)
    {S : Finset V} (hInv : liveInvariant G S U.state)
    (J B W : ℕ) (hB : 0<B) (hWJ : W≤(J+1)*B)
    (hW : (active U.state.queue).length≤W) (C c : ℝ)
    (hC : 0≤C) (hc : 0≤c)
    (hCode : ∀ x y,x≠y→codegreeOff G y x≤C) :
    visibleRowSlotError G J B c U≤((W:ℝ)*(C+c)) := by
  cases hQ : U.state.queue.current with
  | nil => simpa only [visibleRowSlotError,hQ] using mul_nonneg (Nat.cast_nonneg W) (add_nonneg hC hc)
  | cons x old =>
    let A := old++U.state.queue.next
    have hShape : active U.state.queue=x::A := by simp only [active,hQ,List.cons_append,A]
    have hN : (x::A).Nodup := hShape ▸ hInv.1
    have hNd := (List.nodup_cons.mp hN).2
    have hLen : A.length≤W := by rw [hShape,List.length_cons] at hW; omega
    have hBin (j : Fin (J+1)) :
        |weight (fun y=>codegreeOff G y x) (rankBinPart B A j)-c*(rankBinPart B A j).length| ≤
          ((rankBinPart B A j).length:ℝ)*(C+c) := by
      rw [mul_comm c,←weight_const c,←weight_sub]
      apply weight_abs_le
      intro y hy
      have hy' : y∈A := ((List.take_sublist _ _).trans (List.drop_sublist _ _)).subset hy
      have hv : x≠y := fun e=>(List.nodup_cons.mp hN).1 (e ▸ hy')
      have hz : 0≤codegreeOff G y x := by unfold codegreeOff; split <;> positivity
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg hz,abs_of_nonneg hc]
        exact add_le_add_right (hCode x y hv) _)
    simp only [visibleRowSlotError,hQ,rankSlotDeviation]
    apply (sum_le_sum (fun j _=>hBin j)).trans
    rw [←sum_mul,←Nat.cast_sum,rankBinParts_total B hB A hNd (hLen.trans hWJ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hLen) (add_nonneg hC hc)

omit [Fintype V] in
theorem actual_birth_card_from_retained_sample
    (G : SimpleGraph V) [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}
    (C : TrueChronology G P S K) (M : ℕ) (hM : 1≤M)
    (hS : S⊆P) (hSample : ∀ x∈P,(hostHits G x S).card≤M) :
    ∀ i<K,(C.births i).card≤M := by
  have hStep {T U : LiveState V} {o : Observation V}
      (h : TrueBFSStep G S T o U) (hInv : liveInvariant G S T) : (observationBirth o).card≤M := by
    cases h with
    | pop x old hQ born hNd hBirth =>
      have hx : x∈oldActive T := List.mem_toFinset.mpr (by simp [active,hQ])
      have hSub : children G x T.unseen S⊆hostHits G x S := by
        intro y hy
        obtain ⟨hS',hAdj⟩ := mem_inter.mp hy
        exact mem_filter.mpr ⟨hS',(mem_filter.mp hAdj).2⟩
      simp only [observationBirth,hBirth]
      exact (card_le_card hSub).trans (hSample x (hS (hInv.2.1 hx)))
    | restart x _ _ _ =>
      simpa only [observationBirth,card_singleton] using hM
  intro i hi
  exact hStep (C.transitions i hi) (C.invariant hS i hi.le)

theorem actual_rank_slot_sum_from_deep_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}
    (C : TrueChronology G P S K) (hS : S⊆P)
    (T : CanonicalCursor V) (tr : Path (Arrival (V:=V)) K)
    (J B W M d : ℕ) (hB : 0<B) (hWJ : W≤(J+1)*B) (hM : 1≤M)
    (hWidths : ∀ i≤K,(active (C.state i).queue).length≤W)
    (hSame : ∀ i : Fin K,C.state i.val=(truePathCursor G T K tr i.val).state)
    (hSample : ∀ x∈P,(hostHits G x S).card≤M)
    (b c L R : ℝ) (hb : 0≤b) (hc : 0≤c) (hL : 0≤L)
    (hCode : ∀ x y,x≠y→codegreeOff G y x≤b)
    (hRoot : ((C.state K).roots.card:ℝ)≤R)
    (hDeep : ∀ i : Fin K,d≤(C.state i.val).queue.generation →
      visibleRowSlotError G J B c (truePathCursor G T K tr i.val)≤L) :
    (∑ i : Fin K,visibleRowSlotError G J B c (truePathCursor G T K tr i.val))≤
      (K:ℝ)*L+R*(shallowBudget M d:ℝ)*((W:ℝ)*(b+c)) := by
  classical
  let A := C.shallowPopIndices d K
  let cost : ℕ→ℝ := fun i=>visibleRowSlotError G J B c (truePathCursor G T K tr i)
  have hC : (A.card:ℝ)≤R*(shallowBudget M d:ℝ) := by
    have h := actual_shallow_pop_count C M d K (le_refl K)
      (actual_birth_card_from_retained_sample G C M hM hS hSample)
    have hd : A.card≤(C.state K).roots.card*shallowBudget M d := by
      exact (Nat.le_add_right _ _).trans h
    push_cast at *
    exact (show (A.card:ℝ)≤_ from by exact_mod_cast hd).trans
      (mul_le_mul_of_nonneg_right hRoot (Nat.cast_nonneg _))
  have hPoint : ∀ i∈range K,cost i≤L+(if i∈A then ((W:ℝ)*(b+c)) else 0) := by
    intro i hi
    let j : Fin K := ⟨i,mem_range.mp hi⟩
    let U := truePathCursor G T K tr i
    have hu : C.state i=U.state := hSame j
    by_cases h : i∈A
    · rw [if_pos h]
      have he := actual_raw_slot_error_bound G U (hu ▸ C.invariant hS i j.isLt.le) J B W hB hWJ
        (hu ▸ hWidths i j.isLt.le) b c hb hc hCode
      exact he.trans (le_add_of_nonneg_left hL)
    · rw [if_neg h,add_zero]
      by_cases hp : i∈C.popIndices
      · have hd' : d≤(C.state i).queue.generation := by
          by_contra hn
          exact h (mem_filter.mpr ⟨hi,hp,Nat.lt_of_not_ge hn⟩)
        exact hDeep j hd'
      · have hNil : U.state.queue.current=[] := by
          have hh : active (C.state i).queue=[] := by
            by_contra hn
            exact hp (mem_filter.mpr ⟨hi,hn⟩)
          rw [hu] at hh
          exact (List.append_eq_nil_iff.mp hh).1
        change visibleRowSlotError G J B c U≤L
        simpa only [visibleRowSlotError,hNil] using hL
  have hz := sum_le_sum hPoint
  rw [Fin.sum_univ_eq_sum_range (fun i=>cost i)]
  refine hz.trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,←sum_filter]
  have he : (range K).filter (fun i=>i∈A)=A := by
    ext i
    exact mem_filter.trans ⟨And.right,fun hi=>⟨(mem_filter.mp hi).1,hi⟩⟩
  rw [he,sum_const,nsmul_eq_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hC (by positivity)) _

#print axioms actual_rank_slot_sum_from_deep_bound
end
end JSP960.CriticalQuery.Predictable
