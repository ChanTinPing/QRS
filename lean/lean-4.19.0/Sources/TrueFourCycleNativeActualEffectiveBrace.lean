module

public import TrueFourCycleNativeConcretePairedFirstExtra
public import TrueFourCycleActualTwoActivePaths
@[expose] public section

/-! The effective polarized three-root brace produces exactly two
active marker paths at the same logical pivot, on its genuine X/Y
hybrid arrays. The third call need not be pivotal or independent;
it is still one of the original brace lanes. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B d : ℕ}

def effectiveBraceBit (seed : Finset Edge) (ban : Finset Offer)
    (num : EffectiveScopedBase g os B ban≃Fin d)
    (depth : ℕ) (c : Call Root g os B) (t : ℝ) (y : Fin d→ℝ) : Bool :=
  (timed (y∘num∘logicalMarkerOf seed ban) (logicalEffectiveCatalog ban) nextCall depth c t).2

def effectiveBraceScore (seed : Finset Edge) (ban : Finset Offer)
    (num : EffectiveScopedBase g os B ban≃Fin d) (depth : ℕ)
    (c : Call Root g os B) (t : ℝ) (y : Fin d→ℝ) : ℝ :=
  pathBoolWeight (effectiveBraceBit seed ban num depth c t y)

theorem full_hybrid_only_pivot_swapped (i j : Fin d) (x : RawTwoTape d) (h : j≠i) :
    hybrid x d j=hybrid (pointSwap i x) d j := by
  rw [show hybrid x d j=x (j,false) by simp [hybrid,j.isLt],
    show hybrid (pointSwap i x) d j=pointSwap i x (j,false) by simp [hybrid,j.isLt],
    pointSwap_apply,pointSwapIndex,Equiv.swap_apply_of_ne_of_ne]
  · exact fun hEq=>h (congrArg Prod.fst hEq)
  · exact fun hEq=>h (congrArg Prod.fst hEq)

theorem adjacent_hybrids_agree_off_pivot (i j : Fin d) (x : RawTwoTape d) (h : j≠i) :
    hybrid x (i.val+1) j=hybrid x i.val j := by
  have hNe : j.val≠i.val := fun hEq=>h (Fin.ext hEq)
  have hI : (j.val < i.val+1)↔j.val < i.val := by omega
  unfold hybrid
  by_cases q : j.val < i.val
  · simp only [ite_eq_left q,ite_eq_left (hI.mpr q)]
  · simp only [ite_eq_right q,ite_eq_right (fun h=>q (hI.mp h))]

def EffectiveActiveLeg (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (ban : Finset Offer)
    (num : EffectiveScopedBase g os B ban≃Fin d) (pivot : Fin d) (depth : ℕ)
    (start : Call Root g os B) (cut : ℝ) (x y : Fin d→ℝ) : Prop :=
  let cat := logicalEffectiveCatalog (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let kind : Address Root g os B→EffectiveScopedBase g os B ban := logicalMarkerOf seed ban
  let L := x∘num∘kind
  let R := y∘num∘kind
  ∃ (M : DeclaredMarkerBlock (Root:=Root) hinit seed depth)
    (w : List (Address Root g os B)) (swap : Bool),
    let left := if swap then R else L
    let right := if swap then L else R
    M.start=start ∧ M.actions=pivotalActions nextCall start w ∧ kind M.pivot=num.symm pivot ∧
    PairedPivotPath (cat∘nextCall) kind (num.symm pivot) depth left right cut (cat start) w

set_option maxHeartbeats 2400000 in
theorem effective_bool_flip_supplies_active_leg
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (ban : Finset Offer)
    (num : EffectiveScopedBase g os B ban≃Fin d) (pivot : Fin d) (depth : ℕ)
    (c : Call Root g os B) (t : ℝ)
    (hFocus : (physicalCall c).focus⊆seed) (hStart : c.history.back=[])
    (x y : Fin d→ℝ) (hAgree : ∀ j,j≠pivot→x j=y j)
    (hRawX : ¬RawReach (x∘num∘logicalMarkerOf seed ban) (logicalEffectiveCatalog ban) nextCall depth c t)
    (hRawY : ¬RawReach (y∘num∘logicalMarkerOf seed ban) (logicalEffectiveCatalog ban) nextCall depth c t)
    (h : effectiveBraceBit seed ban num depth c t x≠effectiveBraceBit seed ban num depth c t y) :
    EffectiveActiveLeg hinit seed ban num pivot depth c t x y := by
  let cat := logicalEffectiveCatalog (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let kind : Address Root g os B→EffectiveScopedBase g os B ban := logicalMarkerOf seed ban
  let L := x∘num∘kind
  let R := y∘num∘kind
  let P := actualPresentation Root g os B hinit
  have hPair {left right : Address Root g os B→ℝ}
      (hAg : ∀ o,kind o≠num.symm pivot→left o=right o)
      (hR₁ : ¬RawReach left cat nextCall depth c t) (hR₂ : ¬RawReach right cat nextCall depth c t)
      (hl : (timed left cat nextCall depth c t).2=true)
      (hr : (timed right cat nextCall depth c t).2=false) :
      ∃ (M : DeclaredMarkerBlock (Root:=Root) hinit seed depth) (w : List (Address Root g os B)),
        M.start=c ∧ M.actions=pivotalActions nextCall c w ∧ kind M.pivot=num.symm pivot ∧
        PairedPivotPath (cat∘nextCall) kind (num.symm pivot) depth left right t (cat c) w := by
    rw [congrArg Prod.snd (timed_forget left cat nextCall depth c t)] at hl
    rw [congrArg Prod.snd (timed_forget right cat nextCall depth c t)] at hr
    obtain ⟨w,hW⟩ := paired_pivot_path_of_signed_difference (cat∘nextCall) kind (num.symm pivot)
      depth left right hAg t (cat c) hl hr
    obtain ⟨a,b,_,_,_,hT,_,hAnc,hLen,_⟩ := paired_pivotal_trace_has_actual_prices P cat
      (logical_effective_catalog_subset_raw ban) kind (num.symm pivot) depth depth le_rfl
      left right t c w hR₁ hR₂ hW
    exact ⟨⟨c,a,b,pivotalActions nextCall c w,hAnc,hFocus,hStart,by change (pivotalActions P.next c w).length/2≤_; omega⟩,w,rfl,rfl,hT,hW⟩
  have hAg (o : Address Root g os B) (hn : kind o≠num.symm pivot) : L o=R o :=
    hAgree _ (fun hEq=>hn (num.eq_symm_apply.mpr hEq))
  change (timed L cat nextCall depth c t).2≠(timed R cat nextCall depth c t).2 at h
  cases hL:(timed L cat nextCall depth c t).2 <;> cases hR:(timed R cat nextCall depth c t).2
  · exact (h (hL.trans hR.symm)).elim
  · obtain ⟨M,w,hM,hT,hW,hPath⟩ := hPair (fun o hn=>(hAg o hn).symm) hRawY hRawX hR hL
    exact ⟨M,w,true,hM,hT,hW,hPath⟩
  · obtain ⟨M,w,hM,hT,hW,hPath⟩ := hPair hAg hRawX hRawY hL hR
    exact ⟨M,w,false,hM,hT,hW,hPath⟩
  · exact (h (hL.trans hR.symm)).elim

set_option maxHeartbeats 2500000 in
theorem nonzero_effective_brace_gives_actual_pair_of_legs
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (ban : Finset Offer)
    (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d) (x : RawTwoTape d) (depth : ℕ)
    (a b c : Call Root g os B) (s t u : ℝ)
    (ha : (physicalCall a).focus⊆seed ∧ a.history.back=[])
    (hb : (physicalCall b).focus⊆seed ∧ b.history.back=[])
    (hc : (physicalCall c).focus⊆seed ∧ c.history.back=[]) :
    let base := hybrid x d
    let swap := hybrid (pointSwap i x) d
    let plus := hybrid x (i.val+1)
    let minus := hybrid x i.val
    let cat := logicalEffectiveCatalog (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let kind : Address Root g os B→EffectiveScopedBase g os B ban := logicalMarkerOf seed ban
    let good := fun y j v=>¬RawReach (y∘num∘kind) cat nextCall depth j v
    good base a s → good swap a s →
    good plus b t → good minus b t → good plus c u → good minus c u →
    activePassiveBrace i (effectiveBraceScore seed ban num depth a s)
      (effectiveBraceScore seed ban num depth b t) (effectiveBraceScore seed ban num depth c u) x≠0 →
    EffectiveActiveLeg hinit seed ban num i depth a s base swap ∧
      (EffectiveActiveLeg hinit seed ban num i depth b t plus minus ∨
       EffectiveActiveLeg hinit seed ban num i depth c u plus minus) := by
  intro base swap plus minus cat kind good hA hA' hB hB' hC hC' hNon
  let F := effectiveBraceScore seed ban num depth a s
  let G := effectiveBraceScore seed ban num depth b t
  let H := effectiveBraceScore seed ban num depth c u
  change activePassiveBrace i F G H x≠0 at hNon
  have hL : F base≠F swap := by
    intro hz
    apply hNon
    unfold activePassiveBrace leftDiff
    change ((F base-F swap)*_) = 0
    rw [hz,sub_self,zero_mul]
  have hR : G plus≠G minus ∨ H plus≠H minus := by
    by_contra! hz
    apply hNon
    unfold activePassiveBrace pivotDiff
    change _ * ((G plus-G minus)*H plus+G minus*(H plus-H minus))=0
    rw [hz.1,hz.2,sub_self,sub_self,zero_mul,mul_zero,add_zero,mul_zero]
  refine ⟨effective_bool_flip_supplies_active_leg hinit seed ban num i depth a s ha.1 ha.2 base swap
    (fun j=>full_hybrid_only_pivot_swapped i j x) hA hA'
    (fun h=>hL (congrArg pathBoolWeight h)),?_⟩
  rcases hR with hh|hh
  · exact .inl (effective_bool_flip_supplies_active_leg hinit seed ban num i depth b t hb.1 hb.2
      plus minus (fun j=>adjacent_hybrids_agree_off_pivot i j x) hB hB'
      (fun h=>hh (congrArg pathBoolWeight h)))
  · exact .inr (effective_bool_flip_supplies_active_leg hinit seed ban num i depth c u hc.1 hc.2
      plus minus (fun j=>adjacent_hybrids_agree_off_pivot i j x) hC hC'
      (fun h=>hh (congrArg pathBoolWeight h)))

end
end JSP960.TrueFourCycle

