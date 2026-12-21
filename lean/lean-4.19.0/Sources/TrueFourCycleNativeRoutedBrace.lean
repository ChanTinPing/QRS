module

public import TrueFourCycleNativeInitialFreshGeometry
public import TrueFourCycleNativeActualEffectiveBrace
@[expose] public section

/-! Take the two active legs of the real polarized *routed*
effective scanner. This theorem needs no induced-core condition.
The former assertion through the raw logical owner is used only
after an inducedness diagnostic has passed. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B d : ℕ}

def routedBraceBit (ban : Finset Offer)
    (num : EffectiveScopedBase g os B ban≃Fin d)
    (depth : ℕ) (c : Call Root g os B) (t : ℝ) (y : Fin d→ℝ) : Bool :=
  (timed (y∘num∘realRoutedEffectiveKey ban) (realRoutedEffectiveCatalogue ban)
    (realRoutedEffectiveNext ban) depth (.inl c) t).2

def routedBraceScore (ban : Finset Offer)
    (num : EffectiveScopedBase g os B ban≃Fin d) (depth : ℕ)
    (c : Call Root g os B) (t : ℝ) (y : Fin d→ℝ) : ℝ :=
  pathBoolWeight (routedBraceBit ban num depth c t y)

def RoutedBraceLeg (ban : Finset Offer)
    (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d) (depth : ℕ)
    (c : Call Root g os B) (t : ℝ) (x y : Fin d→ℝ) : Prop :=
  ∃ (L : List (RealRoutedEffectiveAddress Root g os ban B)) (swap : Bool),
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let p := if swap then y∘num∘key else x∘num∘key
    let q := if swap then x∘num∘key else y∘num∘key
    PairedPivotPath (realRoutedEffectiveCatalogue ban ∘ realRoutedEffectiveNext ban)
      key (num.symm i) depth p q t (realRoutedEffectiveCatalogue ban (.inl c)) L

theorem routed_bool_flip_supplies_active_leg
    (ban : Finset Offer) (num : EffectiveScopedBase g os B ban≃Fin d)
    (i : Fin d) (depth : ℕ) (c : Call Root g os B) (t : ℝ)
    (x y : Fin d→ℝ) (hAgree : ∀ j,j≠i → x j=y j)
    (h : routedBraceBit ban num depth c t x≠routedBraceBit ban num depth c t y) :
    RoutedBraceLeg ban num i depth c t x y := by
  let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let X := x∘num∘key
  let Y := y∘num∘key
  have hPair {p q : RealRoutedEffectiveAddress Root g os ban B→ℝ}
      (hAg : ∀ o,key o≠num.symm i → p o=q o)
      (hp : (timed p cat next depth (.inl c) t).2=true)
      (hq : (timed q cat next depth (.inl c) t).2=false) :
      ∃ L,PairedPivotPath (cat∘next) key (num.symm i) depth p q t (cat (.inl c)) L := by
    rw [congrArg Prod.snd (timed_forget p cat next depth (.inl c) t)] at hp
    rw [congrArg Prod.snd (timed_forget q cat next depth (.inl c) t)] at hq
    exact paired_pivot_path_of_signed_difference (cat∘next) key (num.symm i)
      depth p q hAg t (cat (.inl c)) hp hq
  have hAg (o : RealRoutedEffectiveAddress Root g os ban B) (hn : key o≠num.symm i) : X o=Y o :=
    hAgree _ (fun hEq=>hn (num.apply_eq_iff_eq_symm_apply.mp hEq))
  change (timed X cat next depth (.inl c) t).2≠(timed Y cat next depth (.inl c) t).2 at h
  cases hL:(timed X cat next depth (.inl c) t).2 <;> cases hR:(timed Y cat next depth (.inl c) t).2
  · exact (h (hL.trans hR.symm)).elim
  · obtain ⟨L,hP⟩ := hPair (fun o ho=>(hAg o ho).symm) hR hL
    exact ⟨L,true,hP⟩
  · obtain ⟨L,hP⟩ := hPair hAg hL hR
    exact ⟨L,false,hP⟩
  · exact (h (hL.trans hR.symm)).elim

theorem nonzero_routed_brace_supplies_two_actual_legs_without_inducedness
    (ban : Finset Offer) (num : EffectiveScopedBase g os B ban≃Fin d)
    (i : Fin d) (x : RawTwoTape d) (depth : ℕ)
    (a b c : Call Root g os B) (s t u : ℝ) :
    let base := hybrid x d
    let swap := hybrid (pointSwap i x) d
    let plus := hybrid x (i.val+1)
    let minus := hybrid x i.val
    activePassiveBrace i (routedBraceScore ban num depth a s)
      (routedBraceScore ban num depth b t) (routedBraceScore ban num depth c u) x≠0 →
    RoutedBraceLeg ban num i depth a s base swap ∧
      (RoutedBraceLeg ban num i depth b t plus minus ∨
       RoutedBraceLeg ban num i depth c u plus minus) := by
  intro base swap plus minus hNon
  let F := routedBraceScore ban num depth a s
  let G := routedBraceScore ban num depth b t
  let H := routedBraceScore ban num depth c u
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
  refine ⟨routed_bool_flip_supplies_active_leg ban num i depth a s base swap
    (fun j=>full_hybrid_only_pivot_swapped i j x) (fun h=>hL (congrArg pathBoolWeight h)),?_⟩
  rcases hR with hh|hh
  · exact .inl (routed_bool_flip_supplies_active_leg ban num i depth b t plus minus
      (fun j=>adjacent_hybrids_agree_off_pivot i j x) (fun h=>hh (congrArg pathBoolWeight h)))
  · exact .inr (routed_bool_flip_supplies_active_leg ban num i depth c u plus minus
      (fun j=>adjacent_hybrids_agree_off_pivot i j x) (fun h=>hh (congrArg pathBoolWeight h)))

end
end JSP960.TrueFourCycle

