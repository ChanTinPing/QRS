module

public import TrueFourCycleNativeInitialNamedChargedCover
@[expose] public section

/-! Extensional transport for the one private branch of a
decoded initial chart. It identifies the literal parent call
and its address, not only the physical triangle label. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {g : Graph} {os : List Offer} {B L k : ℕ}

theorem fixed_equal_lists_keep_literal_entries {A : Type*} {l r : List A}
    (h : l=r) (i : Fin l.length) :
    l[i]=r[Fin.cast (congrArg List.length h) i] := by
  subst r
  rfl

set_option maxHeartbeats 3900000 in
theorem decoded_private_paid_fins_match_the_actual_branch
    (ban : Finset Offer) (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (code : EffectiveInitialMarkedCodes g os B ban v vs k)
    (e : HostEdge g) (y : Address Unit g (trimOffers os ban) B)
    (W : List (PrivateMember g (trimOffers os ban) B))
    (hW : decodedInitialPrivatePath ban v vs code=W)
    (hLast : W.getLast?=some (e,y)) (hStem : IsPrivateStemChain e [] W) :
    let keep : Finset (Fin W.length) := Finset.univ.filter (fun j=>W[j].2≠y)
    ∃ E : DecodedInitialPrivateSlots ban v vs code≃keep,
      (∀ j,(decodedInitialPrivatePath ban v vs code)[j.val]=(e,W[(E j).val].2)) ∧
      (Finset.univ \ decodedInitialPrivateKept ban v vs code).card≤1 := by
  classical
  intro keep
  let V := decodedInitialPrivatePath ban v vs code
  let cast := Fin.cast (congrArg List.length hW)
  let rev := Fin.cast (congrArg List.length hW.symm)
  have hValue (i : Fin V.length) : V[i]=W[cast i] := fixed_equal_lists_keep_literal_entries hW i
  have hTag (i : Fin W.length) : W[i].1=e :=
    (private_stem_chain_mem e [] W hStem _ (List.getElem_mem i.isLt)).1
  have hCondition (i : Fin V.length) :
      i∈decodedInitialPrivateKept ban v vs code ↔ cast i∈keep := by
    change (i∈Finset.univ.filter (fun j : Fin V.length=>some V[j]≠V.getLast?)) ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,keep]
    have hL : V.getLast?=some (e,y) := (congrArg List.getLast? hW).trans hLast
    rw [hL,hValue]
    constructor
    · intro h he
      exact h (congrArg some (Prod.ext (hTag (cast i)) he))
    · intro h he
      exact h (congrArg Prod.snd (Option.some.inj he))
  have hLR (i : Fin V.length) : rev (cast i)=i := Fin.ext rfl
  have hRL (j : Fin W.length) : cast (rev j)=j := Fin.ext rfl
  let E : DecodedInitialPrivateSlots ban v vs code≃keep :=
    ⟨fun i=>⟨cast i.val,(hCondition i.val).mp i.property⟩,
      fun j=>⟨rev j.val,(hCondition (rev j.val)).mpr (hRL j.val ▸ j.property)⟩,
      fun i=>Subtype.ext (hLR i.val),fun j=>Subtype.ext (hRL j.val)⟩
  refine ⟨E,?_,?_⟩
  · intro j
    change V[j.val]=(e,W[cast j.val].2)
    rw [hValue]
    exact Prod.ext (hTag _) rfl
  · apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' : i∉decodedInitialPrivateKept ban v vs code := (Finset.mem_sdiff.mp hi).2
    have hj' : j∉decodedInitialPrivateKept ban v vs code := (Finset.mem_sdiff.mp hj).2
    have hi0 : (W[cast i]).2=y := by
      by_contra hn
      exact hi' ((hCondition i).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    have hj0 : (W[cast j]).2=y := by
      by_contra hn
      exact hj' ((hCondition j).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    have hS := strict_private_stem_lengths_injective ban W e hStem
    have he : cast i=cast j := hS (by
      change (callStem W[cast i].2.1).length=(callStem W[cast j].2.1).length
      rw [hi0,hj0])
    exact (hLR i).symm.trans ((congrArg rev he).trans (hLR j))

end
end JSP960.TrueFourCycle

