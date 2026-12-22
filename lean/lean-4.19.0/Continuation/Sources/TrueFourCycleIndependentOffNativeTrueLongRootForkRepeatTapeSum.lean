module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkRepeatTapeSlices
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

private abbrev OffLongRepeatBlocks (I : Type*) (a b c : ℕ) :=
  I×(Fin a→I)×(Fin b→I)×(Fin c→I)

private def offLongRepeatBlockList {I : Type*} {a b c : ℕ}
    (u : OffLongRepeatBlocks I a b c) : List I :=
  List.ofFn u.2.1 ++ u.1::(List.ofFn u.2.2.1 ++ u.1::List.ofFn u.2.2.2)

private theorem off_long_block_headvals {I : Type*} {a b c : ℕ}
    (u : OffLongRepeatBlocks I a b c) :
    (offLongRepeatBlockList u)[a]?=some u.1 ∧
      (offLongRepeatBlockList u)[a+b+1]?=some u.1 := by
  unfold offLongRepeatBlockList
  constructor
  · rw [List.getElem?_append_right (by simp)]
    simp
  · rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega)]
    rw [List.length_ofFn,show a+b+1-a=b+1 by omega]
    simp only [List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by simp)]
    simp

private theorem off_long_block_list_injective {I : Type*} {a b c : ℕ} :
    Function.Injective (@offLongRepeatBlockList I a b c) := by
  rintro ⟨x,u,v,w⟩ ⟨y,u',v',w'⟩ h
  have hx := (off_long_block_headvals (x,u,v,w)).1
  have hy := (off_long_block_headvals (y,u',v',w')).1
  rw [h,hy] at hx
  cases Option.some.inj hx
  unfold offLongRepeatBlockList at h
  have hu := congrArg (List.take a) h
  have hu' : List.ofFn u=List.ofFn u' := by
    have k (t : Fin a→I) (L : List I) : (List.ofFn t++L).take a=List.ofFn t := by
      have ha : a=(List.ofFn t).length := by simp
      nth_rw 1 [ha]
      rw [List.take_left]
    simpa only [k] using hu
  have huv := off_long_root_ofFn_injective a hu'
  subst u'
  have hT := (List.cons.inj (List.append_cancel_left h)).2
  have hv := congrArg (List.take b) hT
  have hv' : List.ofFn v=List.ofFn v' := by
    have k (t : Fin b→I) (L : List I) : (List.ofFn t++L).take b=List.ofFn t := by
      have hb : b=(List.ofFn t).length := by simp
      nth_rw 1 [hb]
      rw [List.take_left]
    simpa only [k] using hv
  have hvv := off_long_root_ofFn_injective b hv'
  subst v'
  have hw := (List.cons.inj (List.append_cancel_left hT)).2
  change List.ofFn w=List.ofFn w' at hw
  have hww : w=w' := off_long_root_ofFn_injective c hw
  subst w'
  rfl

/-- This is the actual filtered free tape, not a newly modeled
independent query. Equal slots choose exactly one scalar label. -/
theorem off_long_root_positive_repeat_tape_factor
    {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (s : I)
    (a b c : ℕ) :
    let j := a+b+c+2
    (∑ t∈(univ.filter (fun t : Fin j→I =>t ⟨a,by omega⟩=t ⟨a+b+1,by omega⟩)),
      offLongRootEndpointWordWeight P j s s t) =
        offLongRootPositiveRepeatMass P s a b c := by
  intro j
  let R := (univ.filter (fun t : Fin j→I=>t ⟨a,by dsimp [j]; omega⟩=t ⟨a+b+1,by dsimp [j]; omega⟩))
  let S : Finset (OffLongRepeatBlocks I a b c) := univ
  have hRaw (t : Fin j→I) (ht : t∈R) : ∃ u : OffLongRepeatBlocks I a b c,
      List.ofFn t=offLongRepeatBlockList u := by
    have hs := off_long_root_positive_repeat_tape_slices j a b c rfl t (mem_filter.mp ht).2
    dsimp only at hs
    obtain ⟨hL,ha,hb,hc⟩ := hs
    refine ⟨(t ⟨a,by dsimp [j]; omega⟩,
      offLongRootEncodeList a _ ha,offLongRootEncodeList b _ hb,offLongRootEncodeList c _ hc),?_⟩
    simpa only [offLongRepeatBlockList,off_long_root_encode_list_exact] using hL
  have hSeg (u : OffLongRepeatBlocks I a b c) : ∃ t∈R,List.ofFn t=offLongRepeatBlockList u := by
    obtain ⟨t,ht,_⟩ := off_long_root_repeat_positive_encode a b c u.1 u.2.1 u.2.2.1 u.2.2.2 j rfl
    have h0 := (off_long_block_headvals u).1
    have h1 := (off_long_block_headvals u).2
    change List.ofFn t=offLongRepeatBlockList u at ht
    rw [←ht] at h0 h1
    have hb : a<j := by dsimp [j]; omega
    have hc : a+b+1<j := by dsimp [j]; omega
    have h0' : t ⟨a,hb⟩=u.1 := by simpa only [List.getElem?_ofFn,dite_eq_left hb,Option.some.injEq] using h0
    have h1' : t ⟨a+b+1,hc⟩=u.1 := by simpa only [List.getElem?_ofFn,dite_eq_left hc,Option.some.injEq] using h1
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,h0'.trans h1'.symm⟩,ht⟩
  let f (t) (ht : t∈R) := Classical.choose (hRaw t ht)
  let g (u : OffLongRepeatBlocks I a b c) (_ : u∈S) := Classical.choose (hSeg u)
  let W (u : OffLongRepeatBlocks I a b c) :=
    offLongRootEndpointWordWeight P a s u.1 u.2.1 *
      offLongRootEndpointWordWeight P b u.1 u.1 u.2.2.1 *
      offLongRootEndpointWordWeight P c u.1 s u.2.2.2
  calc
    _ = ∑ u∈S,W u := by
      refine Finset.sum_bij' f g (fun _ _=>mem_univ _) (fun u _=>(Classical.choose_spec (hSeg u)).1) ?_ ?_ ?_
      · intro t ht
        apply off_long_root_ofFn_injective j
        exact (Classical.choose_spec (hSeg (f t ht))).2.trans (Classical.choose_spec (hRaw t ht)).symm
      · intro u hu
        apply off_long_block_list_injective
        exact (Classical.choose_spec (hRaw (g u hu) (Classical.choose_spec (hSeg u)).1)).symm.trans
          (Classical.choose_spec (hSeg u)).2
      · intro t ht
        exact off_long_root_positive_repeat_read_weight P s _ a b c _ _ _ j t
          (Classical.choose_spec (hRaw t ht))
    _ = _ := by
      unfold W S offLongRootPositiveRepeatMass
      simp only [Fintype.sum_prod_type]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
