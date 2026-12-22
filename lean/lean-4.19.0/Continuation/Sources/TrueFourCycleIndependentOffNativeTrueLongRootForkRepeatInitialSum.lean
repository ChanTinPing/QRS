module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkRepeatTapeSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

private abbrev OffLongInitialBlocks (I : Type*) (a b : ℕ) := (Fin a→I)×(Fin b→I)

private def offLongInitialList {I : Type*} {a b : ℕ} (s : I) (u : OffLongInitialBlocks I a b) : List I :=
  List.ofFn u.1 ++ s::List.ofFn u.2

private theorem off_long_initial_list_injective {I : Type*} {a b : ℕ} (s : I) :
    Function.Injective (@offLongInitialList I a b s) := by
  rintro ⟨u,v⟩ ⟨u',v'⟩ h
  have hU := congrArg (List.take a) h
  have k (t : Fin a→I) (L : List I) : (List.ofFn t++L).take a=List.ofFn t := by
    nth_rw 1 [show a=(List.ofFn t).length by simp]
    rw [List.take_left]
  unfold offLongInitialList at h hU
  have hu : u=u' := off_long_root_ofFn_injective a (by simpa only [k] using hU)
  subst u'
  have hv : v=v' := off_long_root_ofFn_injective b (List.cons.inj (List.append_cancel_left h)).2
  subst v'
  rfl

theorem off_long_root_initial_repeat_tape_factor
    {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (s : I)
    (a b : ℕ) :
    let j := a+b+1
    (∑ t∈(univ.filter (fun t : Fin j→I=>t ⟨a,by omega⟩=s)),
      offLongRootEndpointWordWeight P j s s t) = offLongRootInitialRepeatMass P s a b := by
  intro j
  have ha : a<j := by dsimp [j]; omega
  let R := (univ.filter (fun t : Fin j→I=>t ⟨a,ha⟩=s))
  let S : Finset (OffLongInitialBlocks I a b) := univ
  have hRaw (t : Fin j→I) (ht : t∈R) : ∃ u : OffLongInitialBlocks I a b,
      List.ofFn t=offLongInitialList s u := by
    let L := List.ofFn t
    have hs : t ⟨a,ha⟩=s := (mem_filter.mp ht).2
    have hL : L[a]?=some s := by simpa only [L,List.getElem?_ofFn,dite_eq_left ha] using congrArg some hs
    have h₁ : (L.take a).length=a := by simp [L]; omega
    have h₂ : (L.drop (a+1)).length=b := by simp [L,j]
    refine ⟨(offLongRootEncodeList a _ h₁,offLongRootEncodeList b _ h₂),?_⟩
    simpa only [offLongInitialList,off_long_root_encode_list_exact] using off_long_root_split_one_position L a s hL
  have hSeg (u : OffLongInitialBlocks I a b) : ∃ t∈R,List.ofFn t=offLongInitialList s u := by
    obtain ⟨t,ht,_⟩ := off_long_root_repeat_initial_encode a b s u.1 u.2 j rfl
    have hs : (List.ofFn t)[a]?=some s := by
      rw [ht,List.getElem?_append_right (by simp)]
      simp
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,by simpa only [List.getElem?_ofFn,dite_eq_left ha,Option.some.injEq] using hs⟩,ht⟩
  let f (t) (ht : t∈R) := Classical.choose (hRaw t ht)
  let g (u : OffLongInitialBlocks I a b) (_ : u∈S) := Classical.choose (hSeg u)
  let W (u : OffLongInitialBlocks I a b) :=
    offLongRootEndpointWordWeight P a s s u.1 * offLongRootEndpointWordWeight P b s s u.2
  calc
    _ = ∑ u∈S,W u := by
      refine Finset.sum_bij' f g (fun _ _=>mem_univ _) (fun u _=>(Classical.choose_spec (hSeg u)).1) ?_ ?_ ?_
      · intro t ht
        apply off_long_root_ofFn_injective j
        exact (Classical.choose_spec (hSeg (f t ht))).2.trans (Classical.choose_spec (hRaw t ht)).symm
      · intro u hu
        apply off_long_initial_list_injective s
        exact (Classical.choose_spec (hRaw (g u hu) (Classical.choose_spec (hSeg u)).1)).symm.trans
          (Classical.choose_spec (hSeg u)).2
      · intro t ht
        exact off_long_root_initial_repeat_read_weight P s a b _ _ j t
          (Classical.choose_spec (hRaw t ht))
    _ = _ := by unfold W S offLongRootInitialRepeatMass; simp only [Fintype.sum_prod_type]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
