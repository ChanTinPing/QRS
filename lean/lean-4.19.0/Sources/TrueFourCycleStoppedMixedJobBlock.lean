module

public import TrueFourCycleStoppedMixedLocalOrder
@[expose] public section

/-! Cut out the part of a particular genuine job present in the
stopped mixed stream. Every birth already certified to come from
that source job is registered inside this common cut block, not a
separate per-birth horizon. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

theorem stopped_prefix_own_job_block
    (P : Presentation O C g os) (D : ℕ) {Js pre post : List (MixedJob O C V)}
    {J : MixedJob O C V} (hJs : Js = pre ++ J::post)
    {xs : List (Action C O)} (hPrefix : xs <+: mixedTrace P D Js)
    (hNotBefore : (mixedTrace P D pre).length ≤ xs.length) :
    ∃ block tail : List (Action C O),
      xs = mixedTrace P D pre ++ block ++ tail ∧
      block <+: mixedJobTrace P D J ∧
      ∀ {u v l r : List (Action C O)} {inv : Action C O},
        xs = u++inv::v → mixedJobTrace P D J = l++inv::r →
        u = mixedTrace P D pre ++ l →
        ∃ suf, block = l++inv::suf := by
  let A := mixedTrace P D pre
  let B := mixedJobTrace P D J
  let C := mixedTrace P D post
  have hMain : mixedTrace P D Js = A ++ (B ++ C) := by
    rw [hJs,mixedTrace_append]
    rfl
  have hA : A <+: xs := List.prefix_of_prefix_length_le
    ⟨B++C,hMain.symm⟩ hPrefix hNotBefore
  obtain ⟨rest,hRest⟩ := hA
  have hRestPrefix : rest <+: B++C := by
    have hh : A++rest <+: A++(B++C) := hMain ▸ hRest ▸ hPrefix
    exact (List.prefix_append_right_inj A).mp hh
  let block := B.take rest.length
  have hBlockPrefix : block <+: B := List.take_prefix _ _
  have hBlockRest : block <+: rest := List.prefix_of_prefix_length_le
    (hBlockPrefix.trans (List.prefix_append B C)) hRestPrefix (by simp [block])
  obtain ⟨tail,hTail⟩ := hBlockRest
  have hAll : xs = A++block++tail := by
    simpa only [List.append_assoc] using hRest.symm.trans (congrArg (fun R => A++R) hTail.symm)
  refine ⟨block,tail,hAll,hBlockPrefix,?_⟩
  intro u v l r a hu hB hl
  have hR : rest = l++a::v := by
    apply List.append_cancel_left (as := A)
    rw [hRest,hu,hl,List.append_assoc]
  have hOne : l++[a] <+: B :=
    ⟨r,by simpa only [List.append_assoc,List.singleton_append] using hB.symm⟩
  have hLen : (l++[a]).length ≤ block.length := by
    have he := hOne.length_le
    have hf := congrArg List.length hR
    simp only [block,List.length_take,List.length_append,List.length_cons,List.length_singleton,List.length_nil] at he hf ⊢
    omega
  obtain ⟨suf,hs⟩ := List.prefix_of_prefix_length_le hOne hBlockPrefix hLen
  exact ⟨suf,by simpa only [List.append_assoc,List.singleton_append] using hs.symm⟩

theorem stopped_registration_in_job_block
    (P : Presentation O C g os) {m : ℕ} (L : BirthLog m)
    {seen : Finset ℕ} {prior block l r : List (Action C O)}
    {c : C} {o : O} (hBlock : block = l++Action.invoke c o::r)
    (hFresh : (visit P c o).third ∉ advance P seen (prior++l))
    (i : Fin m) (b : Bool) (hLabel : (visit P c o).third = L.label i)
    (hPar : (visit P c o).pivot = L.parent i) :
    registeredDuringJob P L (advance P seen prior) block (bornResource L i b) := by
  rw [advance_append] at hFresh
  exact ⟨visit P c o,hBlock.symm ▸ fresh_actual_entry_mem_firstIntro P hFresh,
    i,b,rfl,hLabel,hPar⟩

end
end JSP960.TrueFourCycle
