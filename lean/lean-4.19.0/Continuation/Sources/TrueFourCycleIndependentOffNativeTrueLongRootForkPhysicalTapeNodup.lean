module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkPhysicalTapeLive
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_long_root_ofFn_nodup_iff {I : Type*} (j : ℕ) (t : Fin j→I) :
    (List.ofFn t).Nodup ↔ Function.Injective t := by
  induction j with
  | zero =>
    constructor
    · intro _ a
      exact Fin.elim0 a
    · intro _; simp
  | succ j ih =>
    rw [List.ofFn_succ,List.nodup_cons,ih]
    constructor
    · rintro ⟨hHead,hTail⟩ a b hab
      revert hab
      refine Fin.cases ?_ (fun a'=>?_) a
      · refine Fin.cases ?_ (fun b'=>?_) b
        · intro _; rfl
        · intro he
          exact False.elim (hHead (List.mem_ofFn.mpr ⟨b',he.symm⟩))
      · refine Fin.cases ?_ (fun b'=>?_) b
        · intro he
          exact False.elim (hHead (List.mem_ofFn.mpr ⟨a',he⟩))
        · intro he
          exact congrArg Fin.succ (hTail he)
    · intro h
      constructor
      · intro he
        obtain ⟨i,hi⟩ := List.mem_ofFn.mp he
        have hz : i.succ=0 := h hi
        exact Fin.succ_ne_zero i hz
      · intro a b hab
        exact Fin.succ_inj.mp (h hab)

/-- Encode a hand-written physical path using the actual live spokes;
the value is not rounded to an ambient vertex or an artificial label. -/
theorem off_long_root_host_word_tape_encode
    (N : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (x : GraphVertex G) (s : effectivePhysicalSpoke G x)
    (j : ℕ) (U : List ℕ) (hU : U.length=j)
    (hND : (offLongRootSpokeName s::U).Nodup)
    (hStar : (offLongRootSpokeName s::U).toFinset.image (edge x.val)⊆G.toFinset)
    (hClosed : offShortAliasRimPathEdges (offLongRootSpokeName s::(U++[offLongRootSpokeName s]))⊆G.toFinset) :
    ∃ w∈offLongRootEndpointHostBank G x j s,
      List.ofFn (fun i=>offLongRootSpokeName (w i))=U := by
  let Y := offLongRootEncodeList j U hU
  have hY : List.ofFn Y=U := off_long_root_encode_list_exact U j hU
  have hLive (i : Fin j) : edge x.val (Y i)∈G.toFinset := by
    apply hStar
    apply mem_image_of_mem
    apply List.mem_toFinset.mpr
    apply List.mem_cons_of_mem
    rw [←hY]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  let w (i : Fin j) : effectivePhysicalSpoke G x :=
    ⟨⟨edge x.val (Y i),hLive i⟩,spoke_endpoint x.val (Y i)⟩
  have hRead (i : Fin j) : offLongRootSpokeName (w i)=Y i := by
    apply off_long_root_neighbor_endpoint
    intro he
    have hOrder := (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp (hLive i)))).1
    simp [edge,he] at hOrder
  have hW : List.ofFn (fun i=>offLongRootSpokeName (w i))=U := by simpa only [hRead] using hY
  have hPaintInj : Function.Injective (fun i=>offLongRootSpokeName (Fin.cons (α := fun _ : Fin (j+1) => effectivePhysicalSpoke G x) s w i)) := by
    apply (off_long_root_ofFn_nodup_iff (j+1) _).mp
    rw [List.ofFn_succ]
    simpa only [Fin.cons_zero,Fin.cons_succ,hW] using hND
  have hInj : Function.Injective (Fin.cons (α := fun _ : Fin (j+1) => effectivePhysicalSpoke G x) s w) := by
    intro a b he
    exact hPaintInj (congrArg offLongRootSpokeName he)
  have hLiveW := (off_long_root_endpoint_host_live_iff G x j s w).mpr (by rwa [hW])
  exact ⟨w,mem_filter.mpr ⟨mem_univ _,hInj,hLiveW⟩,hW⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
