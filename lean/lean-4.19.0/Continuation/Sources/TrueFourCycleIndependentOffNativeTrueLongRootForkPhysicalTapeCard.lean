module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkPhysicalTapeNodup
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem off_long_root_layout_indices
    (N a b : ℕ) (G : Graph) (q : OffLongRootWheel N a b)
    (x s y z : ℕ) (A B : List ℕ) (hg : offLongRootLiveLayout N a b G q x s y z A B) :
    offLongRootOrientedPair N a b q=(x,s) := by
  apply Prod.ext
  · have h := congrArg (fun L : List ℕ=>L[0]?) hg.1
    simpa [offLongRootOrientedPair] using h
  · have h := congrArg (fun L : List ℕ=>L[a+1]?) hg.1
    have hTail : a<(s::A).reverse.length := by simp [hg.2.1]
    have hS : (s::A).reverse[a]?=some s := by
      rw [List.reverse_cons,List.getElem?_append_right (by simp [hg.2.1])]
      simp [hg.2.1]
    have hi : a+1 < 1+a+b+1 := by omega
    change (List.ofFn (fun i => (q i).val))[a+1]? =
      (x::offShortRootForkRim s A B)[a+1]? at h
    rw [List.getElem?_ofFn,dif_pos hi,List.getElem?_cons_succ,offShortRootForkRim,
      List.getElem?_append_left hTail,hS] at h
    exact Option.some.inj h

private def OffLongRootWheelTapeMatch
    (N a b : ℕ) (G : Graph) (x : GraphVertex G) (s : effectivePhysicalSpoke G x)
    (q : OffLongRootWheel N a b) (w : Fin (a+b)→effectivePhysicalSpoke G x) : Prop :=
  ∃ A B y z, offLongRootLiveLayout N a b G q x.val (offLongRootSpokeName s) y z A B ∧
    List.ofFn (fun i=>offLongRootSpokeName (w i))=A++B.reverse

/-- Exact count on the actual spectral carrier, preserving the
physical root orientation and both ordered arm lengths. -/
theorem off_long_root_physical_wheel_tape_card
    (N a b : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (x : GraphVertex G) (s : effectivePhysicalSpoke G x) (hMin : 2≤a+b) :
    (offLongRootOrientedFibre N a b G x.val (offLongRootSpokeName s)).card =
      (offLongRootEndpointHostBank G x (a+b) s).card := by
  let R := offLongRootOrientedFibre N a b G x.val (offLongRootSpokeName s)
  let S := offLongRootEndpointHostBank G x (a+b) s
  let p : effectivePhysicalSpoke G x → ℕ := offLongRootSpokeName
  let M := OffLongRootWheelTapeMatch N a b G x s
  have hF (q) (hq : q∈R) : ∃ w∈S,M q w := by
    obtain ⟨U,hU,hND,hStar,hClosed,A,B,y,z,hGeom,hEq⟩ :=
      off_long_root_physical_wheel_reads_closed N a b G x.val (p s) q hq
    obtain ⟨w,hw,hRead⟩ := off_long_root_host_word_tape_encode N G hG x s (a+b) U hU
      (List.nodup_cons.mp hND).2 hStar hClosed
    exact ⟨w,hw,A,B,y,z,hGeom,hRead.trans hEq⟩
  have hG' (w) (hw : w∈S) : ∃ q∈R,M q w := by
    let U := List.ofFn (fun i=>p (w i))
    have hU : U.length=a+b := by simp [U]
    obtain ⟨hInj,hW⟩ := (mem_filter.mp hw).2
    have hP := off_long_root_spoke_name_injective N G hG x
    have hN : (p s::U).Nodup := by
      have hi : Function.Injective (fun i=>p (Fin.cons (α := fun _ : Fin (a+b+1) => effectivePhysicalSpoke G x) s w i)) := hP.comp hInj
      have H := (off_long_root_ofFn_nodup_iff (a+b+1) _).mpr hi
      simpa only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,U] using H
    have hx : x.val∉p s::U := by
      intro h
      have hN (v : effectivePhysicalSpoke G x) : p v≠x.val :=
        (star_edge_offEndpoint x.val v.1.val
          (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp v.1.2))).1 v.2).2
      rcases List.mem_cons.mp h with hs|hu
      · exact hN s hs.symm
      · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hu
        exact hN (w i) hi
    have hStar : (p s::U).toFinset.image (edge x.val)⊆G.toFinset := by
      have hGo (v : effectivePhysicalSpoke G x) : edge x.val (p v)∈G.toFinset := by
        change edge x.val (offEndpoint x.val v.1.val)∈G.toFinset
        rw [(star_edge_offEndpoint x.val v.1.val
          (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp v.1.2))).1 v.2).1]
        exact v.1.2
      intro e he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with rfl|hy'
      · exact hGo s
      · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hy'
        rw [←hi]
        exact hGo (w i)
    have hClosed := (off_long_root_endpoint_host_live_iff G x (a+b) s w).mp hW
    obtain ⟨q,A,B,y,z,hq,hGeom,hEq⟩ := off_long_root_closed_word_live_encode N a b x.val (p s)
      G hG hMin U hU (List.nodup_cons.mpr ⟨hx,hN⟩) hStar hClosed
    have hRead : U=A++B.reverse := by
      unfold offLongRootClosedWord at hEq
      have h : (A++B.reverse)++[p s]=U++[p s] := by
        simpa only [List.append_assoc] using (List.cons.inj hEq).2
      exact (List.append_cancel_right h).symm
    exact ⟨q,mem_filter.mpr ⟨hq,off_long_root_layout_indices N a b G q _ _ _ _ _ _ hGeom⟩,
      A,B,y,z,hGeom,hRead⟩
  have hUniqTape {q w w'} (h : M q w) (h' : M q w') : w=w' := by
    obtain ⟨A,B,y,z,hg,hW⟩ := h
    obtain ⟨A',B',y',z',hg',hW'⟩ := h'
    have hEq := (List.cons.inj (hg.1.symm.trans hg'.1)).2
    obtain ⟨_,rfl,rfl⟩ := off_short_true_root_fork_rim_injective (p s) (p s) A B A' B'
      (hg.2.1.trans hg'.2.1.symm) hEq
    have hw := off_long_root_ofFn_injective (a+b) (hW.trans hW'.symm)
    funext i
    exact off_long_root_spoke_name_injective N G hG x (congrFun hw i)
  have hUniqWheel {q q' w} (h : M q w) (h' : M q' w) : q=q' := by
    obtain ⟨A,B,y,z,hg,hW⟩ := h
    obtain ⟨A',B',y',z',hg',hW'⟩ := h'
    have hEq : offLongRootClosedWord (p s) A B=offLongRootClosedWord (p s) A' B' := by
      unfold offLongRootClosedWord
      simp only [←List.append_assoc,←hW,←hW']
    obtain ⟨rfl,rfl⟩ := off_long_root_closed_word_injective (p s) A B A' B'
      (hg.2.1.trans hg'.2.1.symm) hEq
    have hh := off_long_root_ofFn_injective _ (hg.1.trans hg'.1.symm)
    funext i
    exact Fin.ext (congrFun hh i)
  let f (q) (hq : q∈R) := Classical.choose (hF q hq)
  let g (w) (hw : w∈S) := Classical.choose (hG' w hw)
  have hf (q) (hq : q∈R) := Classical.choose_spec (hF q hq)
  have hg (w) (hw : w∈S) := Classical.choose_spec (hG' w hw)
  exact Finset.card_bij' f g (fun q hq=>(hf q hq).1) (fun w hw=>(hg w hw).1)
    (fun q hq=>hUniqWheel (hg (f q hq) (hf q hq).1).2 (hf q hq).2)
    (fun w hw=>hUniqTape (hf (g w hw) (hg w hw).1).2 (hg w hw).2)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
