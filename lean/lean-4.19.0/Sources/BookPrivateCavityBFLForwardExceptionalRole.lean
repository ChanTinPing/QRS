module

public import BookPrivateCavityBFLForwardSideRoleFiber
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

noncomputable def sideRoleChooseRoot {N : ℕ} (s : LadderState) (σ : ℕ→ℕ)
    (f : Fin (s.last+1)→Fin N) (i : ℕ) : Fin N := by
  classical
  exact if h : ∃ j : Fin (s.last+1),σ j.val=i then f (Classical.choose h) else f 0

theorem sideRoleChooseRoot_spec {N : ℕ} (s : LadderState) (σ : ℕ→ℕ)
    (hIn : Set.InjOn σ ↑(Finset.range (s.last+1))) (f : Fin (s.last+1)→Fin N)
    (i : Fin (s.last+1)) :
    sideRoleChooseRoot s σ f (σ i.val)=f i := by
  classical
  unfold sideRoleChooseRoot
  let h : ∃ j : Fin (s.last+1),σ j.val=σ i.val := ⟨i,rfl⟩
  rw [dite_eq_left h]
  congr 1
  apply Fin.ext
  exact hIn (Finset.mem_range.mpr (Classical.choose h).isLt)
    (Finset.mem_range.mpr i.isLt) (Classical.choose_spec h)

theorem sideRoleChooseRoot_injective {N : ℕ} (s : LadderState) (σ : ℕ→ℕ)
    (hIn : Set.InjOn σ ↑(Finset.range (s.last+1))) (f : Fin (s.last+1)→Fin N)
    (hf : Function.Injective f) :
    Set.InjOn (sideRoleChooseRoot s σ f) ↑((Finset.range (s.last+1)).image σ) := by
  intro i hi j hj he
  obtain ⟨i',hi',rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨j',hj',rfl⟩ := Finset.mem_image.mp hj
  have h1 := sideRoleChooseRoot_spec s σ hIn f ⟨i',Finset.mem_range.mp hi'⟩
  have h2 := sideRoleChooseRoot_spec s σ hIn f ⟨j',Finset.mem_range.mp hj'⟩
  change sideRoleChooseRoot s σ f (σ i')=f ⟨i',_⟩ at h1
  change sideRoleChooseRoot s σ f (σ j')=f ⟨j',_⟩ at h2
  have hEq := congrArg Fin.val (hf (h1.symm.trans (he.trans h2)))
  exact congrArg σ hEq

set_option maxHeartbeats 1700000 in
/-- BFL §5.1 exceptional side role, with proxy constructed by appending
two single-edge escapes to the absolute old prefix. Its newest path
edge maps to (y,z), while the physical tower chart supplies the live fibre. -/
theorem exceptional_side_role_numerator_exact {N : ℕ} (s t u : LadderState) (k : ℕ)
    (w : List LadderLetter) (hs : LadderGood s)
    (h : ladderRun s (.escape :: .one :: .one :: .one :: List.replicate k .zero)=some t)
    (hw : ladderRun t w=some u)
    (a b : Fin N) (T : Finset Offer) (g : Graph) :
    let P := exceptionalRoleProxy s;
    let ht := (ladderRun_good_count _ _ _ hs h).1;
    let hu := (ladderRun_good_count _ _ _ ht hw).1;
    let I := exceptionalRoleRoots s.last k;
    let f := exceptionalRoleTargetLabel s.last k;
    bflRoleNumerator u hu.1 N a b T g (s.last+2,s.last+k+4) =
      ∑ e∈ladderLiveRoster P (exceptionalRoleProxy_good s hs).1 N a b g,
        ((trackingWedges T g (canonicalEdge (bflVertex P e (s.last+1))
          (bflVertex P e (s.last+2)))).card:ℝ) *
        ((fullSideLadderRoster u hu I (sideRoleChooseRoot P f e) g).card:ℝ) := by
  dsimp only
  let P := exceptionalRoleProxy s
  let f := exceptionalRoleTargetLabel s.last k
  let I := exceptionalRoleRoots s.last k
  have hP : LadderGood P := exceptionalRoleProxy_good s hs
  have hpL : P.last=s.last+2 := rfl
  have ht := (ladderRun_good_count _ _ _ hs h).1
  have hu := (ladderRun_good_count _ _ _ ht hw).1
  have hLt := (ladderRun_good_count _ _ _ hs h).2.1
  simp only [List.length_cons,List.length_replicate] at hLt
  have hLu := (ladderRun_good_count _ _ _ ht hw).2.1
  have hMap : ∀ i≤P.last,f i≤u.last := by
    intro i _
    unfold f exceptionalRoleTargetLabel
    split <;> (try split) <;> omega
  have hG := exceptional_role_target_label_injective s.last k
  change Set.InjOn f ↑(Finset.range (s.last+3)) at hG
  have hIn : Set.InjOn f ↑(Finset.range (P.last+1)) := by
    rw [hpL]; exact hG
  have h0 : f 0=0 := by simp [f,exceptionalRoleTargetLabel]
  have h1 : f 1=1 := by simp [f,exceptionalRoleTargetLabel,hs.1]
  have hI : (Finset.range (P.last+1)).image f=I := by
    rw [hpL]; exact exceptional_role_target_label_image s.last k
  have hEdge : P.edges.image (fun e => (f e.1,f e.2)) =
      u.edges.filter (fun e => e.1∈I ∧ e.2∈I) :=
    (exceptionalRoleProxy_edge_map s hs k).trans
      (exceptional_role_root_edges_whole_suffix s t u k w hs h hw).symm
  have hE : (s.last+1,s.last+2)∈P.edges := by
    change (s.last+1,s.last+2)∈insert (s.last+1,s.last+2) (insert (s.last,s.last+1) s.edges)
    exact Finset.mem_insert_self .. 
  have H := side_role_weighted_fiber_exact P u hP hu f hMap hIn h0 h1 I hI hEdge a b T g
    (sideRoleChooseRoot P f) (sideRoleChooseRoot_spec P f hIn) (s.last+1,s.last+2) hE
  have hf1 : f (s.last+1)=s.last+2 := by
    dsimp [f]
    rw [exceptionalRoleTargetLabel,ite_eq_right (by omega),ite_eq_left rfl]
  have hf2 : f (s.last+2)=s.last+k+4 := by
    dsimp [f]
    rw [exceptionalRoleTargetLabel,ite_eq_right (by omega),ite_eq_right (by omega)]
  rwa [hf1,hf2] at H

end JSP960.BookPrivateCavity

