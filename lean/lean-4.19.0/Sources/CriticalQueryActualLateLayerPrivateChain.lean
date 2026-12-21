module

public import CriticalQueryActualLateLayerBirthSeam
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section

theorem literal_clean_cut_private_chain {W : ℕ} (cap : ℕ)
    (old new : List (IntegerAction W)) (hGood : ordinalCountListGood cap (new++old))
    (hOld : ordinalCountListGood cap old) (hNon : ∀ a∈new,a≠none)
    (hReady : (layerOrdinalFromCounts old).queue.next=[])
    (x m : ℕ) (hx : x∈(ordinalFromCounts (new++old)).queue)
    (hm : frozenBirthOrdinalDepth (new++old) x=(layerOrdinalFromCounts old).queue.generation+m) :
    let F := ordinalFromCounts (new++old)
    let k := (ordinalFromCounts old).known
    let g := (layerOrdinalFromCounts old).queue.generation
    let f := frozenBirthOrdinalDepth (new++old)
    ∃ A : OrdinalAncestryChain F m,A.vertex (Fin.last m)=x ∧ A.vertex 0<k ∧
      (∀ j : Fin m,k≤A.vertex j.succ) ∧
      (∀ j : Fin (m+1),A.vertex j<F.known ∧ f (A.vertex j)=g+j.val) := by
  let F := ordinalFromCounts (new++old)
  let k := (ordinalFromCounts old).known
  let g := (layerOrdinalFromCounts old).queue.generation
  let f := frozenBirthOrdinalDepth (new++old)
  have hC := (frozen_birth_depth_correct cap (new++old) hGood).1
  have hxL : x<F.known := (ordinal_from_counts_invariant (new++old)).1 x hx
  have hm' : m≤f x := by change f x=g+m at hm; omega
  obtain ⟨A,hA,hDepth⟩:=ordinal_ancestral_chain_at_depth F f hC m x hxL hm'
  have hD (j : Fin (m+1)) : A.vertex j<F.known ∧ f (A.vertex j)=g+j.val := by
    obtain ⟨hh,he⟩:=hDepth j
    change f x=g+m at hm
    rw [hm,Nat.add_sub_cancel] at he
    exact ⟨hh,he⟩
  have hNew := (literal_clean_cut_depth_lower_for_new cap old new hGood hNon).2
  have hX : A.vertex 0<k := by
    by_contra hn
    have hh := hNew (A.vertex 0) (le_of_not_gt hn) (hD 0).1
    change g+1≤f (A.vertex 0) at hh
    have he : f (A.vertex 0)=g := by simpa only [Fin.val_zero,Nat.add_zero] using (hD 0).2
    omega
  let j := ordinalChainProgress A k
  have hj0 : j=0 := by
    have hj := ordinal_chain_progress_le A k
    change j≤m at hj
    by_cases hJ : j=m
    · have hP : ordinalChainPosition A k=Fin.last m := Fin.ext hJ
      have hBorn := ordinal_chain_position_born A k hX
      rw [hP,hA] at hBorn
      have hOldV := (literal_clean_cut_parent_provenance cap old new hGood hNon).2.1 x hx hBorn
      have hOldD := literal_clean_cut_old_active_depth cap old new hGood hOld hNon hReady x hOldV
      change f x=g at hOldD
      change f x=g+m at hm
      omega
    · let p : Fin m := ⟨j,by omega⟩
      have hP : ordinalChainPosition A k=p.castSucc := Fin.ext rfl
      have hBorn := ordinal_chain_position_born A k hX
      rw [hP] at hBorn
      have hNP : k≤A.vertex p.succ := by
        apply le_of_not_gt
        intro hh
        have hlt := (ordinal_chain_tail_born_iff A k p).mp hh
        change j<j at hlt
        omega
      have hParent := A.parent p
      have hAnc := (literal_clean_cut_parent_provenance cap old new hGood hNon).2.2
        (A.vertex p.succ) (A.vertex p.castSucc) hNP (hD p.succ).1 hParent hBorn
      have hAncD := literal_clean_cut_old_active_depth cap old new hGood hOld hNon hReady (A.vertex p.castSucc) hAnc
      have hPD := (hD p.castSucc).2
      change f (A.vertex p.castSucc)=g at hAncD
      change f (A.vertex p.castSucc)=g+j at hPD
      omega
  refine ⟨A,hA,hX,?_,hD⟩
  intro p
  apply le_of_not_gt
  intro hp
  have hh := (ordinal_chain_tail_born_iff A k p).mp hp
  change p.val<j at hh
  omega

#print axioms literal_clean_cut_private_chain
end
end JSP960.CriticalQuery.FixedSample
