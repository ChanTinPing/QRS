module

public import TrueFourCycleNativeInitialFreshPrice
@[expose] public section

/-! A shared routed private pivot has one shared attachment
resource, not just a matching physical triangle. From opposite
ends of a named link, that resource determines complementary
progress along the link. The only possible overlap is one rim
gate. This argument needs no inducedness assumption. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open Set
noncomputable section
variable {L : ℕ}

def coneForwardReach (v : ℕ) (xs : Fin (L+1)↪ℕ) (m : Fin (L+1)) : Finset Edge :=
  {coneSpoke v xs m} ∪ ((Finset.univ : Finset (Fin L)).filter (fun j=>j.val+1=m.val)).image (coneRim xs)

def coneBackwardReach (v : ℕ) (xs : Fin (L+1)↪ℕ) (m : Fin (L+1)) : Finset Edge :=
  {coneSpoke v xs m} ∪ ((Finset.univ : Finset (Fin L)).filter (fun j=>j.val=m.val)).image (coneRim xs)

theorem opposite_named_frontiers_meet_at_same_spoke_or_rim
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠xs i)
    (p q : Fin (L+1)) {e : Edge}
    (hp : e∈coneForwardReach v xs p) (hq : e∈coneBackwardReach v xs q) :
    (p.val=q.val ∧ e=coneSpoke v xs p) ∨
      (∃ j : Fin L,p.val=j.val+1 ∧ q.val=j.val ∧ e=coneRim xs j) := by
  classical
  rcases Finset.mem_union.mp hp with hp|hp <;> rcases Finset.mem_union.mp hq with hq|hq
  · have hp' := Finset.mem_singleton.mp hp
    have hq' := Finset.mem_singleton.mp hq
    exact .inl ⟨congrArg Fin.val (coneSpoke_injective v xs hv (hp'.symm.trans hq')),hp'⟩
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hq
    exact (coneSpoke_ne_coneRim v xs hv p j ((Finset.mem_singleton.mp hp).symm.trans hj.symm)).elim
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hp
    exact (coneSpoke_ne_coneRim v xs hv q i ((Finset.mem_singleton.mp hq).symm.trans hi.symm)).elim
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hp
    obtain ⟨j,hj,he'⟩ := Finset.mem_image.mp hq
    have h := coneRim_injective xs (he.trans he'.symm)
    subst j
    exact .inr ⟨i,(Finset.mem_filter.mp hi).2.symm,(Finset.mem_filter.mp hj).2.symm,he.symm⟩

theorem opposite_shared_private_tags_cover_every_named_gate
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠xs i)
    (p q : Fin (L+1)) {e : Edge}
    (hp : e∈coneForwardReach v xs p) (hq : e∈coneBackwardReach v xs q) :
    (∀ j : Fin L,j.val < p.val ∨ q.val≤j.val) ∧
      ((Finset.univ.filter (fun j : Fin L=>q.val≤j.val ∧ j.val < p.val)).card≤1) := by
  classical
  have h := opposite_named_frontiers_meet_at_same_spoke_or_rim v xs hv p q hp hq
  have hLen : q.val≤p.val ∧ p.val≤q.val+1 := by
    rcases h with ⟨h,_⟩|⟨_,h,h',_⟩ <;> omega
  constructor
  · intro j
    omega
  · apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    exact Fin.ext (by omega)

end
end JSP960.TrueFourCycle

