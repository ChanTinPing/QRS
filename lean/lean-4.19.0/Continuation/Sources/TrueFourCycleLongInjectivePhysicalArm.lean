module

public import TrueFourCycleLongInjectivePhysicalSeam
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical
noncomputable section

/-- Full anchored link walk before forgetting the actual links. -/
def longInjectiveLinkWalk (G : Graph) : ℕ→List ℕ→Prop
  | _,[] => True
  | x,y::ys => edge x y∈G ∧ longInjectiveLinkWalk G y ys

/-- A physical parent, if present, contains the starting spoke and
has its third label outside the entire future vertex word. -/
def longInjectiveArmParent (u x : ℕ) (xs : List ℕ) (p : Option Offer) : Prop :=
  ∀ t,some t=p → ∃ z,z≠u ∧ z∉x::xs ∧ faceVerts t={u,x,z}

/-- Literal reading: do not merely match a word length. Each offer
and directed choice of child resource must match the named path. -/
def longInjectiveArmRead (u : ℕ) : ℕ→List ℕ→DegreeGateWord→Prop
  | _,[],[] => True
  | x,y::ys,(t,e)::W =>
      faceVerts t={u,x,y} ∧ e=edge u y ∧ longInjectiveArmRead u y ys W
  | _,_,_ => False

theorem longInjective_arm_read_length (u x : ℕ) (xs : List ℕ) (W : DegreeGateWord)
    (h : longInjectiveArmRead u x xs W) : W.length=xs.length := by
  induction xs generalizing x W with
  | nil => cases W <;> simp_all [longInjectiveArmRead]
  | cons y ys ih =>
    cases W with
    | nil => exact False.elim h
    | cons z W =>
      obtain ⟨t,e⟩ := z
      have hTail := ih y W h.2.2
      simp [hTail]

theorem longInjective_arm_read_injective (u x : ℕ) (xs : List ℕ) (W V : DegreeGateWord)
    (hW : longInjectiveArmRead u x xs W) (hV : longInjectiveArmRead u x xs V) :
    W=V := by
  induction xs generalizing x W V with
  | nil => cases W <;> cases V <;> simp_all [longInjectiveArmRead]
  | cons y ys ih =>
    cases W with
    | nil => exact False.elim hW
    | cons zw W =>
      cases V with
      | nil => exact False.elim hV
      | cons zv V =>
        obtain ⟨t,e⟩ := zw
        obtain ⟨s,f⟩ := zv
        have hT : t=s := offer_eq_of_verts_eq (hW.1.trans hV.1.symm)
        have hE : e=f := hW.2.1.trans hV.2.1.symm
        have hTail := ih y W V hW.2.2 hV.2.2
        cases hT
        cases hE
        cases hTail
        rfl

/-- The full positive route is physically admissible. At the first
step the specified parent is excluded by its outside third label.
After a step the former endpoint does not appear in the remaining
path (Nodup), so the same parent invariant propagates. -/
theorem longInjective_physical_arm_exists_unique
    (n : ℕ) (G : Graph) (u : ℕ) (hu : u<n) (x : ℕ) (xs : List ℕ) (p : Option Offer)
    (hV : ∀ y∈x::xs,y<n ∧ y≠u ∧ edge u y∈G)
    (hN : (x::xs).Nodup)
    (hWalk : longInjectiveLinkWalk G x xs) (hPar : longInjectiveArmParent u x xs p) :
    ∃! W : DegreeGateWord, longInjectiveArmRead u x xs W ∧
      degreeGateAllowedWord (liveProposals (physicalCompleteOffers n) G) (edge u x) p W := by
  induction xs generalizing x p with
  | nil =>
    refine ⟨[],⟨trivial,trivial⟩,fun W hW=>?_⟩
    exact longInjective_arm_read_injective u x [] W [] hW.1 trivial
  | cons y ys ih =>
    have hx := hV x (by simp)
    have hy := hV y (by simp)
    obtain ⟨hxN,hTailN⟩ := List.nodup_cons.mp hN
    have hxy : x≠y := fun h=>hxN (by simp [h])
    obtain ⟨t,⟨ht,hVert⟩,_⟩ :=
      (longInjective_physical_seam_iff n G u x y hu hx.1 hy.1 hx.2.1.symm hy.2.1.symm
        hxy hx.2.2 hy.2.2).mp hWalk.1
    have hParT : some t≠p := by
      intro h
      obtain ⟨z,hzu,hzOld,hzVert⟩ := hPar t h
      have hz : z∈faceVerts t := by rw [hzVert];simp
      rw [hVert] at hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with h|h|h
      · exact hzu h
      · exact hzOld (by simp [h])
      · exact hzOld (by simp [h])
    have hNew : longInjectiveArmParent u y ys (some t) := by
      intro t' ht'
      have htEq : t'=t := Option.some.inj ht'
      subst t'
      refine ⟨x,hx.2.1,hxN,?_⟩
      rw [hVert]
      ext z
      simp [or_comm,or_left_comm,or_assoc]
    obtain ⟨W,⟨hRead,hAllowed⟩,_⟩ := ih y (some t)
      (fun z hz=>hV z (List.mem_cons_of_mem x hz)) hTailN hWalk.2 hNew
    have ⟨hFirst,hChild⟩ :=
      longInjective_physical_seam_step n G u x y t p hx.2.1.symm hy.2.1.symm hxy
        ht hVert hParT
    have hRaw : degreeGateAllowedWord (liveProposals (physicalCompleteOffers n) G)
        (edge u x) p ((t,edge u y)::W) := by
      obtain ⟨hT,hp,he⟩ := Finset.mem_filter.mp hFirst
      obtain ⟨hNe,hE⟩ := Finset.mem_erase.mp hChild
      exact ⟨hT,hp,he,List.mem_toFinset.mp hE,hNe,hAllowed⟩
    have hWord : longInjectiveArmRead u x (y::ys) ((t,edge u y)::W) :=
      ⟨hVert,rfl,hRead⟩
    refine ⟨(t,edge u y)::W,⟨hWord,hRaw⟩,fun V hV'=>?_⟩
    exact longInjective_arm_read_injective u x (y::ys) V _ hV'.1 hWord

/-- The two arms use one common protected old support. Equality of an
endpoint with a protected root is allowed only for its specified start;
no newly traversed label from either arm enters the old support. -/
def longInjectiveProtectedArms (old : Finset ℕ) (as bs : List ℕ) : Prop :=
  as.Nodup ∧ bs.Nodup ∧
    (∀ x∈as,x∉old) ∧ (∀ x∈bs,x∉old) ∧ List.Disjoint as bs

theorem longInjective_protected_concat (old : Finset ℕ) (as bs : List ℕ)
    (h : longInjectiveProtectedArms old as bs) :
    (as++bs).Nodup ∧ ∀ x∈as++bs,x∉old := by
  refine ⟨List.nodup_append.mpr ⟨h.1,h.2.1,h.2.2.2.2⟩,?_⟩
  intro x hx
  exact (List.mem_append.mp hx).elim (h.2.2.1 x) (h.2.2.2.1 x)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
