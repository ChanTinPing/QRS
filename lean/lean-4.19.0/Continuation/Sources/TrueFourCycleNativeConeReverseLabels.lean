module

public import TrueFourCycleNativeMarkedCoreOwner
public import BookSingleSurvivalAllPairPool
public import Mathlib.Data.Fin.Rev
@[expose] public section

/-! Orient a cone at the actual first spoke without changing its physical
vertex set, core, or initial seed. No action history is reordered here. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.AllPairPool JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section

def reverseConeLabels {L : ℕ} (xs : Fin (L+1)↪ℕ) : Fin (L+1)↪ℕ :=
  (Fin.revPerm.toEmbedding).trans xs

@[simp] theorem reverse_cone_labels_apply {L : ℕ} (xs : Fin (L+1)↪ℕ) (i : Fin (L+1)) :
    reverseConeLabels xs i=xs i.rev := rfl

@[simp] theorem reverse_cone_vertices {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ) :
    conePathVertices v (reverseConeLabels xs)=conePathVertices v xs := by
  have hImg : ((Finset.univ : Finset (Fin (L+1))).image (reverseConeLabels xs)) =
      ((Finset.univ : Finset (Fin (L+1))).image xs) := by
    ext z
    simp only [Finset.mem_image,Finset.mem_univ,true_and,reverse_cone_labels_apply]
    exact ⟨fun ⟨i,hi⟩=>⟨i.rev,hi⟩,fun ⟨i,hi⟩=>⟨i.rev,by simpa using hi⟩⟩
  exact congrArg (fun Z : Finset ℕ => insert v Z) hImg

@[simp] theorem reverse_cone_spokes {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ) :
    conePathSpokes v (reverseConeLabels xs)=conePathSpokes v xs := by
  ext z
  simp only [conePathSpokes,Finset.mem_image,Finset.mem_univ,true_and,reverse_cone_labels_apply]
  exact ⟨fun ⟨i,hi⟩=>⟨i.rev,hi⟩,fun ⟨i,hi⟩=>⟨i.rev,by simpa using hi⟩⟩

@[simp] theorem reverse_cone_rims {L : ℕ} (xs : Fin (L+1)↪ℕ) :
    conePathRims (reverseConeLabels xs)=conePathRims xs := by
  ext z
  simp only [conePathRims,Finset.mem_image,Finset.mem_univ,true_and,
    reverse_cone_labels_apply,Fin.rev_castSucc,Fin.rev_succ]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.rev,(edge_comm _ _).symm.trans hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i.rev,by simpa [edge_comm] using hi⟩

@[simp] theorem reverse_cone_closure {L : ℕ} (xs : Fin (L+1)↪ℕ) :
    conePathClosure (reverseConeLabels xs)=conePathClosure xs := by
  simp [conePathClosure,edge_comm]

@[simp] theorem reverse_cone_core {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ) :
    conePathCore v (reverseConeLabels xs)=conePathCore v xs := by
  simp [conePathCore]

@[simp] theorem reverse_cone_seed {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ) :
    conePathSeed v (reverseConeLabels xs)=conePathSeed v xs := by
  ext z
  simp [conePathSeed,or_comm,or_left_comm]

theorem named_abstract_faces_from_indexed_cone {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (hV : ∀ i,v≠xs i) : ∃ τ : Fin L→Offer, ∀ j,faceVerts (τ j)={v,xs j.castSucc,xs j.succ} := by
  classical
  have hN (j : Fin L) : xs j.castSucc≠xs j.succ := by
    intro he
    have hn := congrArg Fin.val (xs.injective he)
    change j.val=j.val+1 at hn
    omega
  have hτ (j : Fin L) : ∃ Z : Offer,faceVerts Z={v,xs j.castSucc,xs j.succ} :=
    offer_exists_on_three _ _ _ (hV _) (hV _).symm (hN j).symm
  exact ⟨fun j=>Classical.choose (hτ j),fun j=>Classical.choose_spec (hτ j)⟩

theorem known_open_cell_orient_at_first_spoke
    {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (T : Offer) (full : List (Action C O))
    {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ) (hL : 3≤L) (hV : ∀ i,v≠xs i)
    (hT : faceVerts T={v,xs 0,xs (Fin.last L)}) (hSeed : faceEdges T=conePathSeed v xs)
    (hCore : within (conePathVertices v xs) g.toFinset=conePathCore v xs)
    (hKnown : conePathVertices v xs⊆advance P (faceVerts T) full)
    (hClean : extraSnapshot P (conePathCore v xs) (conePathVertices v xs) full=∅)
    (first : Edge) (hF : first=coneSpoke v xs 0∨first=coneSpoke v xs (Fin.last L)) :
    ∃ F : OwnedMarkedCore,F.support T=conePathVertices v xs ∧ F.owns T first P full := by
  classical
  rcases hF with hF|hF
  · refine ⟨.cone v L xs,rfl,⟨hL,hV,hT,hSeed,hCore,hF,named_abstract_faces_from_indexed_cone v xs hV⟩,hKnown,?_⟩
    change extraSnapshot P (within (conePathVertices v xs) g.toFinset) (conePathVertices v xs) full=∅
    rwa [hCore]
  · let ys := reverseConeLabels xs
    have hV' : ∀ i,v≠ys i := fun i=>hV i.rev
    have hT' : faceVerts T={v,ys 0,ys (Fin.last L)} := by
      rw [hT]
      ext z
      simp [ys,or_comm,or_left_comm]
    have hF' : first=coneSpoke v ys 0 := by simpa [ys,coneSpoke] using hF
    have hS : conePathVertices v ys=conePathVertices v xs := reverse_cone_vertices v xs
    have hC : within (conePathVertices v ys) g.toFinset=conePathCore v ys := by simpa [ys] using hCore
    refine ⟨.cone v L ys,hS,⟨hL,hV',hT',?_,hC,hF',named_abstract_faces_from_indexed_cone v ys hV'⟩,?_,?_⟩
    · simpa [ys] using hSeed
    · simpa [ys,OwnedMarkedCore.support] using hKnown
    · simpa [ys,OwnedMarkedCore.support,hCore] using hClean

end
end JSP960.TrueFourCycle
