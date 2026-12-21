module

public import TrueFourCycleActualZeroBrace
@[expose] public section

/-! Count the *whole* preplanted path, before the actual diagnostic.
The tested seed triangle is closed and disabled. A new diagnostic
edge ending at a far path vertex costs one edge, not a second birth
or a new choice of a core suffix label. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival
noncomputable section

def conePathSpokes {L : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ) : Finset Edge :=
  Finset.univ.image (fun i => edge v (xs i))

def conePathRims {L : ℕ} (xs : Fin (L+1) ↪ ℕ) : Finset Edge :=
  Finset.univ.image (fun i : Fin L => edge (xs i.castSucc) (xs i.succ))

def conePathClosure {L : ℕ} (xs : Fin (L+1) ↪ ℕ) : Edge :=
  edge (xs 0) (xs (Fin.last L))

def conePathCore {L : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ) : Finset Edge :=
  insert (conePathClosure xs) (conePathSpokes v xs ∪ conePathRims xs)

def conePathSeed {L : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ) : Finset Edge :=
  {conePathClosure xs,edge v (xs 0),edge v (xs (Fin.last L))}

def conePathVertices {L : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ) : Finset ℕ :=
  insert v (Finset.univ.image xs)

theorem conePathSpokes_card {L : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ) :
    (conePathSpokes v xs).card = L+1 := by
  unfold conePathSpokes
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    rcases edge_eq_iff.mp h with h | h
    · exact xs.injective h.2
    · exact xs.injective (h.2.trans h.1)

theorem conePathRims_card {L : ℕ} (xs : Fin (L+1) ↪ ℕ) :
    (conePathRims xs).card = L := by
  unfold conePathRims
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    rcases edge_eq_iff.mp h with h|h
    · have hi := congrArg Fin.val (xs.injective h.1)
      exact Fin.ext hi
    · have h₁ := congrArg Fin.val (xs.injective h.1)
      have h₂ := congrArg Fin.val (xs.injective h.2)
      change i.val = j.val+1 at h₁
      change i.val+1 = j.val at h₂
      omega

theorem conePathSpokes_rims_disjoint {L : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ)
    (hv : ∀ i, v ≠ xs i) : Disjoint (conePathSpokes v xs) (conePathRims xs) := by
  rw [Finset.disjoint_left]
  intro e he hf
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hf
  rcases edge_eq_iff.mp hj with hj|hj
  · exact hv _ hj.1.symm
  · exact hv _ hj.2.symm

theorem conePathClosure_not_spoke {L : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ)
    (hv : ∀ i, v ≠ xs i) : conePathClosure xs ∉ conePathSpokes v xs := by
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  rcases edge_eq_iff.mp hi with hi|hi
  · exact hv _ hi.1
  · exact hv _ hi.1

theorem conePathClosure_not_rim {L : ℕ} (xs : Fin (L+1) ↪ ℕ)
    (hL : 2 ≤ L) : conePathClosure xs ∉ conePathRims xs := by
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  rcases edge_eq_iff.mp hi with hi|hi
  · have h₁ := congrArg Fin.val (xs.injective hi.1)
    have h₂ := congrArg Fin.val (xs.injective hi.2)
    change i.val = 0 at h₁
    change i.val+1 = L at h₂
    omega
  · have h₂ := congrArg Fin.val (xs.injective hi.2)
    change i.val+1 = 0 at h₂
    omega

theorem conePathCore_card {L : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ)
    (hv : ∀ i, v ≠ xs i) (hL : 2 ≤ L) :
    (conePathCore v xs).card = 3+(2*(L-1)+1) := by
  unfold conePathCore
  rw [Finset.card_insert_of_not_mem,Finset.card_union_of_disjoint
    (conePathSpokes_rims_disjoint v xs hv),conePathSpokes_card,conePathRims_card]
  · omega
  · simp only [Finset.mem_union,not_or]
    exact ⟨conePathClosure_not_spoke v xs hv,conePathClosure_not_rim xs hL⟩

theorem conePathSeed_subset_core {L : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ) :
    conePathSeed v xs ⊆ conePathCore v xs := by
  intro e he
  simp only [conePathSeed,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩))
  · exact Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last L,Finset.mem_univ _,rfl⟩))

theorem conePathVertices_card {L : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ)
    (hv : ∀ i, v ≠ xs i) : (conePathVertices v xs).card = L+2 := by
  unfold conePathVertices
  rw [Finset.card_insert_of_not_mem,Finset.card_image_of_injective _ xs.injective]
  · simp
  · simp [hv,ne_comm]

/-- If both diagnostic endpoints are already registered, the support
still pays its new edge exactly once. Initial and isolated unread core
vertices are included from the start. -/
theorem conePath_additional_old_label_diagnostic {L : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ)
    (hv : ∀ i, v ≠ xs i) (hL : 2 ≤ L) {x y : ℕ}
    (hx : x ∈ conePathVertices v xs) (hy : y ∈ conePathVertices v xs)
    (he : edge x y ∉ conePathCore v xs) :
    (insert (edge x y) (conePathCore v xs)).card = 3+2*(L-1)+2 ∧
      (insert x (insert y (conePathVertices v xs))).card = L+2 := by
  constructor
  · rw [Finset.card_insert_of_not_mem he,conePathCore_card v xs hv hL]
    omega
  · rw [Finset.insert_eq_of_mem hy,Finset.insert_eq_of_mem hx,conePathVertices_card v xs hv]

end
end JSP960.TrueFourCycle
