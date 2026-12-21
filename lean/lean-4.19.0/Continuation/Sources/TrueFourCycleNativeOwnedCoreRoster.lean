module

public import TrueFourCycleNativeMarkedCoreOwner
@[expose] public section

/-! A finite physical owner roster independent of the suffix tape.
Only the valid oriented members can receive a mark; the larger
finite carrier is convenient for exact sums. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

def finiteLabelInclusion (n : ℕ) : Fin n↪ℕ := ⟨Fin.val,Fin.val_injective⟩

def nativeBoundedConeWords (n L : ℕ) : Finset (Fin (L+1)↪ℕ) := by
  classical
  exact Finset.univ.image (fun x : Fin (L+1)↪Fin n=>x.trans (finiteLabelInclusion n))

def nativeOwnedCoreRoster (n q : ℕ) : Finset OwnedMarkedCore := by
  classical
  exact ((Finset.range (2*q+1)).biUnion (fun L=>(Finset.range n).biUnion (fun v=>
    (nativeBoundedConeWords n L).image (fun xs=>.cone v L xs))))∪
      (Finset.range n).image OwnedMarkedCore.tetra

theorem native_bounded_cone_word_mem (n L : ℕ) (xs : Fin (L+1)↪ℕ)
    (h : ∀ j,xs j<n) : xs∈nativeBoundedConeWords n L := by
  classical
  let y : Fin (L+1)↪Fin n := ⟨fun j=>⟨xs j,h j⟩,fun _ _ he=>xs.injective (congrArg Fin.val he)⟩
  unfold nativeBoundedConeWords
  exact Finset.mem_image.mpr ⟨y,Finset.mem_univ _,by ext i; rfl⟩

theorem native_owned_roster_mem_cone {n q L v : ℕ} (xs : Fin (L+1)↪ℕ)
    (hL : L≤2*q) (hV : v<n) (h : ∀ j,xs j<n) :
    OwnedMarkedCore.cone v L xs∈nativeOwnedCoreRoster n q := by
  classical
  unfold nativeOwnedCoreRoster
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨L,Finset.mem_range.mpr (by omega),
    Finset.mem_biUnion.mpr ⟨v,Finset.mem_range.mpr hV,
      Finset.mem_image.mpr ⟨xs,native_bounded_cone_word_mem n L xs h,rfl⟩⟩⟩)

theorem native_owned_roster_mem_tetra {n q z : ℕ} (hz : z<n) :
    OwnedMarkedCore.tetra z∈nativeOwnedCoreRoster n q := by
  classical
  unfold nativeOwnedCoreRoster
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,Finset.mem_range.mpr hz,rfl⟩)

theorem actual_induced_cone_vertices_bounded {g : Graph} {L n : ℕ} (v : ℕ)
    (xs : Fin (L+1)↪ℕ) (hBd : ∀ e∈g.toFinset,e.2<n)
    (hCore : within (conePathVertices v xs) g.toFinset=conePathCore v xs) :
    v<n∧∀ i,xs i<n := by
  have hp (i : Fin (L+1)) : coneSpoke v xs i∈g.toFinset := by
    have hS : coneSpoke v xs i∈conePathCore v xs :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    rw [←hCore] at hS
    exact (Finset.mem_filter.mp hS).1
  have hPair (i : Fin (L+1)) : v<n∧xs i<n := by
    have hN := hBd _ (hp i)
    change max v (xs i)<n at hN
    exact ⟨(le_max_left _ _).trans_lt hN,(le_max_right _ _).trans_lt hN⟩
  exact ⟨(hPair 0).1,fun i=>(hPair i).2⟩

theorem actual_induced_tetra_vertex_bounded {g : Graph} {n z : ℕ} (T : Offer)
    (hz : z∉faceVerts T) (hBd : ∀ e∈g.toFinset,e.2<n)
    (hCore : within (insert z (faceVerts T)) g.toFinset=tetraNamedSeed (insert z (faceVerts T))) :
    z<n := by
  classical
  let S := insert z (faceVerts T)
  have ha : T.a∈S := Finset.mem_insert_of_mem (by simp [faceVerts])
  have hb : z∈S := Finset.mem_insert_self _ _
  have hNe : z≠T.a := fun h=>hz (by simp [h,faceVerts])
  have he : edge z T.a∈tetraNamedSeed S := by
    unfold edge
    rcases le_total z T.a with h|h
    · rw [min_eq_left h,max_eq_right h]
      exact mem_tetraNamedSeed.mpr ⟨hb,ha,lt_of_le_of_ne h hNe⟩
    · rw [min_eq_right h,max_eq_left h]
      exact mem_tetraNamedSeed.mpr ⟨ha,hb,lt_of_le_of_ne h hNe.symm⟩
  rw [←hCore] at he
  exact (le_max_left _ _).trans_lt (hBd _ (Finset.mem_filter.mp he).1)

end
end JSP960.TrueFourCycle
