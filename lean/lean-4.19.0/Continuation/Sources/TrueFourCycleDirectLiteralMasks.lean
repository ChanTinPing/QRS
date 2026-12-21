module

public import TrueFourCycleDirectProxyDiff
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival
open JSP960.BookPrivateCavity MeasureTheory Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

abbrev rotatedRoot {n : ℕ} (v : DirectFourLabels n) (j u : Fin 4) : ℕ :=
  (v.val (j+u)).val

theorem direct_rotated_roots {n : ℕ} (v : DirectFourLabels n) (j : Fin 4) :
    directNamedRoots v=
      ({rotatedRoot v j 0,rotatedRoot v j 1,rotatedRoot v j 2,rotatedRoot v j 3}:Finset ℕ) := by
  classical
  have covers : ∀ i j : Fin 4,i=j+0∨i=j+1∨i=j+2∨i=j+3 := by decide
  ext u
  constructor
  · intro hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    rcases covers i j with rfl|rfl|rfl|rfl <;> simp [rotatedRoot]
  · intro hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl <;>
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩

theorem direct_literal_rotated_faces {n : ℕ} (v : DirectFourLabels n) (j : Fin 4) :
    Nonempty (DirectOrdinaryFaces (rotatedRoot v j 0) (rotatedRoot v j 1)
      (rotatedRoot v j 2) (rotatedRoot v j 3)) := by
  have hTab : ∀ j : Fin 4, j+0≠j+1 ∧ j+0≠j+2 ∧ j+0≠j+3 ∧
      j+1≠j+2 ∧ j+1≠j+3 ∧ j+2≠j+3 := by decide
  have hDistinct {u w : Fin 4} (h : j+u≠j+w) :
      rotatedRoot v j u≠rotatedRoot v j w :=
    fun he=>h (v.property (Fin.val_injective he))
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hTab j
  exact direct_ordinary_four_faces _ _ _ _ (hDistinct h₁) (hDistinct h₂) (hDistinct h₃)
    (hDistinct h₄) (hDistinct h₅) (hDistinct h₆)

/-- The exact same mask roster is obtained whether we erase the two
incident types from the actual finite suffix or name the remaining
two possible nuisance faces. -/
theorem direct_literal_erase_both_incident {a b c d : ℕ} (C : DirectOrdinaryFaces a b c d)
    (hab : a≠b) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) (_hcd : c≠d) (full : List Offer) :
    (full.toFinset.erase C.ac).erase C.bd =
      (nativeNonincidentDoubleMask full ({a,b,c,d}:Finset ℕ) C.nA C.nB).toFinset := by
  classical
  have hUA : C.ac≠C.nA := by
    intro he
    have h := congrArg faceVerts he
    rw [C.ac_verts,C.nA_verts] at h
    have hb : b∈({a,c,d}:Finset ℕ) := by rw [←h]; simp
    simp [hab.symm,hbc,hbd] at hb
  have hUB : C.ac≠C.nB := by
    intro he
    have h := congrArg faceVerts he
    rw [C.ac_verts,C.nB_verts] at h
    have ha : a∈({b,c,d}:Finset ℕ) := by rw [←h]; simp
    simp [hab,hac,had] at ha
  have hVA : C.bd≠C.nA := by
    intro he
    have h := congrArg faceVerts he
    rw [C.bd_verts,C.nA_verts] at h
    have hb : b∈({a,c,d}:Finset ℕ) := by rw [←h]; simp
    simp [hab.symm,hbc,hbd] at hb
  have hVB : C.bd≠C.nB := by
    intro he
    have h := congrArg faceVerts he
    rw [C.bd_verts,C.nB_verts] at h
    have ha : a∈({b,c,d}:Finset ℕ) := by rw [←h]; simp
    simp [hab,hac,had] at ha
  ext T
  simp only [nativeNonincidentDoubleMask,Finset.mem_erase,List.mem_toFinset,
    List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨hBd,hAc,hMem⟩
    refine ⟨hMem,?_⟩
    by_cases hInside : faceVerts T ⊆ ({a,b,c,d} : Finset ℕ)
    · rcases (C.cover T).mp hInside with h|h|h|h
      · exact (hAc h).elim
      · exact (hBd h).elim
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
    · exact Or.inr hInside
  · rintro ⟨hMem,(h|h)|hOutside⟩
    · subst T
      exact ⟨Ne.symm hVA,Ne.symm hUA,hMem⟩
    · subst T
      exact ⟨Ne.symm hVB,Ne.symm hUB,hMem⟩
    · exact ⟨fun h => hOutside ((C.cover T).mpr (Or.inr (Or.inl h))),
        fun h => hOutside ((C.cover T).mpr (Or.inl h)), hMem⟩

end
end JSP960.TrueFourCycle
