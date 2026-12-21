module

public import TerminalDegreeFrozenMarkerAttachment
public import TerminalDegreeOrderedRootChronology
@[expose] public section

/-! The seed-root first position is literal, not a noncanonical ordering
of two vertices. The other initial vertex is sampled and remains free
when all seeds are subsequently summed. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def degreeShortPins {m n : ℕ} (u w : Fin n) (i : Fin (m+3)) : Fin n :=
  if i=degreeShortRoot m then u else w

def degreeShortLegalPlan (m : ℕ) (P : DegreeRolePlan (m+3) (m+1)) : Prop :=
  ∀ i,(P i).1.val=2+i.val ∧ (P i).2.1<(P i).1 ∧
    (P i).2.2<(P i).1 ∧ (P i).2.1≠(P i).2.2

theorem degree_ordered_chart_short_resize
    (g : Graph) (U : Finset ℕ) (roots : List ℕ) (hR : roots.toFinset=U)
    (hRN : roots.Nodup) (last : Option ℕ) (zs : List ℕ) (es : List Edge) (os : List Offer)
    (h : degreeParentChart g U last zs es os) (hFresh : degreeFreshAlong U zs)
    (n m : ℕ) (hZ : ∀ z∈roots++zs,z<n) (hm : zs.length=m+1)
    (h2 : roots.length=2) :
    ∃ (P : DegreeRolePlan (m+3) (m+1)) (f : Fin (m+3)→Fin n),
      Function.Injective f ∧ (∀ i,(f i).val=(roots++zs)[i.val]'(by
        have hI:=i.2; simp only [List.length_append,hm,h2]; omega)) ∧
      degreeShortLegalPlan m P ∧
      (∀ v∈degreeRoleEdges P,edge (f v.1).val (f v.2).val∈g.toFinset) ∧
      os.map faceVerts=degreeRoleDecode P f := by
  have hFC : (roots++zs).length=m+3 := by simp only [List.length_append,h2,hm]; omega
  obtain ⟨P,f,hI,hL,hC,_,hE,hW⟩:=
    degree_actual_chart_ordered_chronological_role_code g U roots hR hRN last zs es os h hFresh n hZ
  let P' : DegreeRolePlan (m+3) (m+1) :=
    fun j=>((Fin.cast hFC (P (Fin.cast hm.symm j)).1),
       (Fin.cast hFC (P (Fin.cast hm.symm j)).2.1),
       (Fin.cast hFC (P (Fin.cast hm.symm j)).2.2))
  let f' : Fin (m+3)→Fin n := f ∘ Fin.cast hFC.symm
  refine ⟨P',f',hI.comp (Fin.cast_injective _),fun j=>hL (Fin.cast hFC.symm j),?_,?_,?_⟩
  · intro j
    simpa [P',h2] using hC (Fin.cast hm.symm j)
  · intro v hV
    obtain ⟨j,_,hJ⟩:=mem_biUnion.mp hV
    have hj : ∀ a b : Fin (roots++zs).length,
        degreeRoleNormalize (Fin.cast hFC a) (Fin.cast hFC b) =
          (Fin.cast hFC (degreeRoleNormalize a b).1,Fin.cast hFC (degreeRoleNormalize a b).2) := by
      intro a b
      rcases le_total a b with hab|hab
      · simp [degreeRoleNormalize,min_eq_left hab,max_eq_right hab,hab]
      · simp [degreeRoleNormalize,min_eq_right hab,max_eq_left hab,hab]
    have hCast (a : Fin (roots++zs).length) : Fin.cast hFC.symm (Fin.cast hFC a)=a := by apply Fin.ext; rfl
    rcases mem_insert.mp hJ with hEq|hEq
    · rw [hEq]
      simp only [P',hj,f',Function.comp_apply,hCast]
      exact hE _ (mem_biUnion.mpr ⟨Fin.cast hm.symm j,mem_univ _,mem_insert_self ..⟩)
    · rw [mem_singleton.mp hEq]
      simp only [P',hj,f',Function.comp_apply,hCast]
      exact hE _ (mem_biUnion.mpr ⟨Fin.cast hm.symm j,mem_univ _,mem_insert_of_mem (mem_singleton_self _)⟩)
  · rw [hW,degreeRoleDecode,degreeRoleDecode,List.ofFn_congr hm]
    apply congrArg (List.ofFn : (Fin (m+1)→Finset ℕ)→List (Finset ℕ))
    funext j
    simp [P',f']

theorem degree_actual_short_marker_attachment
    (g : Graph) (last : Option ℕ) (zs : List ℕ) (es : List Edge) (os : List Offer)
    {m n : ℕ} (u x w : Fin n) (hux : u≠x) (hSeed : edge u.val x.val∈g.toFinset)
    (h : degreeParentChart g ({u.val,x.val}:Finset ℕ) last zs es os)
    (hFresh : degreeFreshAlong ({u.val,x.val}:Finset ℕ) zs)
    (hm : zs.length=m+1) (hZ : ∀ z∈zs,z<n) (hw : zs.getLast?=some w.val) :
    ∃ (P : DegreeRolePlan (m+3) (m+1)) (f : Fin (m+3)→Fin n),
      degreeShortLegalPlan m P ∧ f (degreeShortSeed m)=x ∧
      f∈degreePositiveChartEmbeddings (degreeShortRootRoles m) (degreeShortPins u w)
        (degreeShortEdges P) g ∧ os.map faceVerts=degreeRoleDecode P f := by
  classical
  have hDistinct : u.val≠x.val := fun h=>hux (Fin.ext h)
  have hUZ : ∀ z∈[u.val,x.val]++zs,z<n := by
    intro z h
    rcases List.mem_append.mp h with hS|hS
    · rcases (show z=u.val ∨ z=x.val by simpa using hS) with rfl|rfl
      · exact u.2
      · exact x.2
    · exact hZ z hS
  obtain ⟨P,f,hI,hLabel,hP,hE,hW⟩:=degree_ordered_chart_short_resize g _
    [u.val,x.val] (by simp) (by simp [hDistinct]) last zs es os h hFresh n m hUZ hm rfl
  have h0 : f (degreeShortRoot m)=u := Fin.ext (hLabel _)
  have h1 : f (degreeShortSeed m)=x := Fin.ext (hLabel _)
  have hW' : f (degreeShortMark m)=w := by
    apply Fin.ext
    have hM : m<zs.length := by omega
    have he : ([u.val,x.val]++zs)[m+2]'(by simp [hm])=zs[m] :=
      (List.getElem_append_right' [u.val,x.val] hM).symm
    rw [hLabel]
    have hL : zs.length-1=m := by omega
    have hw' : zs[m]=w.val := by
      simpa [List.getLast?_eq_getElem?,hL,List.getElem?_eq_getElem hM] using hw
    exact he.trans hw'
  refine ⟨P,f,hP,h1,?_,hW⟩
  apply degree_keep_subset_as_embedding g _ (degreeShortPins u w) f _ hI
  · intro i hi
    rcases mem_insert.mp hi with rfl|he
    · simpa [degreeShortPins] using h0
    · rw [mem_singleton.mp he]
      simpa [degreeShortPins,(degree_short_root_mark_ne m).symm] using hW'
  · intro e he
    rcases mem_insert.mp (mem_erase.mp he).2 with ha|ha
    · rw [ha]
      simpa only [h0,h1] using hSeed
    · exact hE e ha

#print axioms degree_ordered_chart_short_resize
#print axioms degree_actual_short_marker_attachment
end
end JSP960.TerminalDegreeAdaptive
