module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkClosedWordInverse
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_long_root_closed_word_live_encode
    (N a b x s : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (hMin : 2≤a+b) (U : List ℕ) (hU : U.length=a+b)
    (hND : (x::s::U).Nodup)
    (hSpokes : (s::U).toFinset.image (edge x)⊆G.toFinset)
    (hClosed : offShortAliasRimPathEdges (s::(U++[s]))⊆G.toFinset) :
    ∃ (q : OffLongRootWheel N a b) (A B : List ℕ) (y z : ℕ),
      q∈offLongRootWheelRoster N a b G ∧ offLongRootLiveLayout N a b G q x s y z A B ∧
      offLongRootClosedWord s A B=s::(U++[s]) := by
  obtain ⟨A,B,y,z,ha,hb,hEq,hClean,hy,hz,hEdges⟩ :=
    off_long_root_closed_live_both_arms a b x s G U hU hND hSpokes hClosed
  let R := offShortRootForkRim s A B
  let u := 1+a+b
  have hLen : R.length=u := by
    simp only [R,u,offShortRootForkRim,List.length_append,List.length_reverse,List.length_cons,ha,hb]
    omega
  have hHead : R.head?=some y := by
    have hh : (s::A).reverse.head?=some y := by simpa only [List.head?_reverse] using hy
    cases hr : (s::A).reverse with
    | nil => simp [hr] at hh
    | cons r Q => simpa [R,offShortRootForkRim,hr] using hh
  have hLast : R.getLast?=some z := by
    cases B with
    | nil =>
      have hz' : s=z := by simpa using hz
      simp [R,offShortRootForkRim,hz']
    | cons t B =>
      simpa [R,offShortRootForkRim] using hz
  have hCompact : ∃ V,R=y::V++[z] ∧ 0<V.length := by
    have hu : 3≤R.length := by unfold u at hLen; omega
    cases hR : R with
    | nil => simp [hR] at hHead
    | cons v V =>
      have hv : v=y := by simpa [hR] using hHead
      subst v
      cases V using List.reverseRecOn with
      | nil => simp [hR] at hu
      | append_singleton V z' =>
        rw [hR,←List.cons_append,List.getLast?_append_cons] at hLast
        have hz' : z'=z := Option.some.inj hLast
        subst z'
        exact ⟨V,rfl,by simp [hR] at hu; omega⟩
  obtain ⟨V,hV,hVpos⟩ := hCompact
  have hPerm : (x::R).Perm (x::s::A++B) := ((List.reverse_perm (s::A)).append_right B).cons x
  have hRND := List.nodup_cons.mp (hPerm.nodup_iff.mpr hClean)
  have hSet : R.toFinset=(s::A++B).toFinset := by
    ext v
    simp only [List.mem_toFinset]
    exact (List.Perm.cons_inv hPerm).mem_iff
  have hLive : offShortAliasWheelSeed x y z V⊆G.toFinset := by
    change insert (edge y z) (offShortAliasRimPathEdges (y::V++[z])) ∪
      ((y::V++[z]).toFinset.image (edge x)) ⊆ G.toFinset
    rw [←hV,hSet]
    exact hEdges
  obtain ⟨q,hq,hCode,_⟩ := off_short_old_fixed_distinct_seed_live_code N u G x y z V hG
    (hV ▸ hLen) hVpos (hV ▸ hRND.2) (hV ▸ hRND.1) hLive
  have hList : List.ofFn (fun i=>(q i).val)=x::R := by
    rw [hV]
    exact hCode
  have hGeom : offLongRootLiveLayout N a b G q x s y z A B :=
    ⟨hList,ha,hb,hClean,hy,hz,hEdges⟩
  exact ⟨q,A,B,y,z,mem_filter.mpr ⟨hq,x,s,y,z,A,B,hGeom⟩,hGeom,hEq⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
