module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkNativeCleanCount
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def OffLongRootNbr (N : ℕ) (G : Graph) (x : ℕ) :=
  {s : Fin N // edge x s.val∈G.toFinset}

local instance (N : ℕ) (G : Graph) (x : ℕ) : Fintype (OffLongRootNbr N G x) := by
  unfold OffLongRootNbr
  exact Fintype.ofFinite _

theorem off_long_root_physical_wheel_reads_closed
    (N a b : ℕ) (G : Graph) (x s : ℕ)
    (q : OffLongRootWheel N a b) (hq : q∈offLongRootOrientedFibre N a b G x s) :
    ∃ U : List ℕ,U.length=a+b ∧ (x::s::U).Nodup ∧
      (s::U).toFinset.image (edge x)⊆G.toFinset ∧
      offShortAliasRimPathEdges (s::(U++[s]))⊆G.toFinset ∧
      ∃ A B y z, offLongRootLiveLayout N a b G q x s y z A B ∧ U=A++B.reverse := by
  obtain ⟨hq,hxs⟩ := mem_filter.mp hq
  obtain ⟨x',s',y,z,A,B,hLayout⟩ := (mem_filter.mp hq).2
  obtain ⟨hQ,hA,hB,hND,hy,hz,hLive⟩ := hLayout
  have hAgainst (k : ℕ) := congrArg (fun l : List ℕ=>l[k]?) hQ
  have hx' : (q 0).val=x' := by simpa using hAgainst 0
  have hs' : (q ⟨a+1,by omega⟩).val=s' := by
    have hTail : a<(s'::A).reverse.length := by simp [hA]
    have hS : (s'::A).reverse[a]?=some s' := by
      rw [List.reverse_cons,List.getElem?_append_right (by simp [hA])]
      simp [hA]
    have hi : a+1 < 1+a+b+1 := by omega
    have hRead := hAgainst (a+1)
    change (List.ofFn (fun i => (q i).val))[a+1]? =
      (x'::offShortRootForkRim s' A B)[a+1]? at hRead
    rw [List.getElem?_ofFn,dite_eq_left hi,List.getElem?_cons_succ,offShortRootForkRim,
      List.getElem?_append_left hTail,hS] at hRead
    exact Option.some.inj hRead
  have hx : (q 0).val=x := congrArg Prod.fst hxs
  have hs : (q ⟨a+1,by omega⟩).val=s := congrArg Prod.snd hxs
  have hxx : x'=x := hx'.symm.trans hx
  have hss : s'=s := hs'.symm.trans hs
  rw [hxx,hss] at hQ hND hLive
  rw [hss] at hy hz
  let U := A++B.reverse
  have hLen : U.length=a+b := by simp [U,hA,hB]
  have hPerm : (s::U).Perm (s::A++B) := ((List.reverse_perm B).append_left A).cons s
  have hSpokes : (s::U).toFinset.image (edge x)⊆G.toFinset := by
    have hSet : (s::U).toFinset=(s::A++B).toFinset := by
      ext v
      simp only [List.mem_toFinset]
      exact hPerm.mem_iff
    rw [hSet]
    intro f hf
    exact hLive (mem_union_right _ hf)
  have hClosed : offShortAliasRimPathEdges (s::(U++[s]))⊆G.toFinset := by
    change offShortAliasRimPathEdges (offLongRootClosedWord s A B)⊆_
    rw [off_long_root_closed_word_edges s y z A B hy hz]
    intro f hf
    exact hLive (mem_union_left _ hf)
  exact ⟨U,hLen,(hPerm.cons x).nodup_iff.mpr hND,hSpokes,hClosed,A,B,y,z,
    ⟨hQ,hA,hB,hND,hy,hz,hLive⟩,rfl⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
