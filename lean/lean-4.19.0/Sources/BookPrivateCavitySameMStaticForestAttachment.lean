module

public import BookPrivateCavitySameMStaticDroppedFourSpokes
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM

variable {V : Type*}

/-- First hit of the already embedded forest. Before that hit every vertex is fresh,
and the attachment uses a prefix of the original simple path. -/
theorem hostWalk_firstHit_attachment (N : V→Finset V) (S : Finset V)
    {k : ℕ} {x : V} {w : List V} (h : IsHostWalkFrom N k x w) (z : V)
    (hz : w.getLastD z∈S) :
    ∃ l≤k,∃ p : List V, IsHostWalkFrom N l x p ∧ p <+: w ∧
      p.getLastD z∈S ∧ ∀ v∈p.dropLast,v∉S := by
  induction h generalizing z with
  | zero x =>
    exact ⟨0,le_rfl,[x],.zero _,⟨[],by simp⟩,hz,by simp⟩
  | @next k x y w hxy hw ih =>
    classical
    by_cases hx : x∈S
    · exact ⟨0,Nat.zero_le _,[x],.zero _,⟨w,by simp⟩,by simpa using hx,by simp⟩
    · have hEnd : w.getLastD x∈S := by rwa [List.getLastD_cons] at hz
      obtain ⟨l,hl,p,hp,hPrefix,hLast,hNew⟩ := ih x hEnd
      have hP : p≠[] := by
        intro he
        have hh := hostWalk_length N hp
        simp [he] at hh
      refine ⟨l+1,Nat.succ_le_succ hl,x::p,.next hxy hp,?_,?_,?_⟩
      · obtain ⟨q,hq⟩ := hPrefix
        exact ⟨q,congrArg (List.cons x) hq⟩
      · rwa [List.getLastD_cons]
      · intro v hv
        rw [List.dropLast_cons_of_ne_nil hP,List.mem_cons] at hv
        rcases hv with rfl|hv
        · exact hx
        · exact hNew v hv

end JSP960.BookPrivateCavity.SameM
