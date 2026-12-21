module

public import BookPrivateCavitySameMStaticForestValid
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM

variable {V : Type*}

theorem hostWalk_prefix_length (N : V→Finset V) {k : ℕ} {x : V} {w : List V}
    (hW : IsHostWalkFrom N k x w) (l : ℕ) (hl : l≤k) :
    ∃ p : List V, IsHostWalkFrom N l x p ∧ p <+: w := by
  induction hW generalizing l with
  | zero x =>
    have h : l=0 := by omega
    subst l
    exact ⟨[x],.zero _,⟨[],by simp⟩⟩
  | @next k x y w hxy hw ih =>
    cases l with
    | zero => exact ⟨[x],.zero _,⟨w,by simp⟩⟩
    | succ l =>
      obtain ⟨q,hq,⟨t,ht⟩⟩ := ih l (Nat.le_of_succ_le_succ hl)
      exact ⟨x::q,.next hxy hq,⟨t,congrArg (List.cons x) ht⟩⟩

variable [Fintype V] [DecidableEq V]

theorem actual_component_has_short_walk (A : V→V→Bool) (u v : V)
    (hSym : ∀ x y,A x y=A y x) (hLoop : ∀ x,A x x=false) (K : ℕ)
    (hNo : allSimpleXorPaths A u v (K+1)=∅)
    (x y : V) (hComp : physicalXorComp A u v hSym hLoop x=physicalXorComp A u v hSym hLoop y) :
    ∃ k≤K,∃ w : List V,IsHostWalkFrom (xorNeighborhood A u v) k x w ∧ w.Nodup ∧ w.getLastD x=y := by
  obtain ⟨p,hp⟩ := ((physicalXorComp_iff A u v hSym hLoop x y).mp hComp).exists_isPath
  have hW := physicalXorWalk_as_hostWalk A u v hSym hLoop p
  have hn := (SimpleGraph.Walk.isPath_def p).mp hp
  have hK : p.length≤K := by
    by_contra! h
    obtain ⟨w,hw,hPrefix⟩ := hostWalk_prefix_length _ hW (K+1) h
    have he := (physicalXorPath_mem A u v (K+1) w).mpr ⟨⟨x,hw⟩,hPrefix.sublist.nodup hn⟩
    simp [hNo] at he
  exact ⟨p.length,hK,p.support,hW,hn,graphWalk_support_last _ p x⟩

end JSP960.BookPrivateCavity.SameM
