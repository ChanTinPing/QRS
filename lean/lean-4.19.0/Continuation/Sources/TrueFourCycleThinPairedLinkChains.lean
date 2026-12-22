module

public import TrueFourCycleThinMaskedRim
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped Classical
noncomputable section

def OffThinPhysicalLink (G : Graph) (x s t : ℕ) : Prop :=
  x≠s ∧ x≠t ∧ s≠t ∧
  edge x s∈G.toFinset ∧ edge x t∈G.toFinset ∧ edge s t∈G.toFinset

theorem off_thin_physical_link_symm (G : Graph) (x s t : ℕ) :
    OffThinPhysicalLink G x s t → OffThinPhysicalLink G x t s := by
  rintro ⟨hxs,hxt,hst,hs,ht,h⟩
  exact ⟨hxt,hxs,hst.symm,ht,hs,edge_comm s t ▸ h⟩

def OffThinNoTwoStepReturn {I : Type*} (U : List I) : Prop :=
  ∀ (i : ℕ) (hi : i+2<U.length), U[i]'(by omega)≠U[i+2]

theorem off_thin_no_two_step_prefix {I : Type*} {U P : List I}
    (hU : OffThinNoTwoStepReturn U) (hP : P <+: U) :
    OffThinNoTwoStepReturn P := by
  obtain ⟨Q,rfl⟩ := hP
  intro i hi
  have h := hU i (by simp only [List.length_append]; omega)
  simpa only [List.getElem_append_left (show i<P.length by omega),
    List.getElem_append_left hi] using h

theorem off_thin_no_two_step_reverse {I : Type*} {U : List I}
    (hU : OffThinNoTwoStepReturn U) : OffThinNoTwoStepReturn U.reverse := by
  intro i hi
  have hlen : i+2<U.length := by simpa only [List.length_reverse] using hi
  have h := hU (U.length-1-(i+2)) (by omega)
  have hIdx : U.length-1-(i+2)+2=U.length-1-i := by omega
  rw [List.getElem_reverse,List.getElem_reverse]
  exact fun he => h (by simpa only [hIdx] using he.symm)

/-- Read parent omission from the exact consecutive vertices. The
old parent only concerns the first step of the arm. -/
theorem off_thin_link_chain_of_tape
    (G : Graph) (x s : ℕ) (p : Option ℕ) (R : List ℕ)
    (hLink : (s::R).IsChain (OffThinPhysicalLink G x))
    (hFirst : ∀ y∈R.head?,some y≠p)
    (hTwo : OffThinNoTwoStepReturn (s::R)) :
    OffThinLinkChain G x s p R := by
  induction R generalizing s p with
  | nil => trivial
  | cons y R ih =>
    obtain ⟨⟨hxs,hxy,hsy,hs,hy,hsyE⟩,hTail⟩ := List.isChain_cons_cons.mp hLink
    refine ⟨hxs,hxy,hsy,hFirst y (by simp),hs,hy,hsyE,?_⟩
    apply ih y (some s) hTail
    · intro z hz he
      cases R with
      | nil => simp at hz
      | cons v R =>
        have hzv : z=v := by simpa [eq_comm] using hz
        have hV : s≠v := by
          simpa using hTwo 0 (by simp)
        exact hV (hzv.symm.trans (Option.some.inj he)).symm
    · intro i hi
      have h := hTwo (i+1) (by simp only [List.length_cons] at hi ⊢; omega)
      have he : i+1+2=(i+2)+1 := by omega
      simpa only [he,List.getElem_cons_succ] using h

private theorem off_thin_head_ban_of_prefix (U P : List ℕ) (B : Finset ℕ) (p : Option ℕ)
    (hP : P <+: U) (hU : 2<U.length)
    (hp : ∀ z∈p,z∈B)
    (hBan : ∀ (i : ℕ) (hi : i<U.length), 0< i → i+1<U.length → U[i]∉B) :
    ∀ y∈P.tail.head?,some y≠p := by
  intro y hy he
  obtain ⟨Q,hPQ⟩ := hP
  cases P with
  | nil => simp at hy
  | cons s R =>
    cases R with
    | nil => simp at hy
    | cons z R =>
      have hz : y=z := by simpa [eq_comm] using hy
      have h1 : U[1]'(by omega)=z := by
        subst U
        rfl
      exact (hBan 1 (by omega) (by omega) hU) (h1.symm ▸ (hz ▸ hp y (by rw [←he]; simp)))

/-- Both arm chains use the same joined endpoint tape. The right
chain is reversed so that it starts at the actual right exit. -/
theorem off_thin_link_chains_of_join
    (G : Graph) (x s t y : ℕ) (p q : Option ℕ) (B : Finset ℕ)
    (U L R : List ℕ)
    (hEndL : (s::L).getLast?=some y)
    (hEndR : (t::R).getLast?=some y)
    (hJoin : U=(s::L).dropLast++(t::R).reverse)
    (hU : 2<U.length)
    (hEdges : U.IsChain (OffThinPhysicalLink G x))
    (hTwo : OffThinNoTwoStepReturn U)
    (hp : ∀ z∈p,z∈B) (hq : ∀ z∈q,z∈B)
    (hBan : ∀ (j : ℕ) (hj : j<U.length), 0<j → j+1<U.length → U[j]∉B) :
    OffThinLinkChain G x s p L ∧ OffThinLinkChain G x t q R := by
  have hL : (s::L).dropLast++[y]=s::L := List.dropLast_append_getLast? _ (by simp [hEndL])
  have hR : (t::R).dropLast++[y]=t::R := List.dropLast_append_getLast? _ (by simp [hEndR])
  have hRev : (t::R).reverse=y::(t::R).dropLast.reverse := by
    calc
      _ = ((t::R).dropLast++[y]).reverse := congrArg List.reverse hR.symm
      _ = _ := by simp
  have hLeft : s::L <+: U := by
    refine ⟨(t::R).dropLast.reverse,?_⟩
    rw [hJoin,hRev]
    simpa only [List.append_assoc,List.singleton_append] using
      congrArg (fun l => l ++ (t::R).dropLast.reverse) hL.symm
  have hRight : t::R <+: U.reverse := by
    refine ⟨(s::L).dropLast.reverse,?_⟩
    rw [hJoin,List.reverse_append,List.reverse_reverse]
  have hLinkL := hEdges.prefix hLeft
  have hFlip : U.IsChain (flip (OffThinPhysicalLink G x)) :=
    hEdges.imp (fun a b hh=>off_thin_physical_link_symm G x a b hh)
  have hLinkR := (List.isChain_reverse.mpr hFlip).prefix hRight
  have hBanR (j : ℕ) (hj : j<U.reverse.length) (hpos : 0<j)
      (hj' : j+1<U.reverse.length) : U.reverse[j]∉B := by
    simp only [List.length_reverse] at hj hj'
    rw [List.getElem_reverse]
    exact hBan _ (by omega) (by omega) (by omega)
  exact ⟨off_thin_link_chain_of_tape G x s p L hLinkL
      (off_thin_head_ban_of_prefix U (s::L) B p hLeft hU hp hBan)
      (off_thin_no_two_step_prefix hTwo hLeft),
    off_thin_link_chain_of_tape G x t q R hLinkR
      (off_thin_head_ban_of_prefix U.reverse (t::R) B q hRight (by simpa using hU) hq hBanR)
      (off_thin_no_two_step_prefix (off_thin_no_two_step_reverse hTwo) hRight)⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
