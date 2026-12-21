module

public import CriticalQueryIsolatedRoleTriple
@[expose] public section

/-! In the square of the old-exposure triple term, the only roles are
the common parent and up to four past parents. A high-piece term has
two usable singleton roles, with the first confined to one factor; a
middle-piece term has at least one. This is a property of marked roles
and does not assert independence of the actual host labels. -/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {A P : Type*} [DecidableEq A] [DecidableEq P]

def repeatedRole (S : Finset A) (c : A→P) : Finset A :=
  S.filter (fun x=>2≤(S.filter (fun y=>c y=c x)).card)

omit [DecidableEq A] in
theorem repeatedRole_card (S : Finset A) (c : A→P) :
    (repeatedRole S c).card+2*(S.image c).card≤2*S.card := by
  classical
  let I := S.image c
  let d := fun z : P=>(S.filter (fun y=>c y=z)).card
  let e := fun z : P=>((repeatedRole S c).filter (fun y=>c y=z)).card
  have hS : S.card=∑ z∈I,d z := card_eq_sum_card_image c S
  have hR : (repeatedRole S c).card=∑ z∈I,e z := by
    apply card_eq_sum_card_fiberwise
    intro x hx
    exact mem_image_of_mem _ (mem_filter.mp hx).1
  have hle (z : P) (hz : z∈I) : e z+2≤2*d z := by
    obtain ⟨x,hx,hX⟩:=mem_image.mp hz
    have hd : 0<d z := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hX⟩⟩
    by_cases he : 2≤d z
    · have h := card_le_card (show (repeatedRole S c).filter (fun y=>c y=z)⊆
          S.filter (fun y=>c y=z) from filter_subset_filter _ (filter_subset _ _))
      change e z≤d z at h
      omega
    · have H : (repeatedRole S c).filter (fun y=>c y=z) = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro y hy
        obtain ⟨hy,hY⟩:=mem_filter.mp hy
        have hh := (mem_filter.mp hy).2
        rw [hY] at hh
        exact he hh
      change ((repeatedRole S c).filter (fun y=>c y=z)).card+2≤2*d z
      rw [H,card_empty]
      omega
  rw [hR,hS]
  change (∑ z∈I,e z)+2*I.card≤2*(∑ z∈I,d z)
  rw [mul_sum]
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.mul_comm] using
    (sum_le_sum (s:=I) hle)

omit [DecidableEq A] in
theorem at_least_one_isolated_role (S : Finset A) (c : A→P)
    (hS : S.card≤5) (hPiece : 3≤(S.image c).card) :
    ∃ x∈S,x∉repeatedRole S c := by
  by_contra h
  have he : S⊆repeatedRole S c := by
    intro x hx
    by_contra hX
    exact h ⟨x,hx,hX⟩
  have hC := card_le_card he
  have h := repeatedRole_card S c
  omega

theorem two_triple_high_piece_isolated (X Y : Finset A) (c : A→P)
    (hx : X.card=3) (hy : Y.card=3) (hi : (X∩Y).Nonempty)
    (hPiece : 4≤((X∪Y).image c).card) :
    let S := X∪Y
    ∃ a b, a∉repeatedRole S c ∧ b∉repeatedRole S c ∧
      ((a∈X \ Y ∧ b∈Y) ∨ (a∈Y \ X ∧ b∈X)) := by
  dsimp only
  let S := X∪Y
  let R := repeatedRole S c
  have hz : 0<(X∩Y).card := card_pos.mpr hi
  have hEq := card_union_add_card_inter X Y
  have hS : S.card≤5 := by dsimp [S]; omega
  have hR : R.card+2*(S.image c).card≤2*S.card := repeatedRole_card S c
  have hR2 : R.card≤2 := by change 4≤(S.image c).card at hPiece; omega
  have hPP : ((X∪Y).image c).card≤(X∪Y).card := card_image_le
  have hExc : ∃ a, a∉R ∧ (a∈X\Y ∨ a∈Y\X) := by
    by_contra hExc'
    have hXY : X\Y⊆R := by
      intro a ha
      by_contra hn
      exact hExc' ⟨a,hn,Or.inl ha⟩
    have hYX : Y\X⊆R := by
      intro a ha
      by_contra hn
      exact hExc' ⟨a,hn,Or.inr ha⟩
    have hD : Disjoint (X\Y) (Y\X) := disjoint_left.mpr (fun a ha hb=>(mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1)
    have hC := card_le_card (union_subset hXY hYX)
    have hR' : (X\Y).card+(Y\X).card≤R.card := by
      rwa [card_union_of_disjoint hD] at hC
    clear hC
    have hA := card_sdiff_add_card_inter X Y
    have hB := card_sdiff_add_card_inter Y X
    rw [inter_comm Y X] at hB
    change 4≤(S.image c).card at hPiece
    change S.card+(X∩Y).card=X.card+Y.card at hEq
    change (S.image c).card≤S.card at hPP
    omega
  have hX : ∃ b∈X,b∉R := by
    by_contra hX'
    have hh : X⊆R := by
      intro x hx'
      by_contra hx''
      exact hX' ⟨x,hx',hx''⟩
    have hle := card_le_card hh
    omega
  have hY : ∃ b∈Y,b∉R := by
    by_contra hY'
    have hh : Y⊆R := by
      intro y hy'
      by_contra hy''
      exact hY' ⟨y,hy',hy''⟩
    have hle := card_le_card hh
    omega
  obtain ⟨a,ha,haU⟩:=hExc
  rcases haU with haX|haY
  · obtain ⟨b,hb,hb'⟩:=hY
    exact ⟨a,b,ha,hb',Or.inl ⟨haX,hb⟩⟩
  · obtain ⟨b,hb,hb'⟩:=hX
    exact ⟨a,b,ha,hb',Or.inr ⟨haY,hb⟩⟩

#print axioms two_triple_high_piece_isolated
#print axioms at_least_one_isolated_role
end
end JSP960.CriticalQuery.Predictable

