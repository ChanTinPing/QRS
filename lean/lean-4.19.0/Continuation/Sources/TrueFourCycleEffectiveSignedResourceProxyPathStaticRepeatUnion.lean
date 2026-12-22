module

public import TrueFourCycleEffectiveSignedResourceProxyPathStaticRepeatPayment
public import TrueFourCycleEffectiveOccupiedRepeatClosedUnion
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 9000000 in
/-- Sum all repeated positions after pulling the pointwise near
unit phase factors out of the bare-link walk. This does not use
the coarse extra-chord moment. -/
theorem effective_proxy_static_repeat_all_payment
    (A : Matrix I I ℝ) (K L : ℕ) (hLong : 2*K≤L+1)
    {D p q d : ℝ} (hD : 0≤D) (hp : 1≤p) (hq : 0≤q) (hd : 0≤d)
    (hA : ∀ u v,0≤A u v)
    (hRow : ∀ u,rowAbs A u≤p) (hCol : ∀ v,columnAbs A v≤p)
    (hEntry : ∀ u v,|A u v|≤q) (hFlat : ∀ u v,|(A^K) u v|≤d) :
    (∑ u : I,∑ y : Fin L→I,if ¬Function.Injective (Fin.cons (α:=fun _ : Fin (L+1) => I) u y) then
        (D*A ((Fin.cons (α:=fun _ : Fin (L+1) => I) u y) (Fin.last L)) u)*effectiveProxyStaticWordWeight A u y else 0)≤
      ((L:ℝ)+1)^2*(D*(Fintype.card I:ℝ)*d*q*p^(L+1)) := by
  classical
  let P := I×(Fin L→I)
  let path (x : P) := Fin.cons (α:=fun _ : Fin (L+1) => I) x.1 x.2
  let w (x : P) := (D*A (path x (Fin.last L)) x.1)*effectiveProxyStaticWordWeight A x.1 x.2
  let eq (ab : ℕ×ℕ) (x : P) :=
    ∃ h : ab.1+ab.2≤L,path x ⟨ab.1,by omega⟩=path x ⟨ab.1+ab.2,by omega⟩
  have hw (x : P) : 0≤w x :=
    mul_nonneg (mul_nonneg hD (hA _ _)) (prod_nonneg (fun j _=>hA _ _))
  have hEq (x : P) : (¬Function.Injective (path x))↔
      ∃ ab∈effectiveRepeatPositionRoster L,eq ab x := by
    constructor
    · intro h
      unfold Function.Injective at h
      push Not at h
      obtain ⟨i,j,he,hn⟩ := h
      have range_pair (i j : Fin (L+1)) (hij : i.val<j.val) (he : path x i=path x j) :
          ∃ ab∈effectiveRepeatPositionRoster L,eq ab x := by
        let ab := (i.val,j.val-i.val)
        have hi := i.isLt
        have hj := j.isLt
        refine ⟨ab,?_,?_⟩
        · unfold effectiveRepeatPositionRoster ab
          exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr (by omega)⟩,
            by omega,by omega⟩
        · have hs : ab.1+ab.2≤L := by unfold ab;omega
          refine ⟨hs,?_⟩
          have hJ : (⟨ab.1+ab.2,by omega⟩:Fin (L+1))=j := Fin.ext (Nat.add_sub_of_le hij.le)
          rwa [hJ]
      by_cases hij : i.val<j.val
      · exact range_pair i j hij he
      · have hn' : i.val≠j.val := fun h=>hn (Fin.ext h)
        exact range_pair j i (by omega) he.symm
    · rintro ⟨ab,hab,h⟩ H
      obtain ⟨hj,hij⟩ := (mem_filter.mp hab).2
      obtain ⟨hL,he⟩ := h
      have HH := congrArg Fin.val (H he)
      change ab.1 = ab.1 + ab.2 at HH
      omega
  let B := D*(Fintype.card I:ℝ)*d*q*p^(L+1)
  have hPair (ab : ℕ×ℕ) (hab : ab∈effectiveRepeatPositionRoster L) :
      (∑ x : P,if eq ab x then w x else 0)≤B := by
    obtain ⟨hj,hij⟩ := (mem_filter.mp hab).2
    have H := effective_proxy_static_repeat_pair_payment A K L ab.1 ab.2 hij hj hLong hD
      hp hq hd hRow hCol hEntry hFlat
    rw [Fintype.sum_prod_type]
    have hh (x : P) : eq ab x ↔
        path x ⟨ab.1,by omega⟩=path x ⟨ab.1+ab.2,by omega⟩ :=
      ⟨fun h=>h.choose_spec,fun h=>⟨hij,h⟩⟩
    simp only [hh,w,path]
    exact (le_abs_self _).trans H
  have H := effective_closed_repeat_bonferroni_mass (univ : Finset P) L w
    (fun x _=>hw x) eq (show 0≤B by unfold B;positivity) (fun ab hab=>by
      refine le_trans (le_of_eq ?_) (hPair ab hab)
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : eq ab x
      · rw [ite_eq_left hx,ite_eq_left hx]
      · rw [ite_eq_right hx,ite_eq_right hx])
  rw [Fintype.sum_prod_type] at H
  simp only [←hEq,w,path,Nat.cast_add,Nat.cast_one] at H
  exact H

#print axioms effective_proxy_static_repeat_all_payment
end
end JSP960.TrueFourCycle
