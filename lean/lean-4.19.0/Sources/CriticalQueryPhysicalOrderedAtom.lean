module

public import CriticalQueryPhysicalOrderedDraw
public import Mathlib.Data.Nat.Choose.Basic
@[expose] public section

/-! The ordered drawing mass is a constant on every admissible ordered
tuple; conditioning that tuple only through its image keeps a uniform
permutation of the image, not a sorted tuple. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def orderedDrawAdmissible (U : Finset V) :
    (m : ℕ)→Path (Option V) m→Prop
  | 0,_ => True
  | m+1,w => match w.1 with
    | none => False
    | some x => x∈U ∧ orderedDrawAdmissible (U.erase x) m w.2

local instance (U : Finset V) (m : ℕ) (w : Path (Option V) m) :
    Decidable (orderedDrawAdmissible U m w) := Classical.propDecidable _

theorem ordered_draw_atom (U : Finset V) (m : ℕ) (h : m≤U.card)
    (w : Path (Option V) m) :
    (trueUniformOrderedDraw m U h).mass w=
      if orderedDrawAdmissible U m w then 1/(U.card.descFactorial m:ℝ) else 0 := by
  classical
  induction m generalizing U with
  | zero => cases w; simp [trueUniformOrderedDraw,nilLaw,orderedDrawAdmissible]
  | succ m ih =>
    let Q := mapLaw (uniformRootLaw U (card_pos.mp (Nat.zero_lt_succ m |>.trans_le h))) some
    obtain ⟨a,z⟩:=w
    rw [trueUniformOrderedDraw]
    change Q.mass a * _ = _
    cases a with
    | none =>
      rw [show Q.mass none = 0 from uniformRootLaw_some_support U _ none]
      simp [orderedDrawAdmissible]
    | some x =>
      rw [show Q.mass (some x)=if x∈U then 1/(U.card:ℝ) else 0 from
        uniformRootLaw_some_support U _ (some x)]
      by_cases hx : x∈U
      · simp only [ite_eq_left hx]
        have hk : m≤(U.erase x).card := by have e := card_erase_add_one hx; omega
        have hc : U.card=(U.erase x).card+1 := (card_erase_add_one hx).symm
        change (1/(U.card:ℝ))*
          (if hh:x∈U then trueUniformOrderedDraw m (U.erase x) (by
            have e := card_erase_add_one hh
            omega) else dummy (emptyOrderedDraw m)).mass z=
          if orderedDrawAdmissible U (m+1) (some x,z) then 1/(U.card.descFactorial (m+1):ℝ) else 0
        rw [dite_eq_left hx,ih _ hk]
        simp only [orderedDrawAdmissible,hx,true_and]
        by_cases hZ : orderedDrawAdmissible (U.erase x) m z
        · rw [ite_eq_left hZ,ite_eq_left hZ]
          have hMul : U.card.descFactorial (m+1)=U.card*(U.erase x).card.descFactorial m := by
            nth_rw 1 [hc]
            rw [Nat.succ_descFactorial_succ, ←hc]
          rw [hMul,Nat.cast_mul,div_mul_eq_div_div]
          ring
        · simp [hZ]
      · simp [hx,orderedDrawAdmissible]

omit [Fintype V] in
theorem ordered_draw_admissible_geometry (U : Finset V) (m : ℕ) (w : Path (Option V) m)
    (h : orderedDrawAdmissible U m w) :
    (drawnOrderList m w).Nodup ∧ (drawnOrderList m w).length=m ∧ drawnOrderFinset m w⊆U := by
  induction m generalizing U with
  | zero => simp [drawnOrderList,drawnOrderFinset]
  | succ m ih =>
    obtain ⟨a,z⟩:=w
    cases a with
    | none => exact False.elim h
    | some x =>
      obtain ⟨hx,hRest⟩ := h
      obtain ⟨hN,hL,hS⟩ := ih _ _ hRest
      refine ⟨List.nodup_cons.mpr ⟨?_,hN⟩,by simp [drawnOrderList,hL],?_⟩
      · intro hx'
        have H := hS (by rw [drawnOrderFinset_eq_list]; exact List.mem_toFinset.mpr hx')
        exact (mem_erase.mp H).1 rfl
      · intro y hy
        rcases mem_insert.mp hy with rfl|hy
        · exact hx
        · exact erase_subset _ _ (hS hy)

omit [Fintype V] in
theorem ordered_draw_admissible_iff_geometry (U : Finset V) (m : ℕ) (w : Path (Option V) m) :
    orderedDrawAdmissible U m w ↔
      (drawnOrderList m w).Nodup ∧ (drawnOrderList m w).length=m ∧ drawnOrderFinset m w⊆U := by
  refine ⟨ordered_draw_admissible_geometry U m w,?_⟩
  induction m generalizing U with
  | zero => exact fun _=>True.intro
  | succ m ih =>
    obtain ⟨a,z⟩:=w
    cases a with
    | none =>
      intro ⟨_,hL,_⟩
      have hCap : ∀ (j : ℕ) (t : Path (Option V) j),(drawnOrderList j t).length≤j := by
        intro j t
        induction j with
        | zero => simp [drawnOrderList]
        | succ j hj =>
          obtain ⟨a,t'⟩:=t
          cases a
          · exact (hj t').trans (Nat.le_succ j)
          · exact Nat.succ_le_succ (hj t')
      exact False.elim (show False by have H := hCap m z; change (drawnOrderList m z).length=m+1 at hL; omega)
    | some x =>
      intro ⟨hN,hL,hS⟩
      change (x::drawnOrderList m z).Nodup at hN
      change (x::drawnOrderList m z).length=m+1 at hL
      change insert x (drawnOrderFinset m z)⊆U at hS
      change x∈U ∧ orderedDrawAdmissible (U.erase x) m z
      refine ⟨hS (mem_insert_self _ _),ih _ _ ⟨(List.nodup_cons.mp hN).2,by simpa using hL,?_⟩⟩
      intro y hy
      apply mem_erase.mpr
      refine ⟨?_,hS (mem_insert_of_mem hy)⟩
      intro he
      rw [he,drawnOrderFinset_eq_list] at hy
      exact (List.nodup_cons.mp hN).1 (List.mem_toFinset.mp hy)

#print axioms ordered_draw_atom
#print axioms ordered_draw_admissible_iff_geometry
end
end JSP960.CriticalQuery.FixedSample

