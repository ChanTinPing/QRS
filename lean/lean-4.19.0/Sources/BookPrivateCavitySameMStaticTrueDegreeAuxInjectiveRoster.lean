module

public import BookPrivateCavitySameMStaticTrueDegreeAuxL2Rooted
public import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators Classical
noncomputable section

def degreeAuxRootRoster {L H : Type*} [Fintype L] [Fintype H]
    (root : L) (x : H) : Finset (L→H) := by
  classical
  exact univ.filter fun f=>f root=x ∧ Function.Injective f

theorem mem_degreeAuxRootRoster {L H : Type*} [Fintype L] [Fintype H]
    (root : L) (x : H) (f : L→H) :
    f∈degreeAuxRootRoster root x ↔ f root=x ∧ Function.Injective f := by
  classical
  simp [degreeAuxRootRoster]

theorem degree_aux_root_roster_card {L H : Type*} [Fintype L] [Fintype H]
    (root : L) (x : H) :
    (degreeAuxRootRoster root x).card=(Fintype.card H-1).descFactorial (Fintype.card L-1) := by
  classical
  let A := degreeAuxRootRoster root x
  let L' := {i : L // i≠root}
  let H' := {y : H // y≠x}
  let restrict (f : {f // f∈A}) : L'↪H' := {
    toFun := fun i=>⟨f.1 i.1,fun hi=>i.2 (((mem_degreeAuxRootRoster _ _ _).mp f.2).2
      (hi.trans ((mem_degreeAuxRootRoster _ _ _).mp f.2).1.symm))⟩
    inj' := fun i j hij=>Subtype.ext (((mem_degreeAuxRootRoster _ _ _).mp f.2).2 (congrArg Subtype.val hij)) }
  let extendF (g : L'↪H') (i : L) : H := if h : i=root then x else (g ⟨i,h⟩).1
  have hmem (g : L'↪H') : extendF g∈A := (mem_degreeAuxRootRoster _ _ _).mpr (by
    refine ⟨by simp [extendF],?_⟩
    intro i j hEq
    by_cases hi : i=root <;> by_cases hj : j=root
    · exact hi.trans hj.symm
    · have hh := (g ⟨j,hj⟩).2
      simp [extendF,hi,hj] at hEq
      exact False.elim (hh hEq.symm)
    · have hh := (g ⟨i,hi⟩).2
      simp [extendF,hi,hj] at hEq
      exact False.elim (hh hEq)
    · simp only [extendF,dite_eq_right hi,dite_eq_right hj] at hEq
      exact congrArg Subtype.val (g.injective (Subtype.ext hEq)))
  let equiv : {f // f∈A} ≃ (L'↪H') := {
    toFun := restrict
    invFun := fun g=>⟨extendF g,hmem g⟩
    left_inv := by
      intro f
      apply Subtype.ext
      funext i
      by_cases hi : i=root
      · subst i
        exact (dite_eq_left rfl).trans ((mem_degreeAuxRootRoster _ _ _).mp f.2).1.symm
      · exact dite_eq_right hi
    right_inv := by
      intro g
      apply Function.Embedding.ext
      intro i
      apply Subtype.ext
      exact dite_eq_right i.2 }
  have hl : Fintype.card L'=Fintype.card L-1 := by
    dsimp [L']
    rw [Fintype.card_subtype_compl]
    let : Unique {z : L // z=root} := ⟨⟨⟨root,rfl⟩⟩,fun z=>Subtype.ext z.2⟩
    rw [Fintype.card_unique (α:={z:L // z=root})]
  have hh : Fintype.card H'=Fintype.card H-1 := by
    dsimp [H']
    rw [Fintype.card_subtype_compl]
    let : Unique {z : H // z=x} := ⟨⟨⟨x,rfl⟩⟩,fun z=>Subtype.ext z.2⟩
    rw [Fintype.card_unique (α:={z:H // z=x})]
  change A.card=_
  rw [←Fintype.card_coe,Fintype.card_congr equiv,Fintype.card_embedding_eq,hl,hh]

theorem degree_aux_descFactorial_half (N v : ℕ) (hN : 0<N) (hv : v≤N)
    (hSmall : 2*v*v≤N) : (N:ℝ)^v≤2*((N-1).descFactorial v:ℕ) := by
  have hN0 : 0<(N:ℝ) := by exact_mod_cast hN
  have hv' : (v:ℝ)≤N := by exact_mod_cast hv
  have hHalf : (1:ℝ)/2≤1-(v:ℝ)*((v:ℝ)/N) := by
    have hu : (2:ℝ)*(v:ℝ)*(v:ℝ)≤N := by exact_mod_cast hSmall
    have hh : (v:ℝ)*((v:ℝ)/N)≤1/2 := by
      rw [←mul_div_assoc]
      exact (div_le_iff₀ hN0).mpr (by linarith only [hu])
    linarith
  have hBern := one_add_mul_le_pow (a:= -((v:ℝ)/N)) (by
    have h := (div_le_one hN0).mpr hv'
    linarith) v
  have hPow : (1:ℝ)/2≤(1-(v:ℝ)/N)^v := hHalf.trans (by simpa [sub_eq_add_neg,mul_neg] using hBern)
  have hMul := mul_le_mul_of_nonneg_right hPow (pow_nonneg hN0.le v)
  have hEq : (1-(v:ℝ)/N)*(N:ℝ)=(N:ℝ)-(v:ℝ) := by field_simp [hN0.ne']
  rw [←mul_pow,hEq] at hMul
  have hFact (k : ℕ) (hk : k≤v) : ((N:ℝ)-(v:ℝ))^k ≤ ((N-1).descFactorial k:ℕ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.descFactorial_succ,Nat.cast_mul]
      have hz : k≤N-1 := by omega
      rw [Nat.cast_sub hz,Nat.cast_sub (show 1≤N by omega),Nat.cast_one]
      have hr : (k:ℝ)+1≤v := by exact_mod_cast hk
      have hBase : (N:ℝ)-(v:ℝ)≤(N:ℝ)-1-(k:ℝ) := by linarith only [hr]
      have hProd := mul_le_mul (ih (by omega)) hBase (sub_nonneg.mpr hv')
        (Nat.cast_nonneg (α:=ℝ) ((N-1).descFactorial k))
      simpa only [mul_comm] using hProd
  have hf := hFact v le_rfl
  linarith only [hMul,hf]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
