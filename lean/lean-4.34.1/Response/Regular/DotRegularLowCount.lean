module

public import Response.Regular.Uniform
public import Response.Regular.DotRegularLowStirling
@[expose] public section

noncomputable section
open scoped Classical
open Equiv Finset Nat
namespace Response.Regular.LowDegree

abbrev Pairing (I : Type*) :=
  {f : I → I // Function.Involutive f ∧ ∀ i, f i ≠ i}

def pairingMap {I J : Type*} (e : I ≃ J) : Pairing I ≃ Pairing J where
  toFun f := ⟨fun j => e (f.val (e.symm j)),
    by intro j; simp [f.property.1 _],
    by intro j h; exact f.property.2 _ (e.injective (h.trans (e.apply_symm_apply j).symm))⟩
  invFun f := ⟨fun i => e.symm (f.val (e i)),
    by intro i; simp [f.property.1 _],
    by intro i h; exact f.property.2 _ (e.symm.injective (h.trans (e.symm_apply_apply i).symm))⟩
  left_inv f := by apply Subtype.ext; funext i; simp
  right_inv f := by apply Subtype.ext; funext i; simp

def pairingFibre {I A : Type*} (c : I → A) :
    {f : Pairing I // ∀ i, c (f.val i) = c i} ≃
      ((a : A) → Pairing {i : I // c i = a}) where
  toFun f a := ⟨fun i => ⟨f.val.val i.val, (f.property i.val).trans i.property⟩,
    by intro i; apply Subtype.ext; exact f.val.property.1 _,
    by intro i h; exact f.val.property.2 _ (congrArg Subtype.val h)⟩
  invFun f := ⟨⟨fun i => (f (c i)).val ⟨i,rfl⟩ |>.val,
    by
      intro i
      let j := (f (c i)).val ⟨i,rfl⟩
      change ((f (c j.val)).val ⟨j.val,rfl⟩).val = i
      have hj : c j.val = c i := j.property
      have h := (f (c i)).property.1 ⟨i,rfl⟩
      have aux (a : A) (ha : c j.val = a) :
          ((f (c j.val)).val ⟨j.val,rfl⟩).val = ((f a).val ⟨j.val,ha⟩).val := by subst a; rfl
      rw [aux (c i) hj]
      exact congrArg Subtype.val h,
    by
      intro i h
      apply (f (c i)).property.2 ⟨i,rfl⟩
      exact Subtype.ext h⟩,
    by intro i; exact ((f (c i)).val ⟨i,rfl⟩).property⟩
  left_inv f := by apply Subtype.ext; apply Subtype.ext; funext i; rfl
  right_inv f := by
    funext a
    apply Subtype.ext
    funext i
    apply Subtype.ext
    obtain ⟨i,rfl⟩ := i
    rfl

theorem pairingFibre_card {I A : Type*} [Fintype I] [Fintype A] (c : I → A) :
    Fintype.card {f : Pairing I // ∀ i,c (f.val i) = c i} =
      ∏ a, Fintype.card (Pairing {i : I // c i = a}) := by
  rw [Fintype.card_congr (pairingFibre c), Fintype.card_pi]


def evenBase (m : ℕ) : Pairing (Fin m × Bool) :=
  ⟨fun u => (u.1,!u.2), by rintro ⟨i,b⟩; cases b <;> rfl,
    by rintro ⟨i,b⟩ eq; cases b <;> cases eq⟩

def matePair {I : Type*} (τ : Pairing I) (σ : Perm I) : Pairing I :=
  ⟨mate τ.val σ, by intro i; simp [mate,τ.property.1 _],
    by intro i h; apply τ.property.2 (σ.symm i); simpa [mate] using congrArg σ.symm h⟩

theorem sum_matchProb {I : Type*} [Fintype I] (τ : Pairing I) :
    (∑ f : Pairing I, matchProb τ.val f.val) = 1 := by
  classical
  simp only [matchProb]
  rw [← Finset.sum_div,Finset.sum_comm]
  have e (σ : Perm I) (f : Pairing I) : (mate τ.val σ = f.val) ↔ matePair τ σ = f :=
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  simp_rw [e]
  have h (σ : Perm I) : (∑ f : Pairing I, (if matePair τ σ = f then (1:ℝ) else 0)) = 1 := by
    simp [eq_comm]
  simp_rw [h]
  simp [Fintype.card_pos.ne']


theorem odd_product (m : ℕ) :
    (∏ i ∈ range m, (2*i+1 : ℕ)) = (2*m-1)‼ := by
  induction m with
  | zero => simp [Nat.doubleFactorial]
  | succ m ih =>
    rw [Finset.prod_range_succ,ih]
    cases m with
    | zero => decide
    | succ m =>
      rw [show 2*(m+1+1)-1 = (2*(m+1)-1)+2 by omega,Nat.doubleFactorial_add_two]
      rw [mul_comm]
      congr 1

theorem doubleFactorial_desc (m : ℕ) :
    (∏ i ∈ range m, (((2*m : ℕ) : ℝ) - (2*(i:ℝ)+1))) = evenPairCount m := by
  rw [evenPairCount_eq_doubleFactorial,← odd_product,Nat.cast_prod,
    ← Finset.prod_range_reflect (fun i => (((2*m : ℕ) : ℝ) - (2*(i:ℝ)+1))) m]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  push_cast [Nat.cast_sub (show j ≤ m-1 by omega), Nat.cast_sub (show 1 ≤ m by omega)]
  ring

theorem pairing_count_eq {I : Type*} [Fintype I] {m : ℕ} (hI : Fintype.card I = 2*m) :
    (Fintype.card (Pairing I) : ℝ) = evenPairCount m := by
  classical
  have hbase : Fintype.card (Fin m × Bool) = 2*m := by simp [mul_comm]
  let e : (Fin m × Bool) ≃ I := Fintype.equivOfCardEq (hbase.trans hI.symm)
  let τ := pairingMap e (evenBase m)
  have prob (f : Pairing I) : matchProb τ.val f.val = (evenPairCount m)⁻¹ := by
    rw [match_uniform τ.property.1 τ.property.2 f.property.1 f.property.2,hI]
    rw [show (2*m)/2 = m by omega,Finset.prod_inv_distrib,doubleFactorial_desc]
  have h := sum_matchProb τ
  simp_rw [prob] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have pos : 0 < evenPairCount m := by unfold evenPairCount; positivity
  rw [← div_eq_mul_inv] at h
  simpa using (div_eq_iff pos.ne').mp h

theorem pairing_card_even {I : Type*} [Fintype I] (f : Pairing I) :
    Even (Fintype.card I) := by
  classical
  obtain ⟨L,nd,cover,_⟩ := orient_pairs f.property.1 f.property.2 univ (by simp)
  have e := congrArg Finset.card cover
  rw [List.toFinset_card_of_nodup nd,ep_size,Finset.card_univ] at e
  exact ⟨L.length,by omega⟩


theorem pairingFibre_empty_of_odd {I A : Type*} [Fintype I] [Fintype A] (c : I → A)
    (a : A) (ha : ¬ Even (Fintype.card {i : I // c i = a})) :
    Fintype.card {f : Pairing I // ∀ i,c (f.val i) = c i} = 0 := by
  let _ : IsEmpty {f : Pairing I // ∀ i,c (f.val i) = c i} :=
    ⟨fun f => ha (pairing_card_even (pairingFibre c f a))⟩
  exact Fintype.card_eq_zero

#print axioms pairingFibre_card
#print axioms pairingFibre_empty_of_odd
#print axioms pairing_count_eq
end Response.Regular.LowDegree