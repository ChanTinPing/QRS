module

public import DotRegularBlueMean
@[expose] public section

/-! Exact partner counts in the uniform blue configuration type,
proved directly by changing labels on the unused sockets. -/
open Finset Equiv
open scoped Classical
noncomputable section
namespace Response.Regular.DotOuter.Blue

variable {n : ℕ}

theorem swapPorts_twice (P : Pairing n) (a b : Port n) :
    swapPorts (swapPorts P a b) a b = P := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change mate (swapPorts (swapPorts P a b) a b) x = mate P x
  simp only [swapPorts_apply,swap_apply_self]

def swapPairEquiv (a b : Port n) : Pairing n ≃ Pairing n where
  toFun P := swapPorts P a b
  invFun P := swapPorts P a b
  left_inv P := swapPorts_twice P a b
  right_inv P := swapPorts_twice P a b

theorem pin_on_unused (a b : Port n) (T : Finset (Port n))
    (H : Pairing n → Prop) [DecidablePred H] (hb : b ∈ T)
    (apart : ∀ x ∈ T, a ≠ x)
    (project : ∀ P, H P → mate P a ∈ T)
    (stable : ∀ u ∈ T, ∀ v ∈ T, ∀ P, H P ↔ H (swapPorts P u v)) :
    #(univ.filter H) = #T * #(univ.filter (fun P => H P ∧ mate P a = b)) := by
  let S := univ.filter H
  have u := card_eq_sum_card_fiberwise (s:=S) (t:=T) (f:=fun P : Pairing n => mate P a)
    (fun P h => project P (mem_filter.mp h).2)
  rw [u]
  apply sum_const_nat
  intro y hy
  apply card_equiv (swapPairEquiv y b)
  intro P
  have hp : H P ↔ H (swapPairEquiv y b P) := stable y hy b hb P
  have ma : mate (swapPairEquiv y b P) a = swap y b (mate P a) := by
    change mate (swapPorts P y b) a = _
    rw [swapPorts_apply,swap_apply_of_ne_of_ne (apart y hy) (apart b hb)]
  have hit : mate P a = y ↔ mate (swapPairEquiv y b P) a = b := by
    constructor
    · intro eq
      rw [ma,eq,swap_apply_left]
    · intro eq
      apply (swap y b).injective
      calc
        _ = mate (swapPairEquiv y b P) a := ma.symm
        _ = b := eq
        _ = swap y b y := (swap_apply_left _ _).symm
  simp only [S,mem_filter,mem_univ,true_and,hp,hit]

theorem first_pin_count {a b : Port n} (ab : a ≠ b) :
    Fintype.card (Pairing n) =
      (2*n-1) * #(univ.filter (fun P : Pairing n => mate P a = b)) := by
  let T : Finset (Port n) := univ.erase a
  have bT : b ∈ T := mem_erase.mpr ⟨ab.symm,mem_univ _⟩
  have h := pin_on_unused a b T (fun _ => True) bT
    (fun y hy => (mem_erase.mp hy).1.symm)
    (fun P _ => mem_erase.mpr ⟨mate_ne P a,mem_univ _⟩)
    (fun _ _ _ _ _ => ⟨fun _ => trivial,fun _ => trivial⟩)
  have c : #T = 2*n-1 := by
    unfold T
    rw [card_erase_of_mem (mem_univ _),card_univ]
    simp [Fintype.card_prod,mul_comm]
  simpa only [filter_true,card_univ,true_and,c] using h

theorem second_pin_count {a b : Port n} (ab : a.1 ≠ b.1) :
    #(univ.filter (fun P : Pairing n => mate P a = b)) =
      (2*n-3) * #(univ.filter (fun P : Pairing n =>
        mate P a = b ∧ mate P (other a) = other b)) := by
  let x := other a
  let y := other b
  let T : Finset (Port n) := ((univ.erase a).erase b).erase x
  have a_b : a ≠ b := fun e => ab (congrArg Prod.fst e)
  have x_b : x ≠ b := fun e => ab (by simpa only [x,other_fst] using congrArg Prod.fst e)
  have y_a : y ≠ a := fun e => ab (by simpa only [y,other_fst] using (congrArg Prod.fst e).symm)
  have y_x : y ≠ x := fun e => ab (by simpa only [x,y,other_fst] using (congrArg Prod.fst e).symm)
  have xt : x ∈ (univ.erase a : Finset (Port n)).erase b :=
    mem_erase.mpr ⟨x_b,mem_erase.mpr ⟨other_ne a,mem_univ _⟩⟩
  have yt : y ∈ T :=
    mem_erase.mpr ⟨y_x,mem_erase.mpr ⟨other_ne b,mem_erase.mpr ⟨y_a,mem_univ _⟩⟩⟩
  have cardT : #T = 2*n-3 := by
    unfold T
    rw [card_erase_of_mem xt,card_erase_of_mem (mem_erase.mpr ⟨a_b.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ]
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm n 2]
    omega
  have apart (u : Port n) (hu : u ∈ T) : x ≠ u := (mem_erase.mp hu).1.symm
  have valid (P : Pairing n) (hp : mate P a = b) : mate P x ∈ T := by
    refine mem_erase.mpr ⟨mate_ne P x,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩⟩
    · intro h
      exact other_ne a ((mate P).injective (h.trans hp.symm))
    · intro h
      exact x_b (((eq_mate_iff P).mpr h).trans hp)
  have stable (u : Port n) (hu : u ∈ T) (v : Port n) (hv : v ∈ T) (P : Pairing n) :
      mate P a = b ↔ mate (swapPorts P u v) a = b := by
    have ua := (mem_erase.mp (mem_erase.mp (mem_erase.mp hu).2).2).1
    have ub := (mem_erase.mp (mem_erase.mp hu).2).1
    have va := (mem_erase.mp (mem_erase.mp (mem_erase.mp hv).2).2).1
    have vb := (mem_erase.mp (mem_erase.mp hv).2).1
    rw [swapPorts_apply,swap_apply_of_ne_of_ne ua.symm va.symm]
    have fixed : swap u v b = b := swap_apply_of_ne_of_ne ub.symm vb.symm
    constructor
    · intro h
      rw [h,fixed]
    · intro h
      exact (swap u v).injective (h.trans fixed.symm)
  simpa only [cardT,x,y] using pin_on_unused x y T (fun P => mate P a = b) yt apart valid stable

theorem clean_avoids_actual (R : Fin n → Fin n → Prop) {d : ℕ}
    (hn : 2*(4*(d+1)+6)+8*(d+3) ≤ n)
    (reddeg : ∀ v, #(univ.filter (R v)) ≤ d)
    (sym : ∀ ⦃i j : Fin n⦄, R i j → R j i) :
    Fintype.card (Pairing n) ≤
      (2*(4*(d+3)+1)^(2*(4*(d+1)+6))) *
        #(univ.filter (fun P : Pairing n => ∀ x, ¬clash R P x)) := by
  have n0 : 0 < n := by omega
  have n1 : 1 < n := by omega
  let a : Port n := (⟨0,n0⟩,false)
  let b : Port n := (⟨1,n1⟩,false)
  have ab : a.1 ≠ b.1 := by
    intro h
    exact (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val h)
  let F₁ := #(univ.filter (fun P : Pairing n => mate P a = b))
  let F₂ := #(univ.filter (fun P : Pairing n => mate P a = b ∧ mate P (other a) = other b))
  have ha := first_pin_count (show a ≠ b from fun e => ab (congrArg Prod.fst e))
  have hb := second_pin_count ab
  change Fintype.card (Pairing n) = (2*n-1)*F₁ at ha
  change F₁ = (2*n-3)*F₂ at hb
  have po₁ : 0 < 2*n-1 := by omega
  have po₂ : 0 < 2*n-3 := by omega
  apply clean_avoids_from_pair_counts R (F₁:=F₁) (F₂:=F₂) hn reddeg sym
  · intro x y xy
    apply Nat.le_of_mul_le_mul_left _ po₁
    rw [← first_pin_count xy,← ha]
  · intro x y xy
    apply Nat.le_of_mul_le_mul_left _ po₂
    rw [← second_pin_count xy,← hb]
    apply Nat.le_of_mul_le_mul_left _ po₁
    rw [← first_pin_count (show x ≠ y from fun e => xy (congrArg Prod.fst e)),← ha]
  · exact ha.ge
  · rw [mul_assoc,← hb,← ha]

#print axioms first_pin_count
#print axioms second_pin_count
#print axioms clean_avoids_actual
end Response.Regular.DotOuter.Blue
