module

public import TrueFourCycleRestoreMonomial
public import TrueFourCycleEffectiveOmissionPerturbation
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section

def restoreProbeSlots (W : Finset (Fin 4)) : Finset (Fin 4 ⊕ Unit) :=
  insert (.inr ()) (W.image Sum.inl)

/-- Uniform finite relative calibration keeps every terminal factor, every
    missing-rim center factor, and the integrated chord-tail weight. No
    probability-law construction or path-series perturbation is required. -/
theorem restore_relative_monomial_price
    (W J L : Finset (Fin 4)) (hJW : J⊆W) (hJL : J⊆L)
    (f g : Fin 4 ⊕ Unit→ℝ) (Q c u ε : ℝ)
    (hQ : 0≤Q) (hc : 0≤c) (hcQ : c≤2*Q) (hε : 0≤ε) (hεS : ε≤1/10)
    (hG : ∀ i : Fin 4, 0≤g (.inl i) ∧ g (.inl i)≤1)
    (hJ : ∀ i∈J,g (.inl i)≤Q)
    (hCh : 0≤g (.inr ()) ∧ g (.inr ())≤u)
    (hRel : ∀ i,|f i-g i|≤ε*|g i|) :
    c^(4-J.card)*|(∏ i∈restoreProbeSlots W,f i)-(∏ i∈restoreProbeSlots W,g i)| ≤
      160*ε*c^(4-L.card)*Q^L.card*u := by
  let S := restoreProbeSlots W
  have hS : S.card≤5 := by
    have hW : W.card≤4 := by simpa using card_le_univ W
    have hh := (card_insert_le (.inr ()) (W.image Sum.inl)).trans
      (Nat.add_le_add_right (card_image_le (s:=W)) 1)
    exact hh.trans (by omega)
  have hPos (i : Fin 4⊕Unit) : 0≤g i := by
    cases i with
    | inl i => exact (hG i).1
    | inr i => cases i; exact hCh.1
  have hCast : (S.card:ℝ)≤5 := by exact_mod_cast hS
  have hSmall : (S.card:ℝ)*ε≤1/2 := by nlinarith only [mul_le_mul_of_nonneg_right hCast hε,hεS]
  have hErr := effective_relative_product_error S f g hε hRel
  have hLean := effective_small_product_exponent hε hSmall
  have hErr' : |(∏ i∈S,f i)-(∏ i∈S,g i)|≤10*ε*(∏ i∈S,g i) := by
    have hProdEq : (∏ i∈S,|g i|)=(∏ i∈S,g i) :=
      Finset.prod_congr rfl (fun i _=>abs_of_nonneg (hPos i))
    rw [hProdEq] at hErr
    refine hErr.trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg (fun i _=>hPos i)))
    have hC := mul_le_mul_of_nonneg_right hCast hε
    linarith only [hLean,hC]
  have hW0 : 0≤∏ i∈W,g (.inl i) := prod_nonneg (fun i _=>(hG i).1)
  have hWeight : (∏ i∈S,g i)≤u*Q^J.card := by
    have hNo : (Sum.inr () : Fin 4⊕Unit)∉W.image Sum.inl := by simp
    unfold S restoreProbeSlots
    rw [prod_insert hNo,prod_image (fun _ _ _ _ h=>Sum.inl.inj h)]
    apply mul_le_mul hCh.2 _ hW0 (hCh.1.trans hCh.2)
    rw [←prod_sdiff hJW]
    calc
      _ ≤ 1*Q^J.card := mul_le_mul
        (by
          apply prod_le_one₀
          · intro i _; exact (hG i).1
          · intro i _; exact (hG i).2)
        (by
          calc
            _ ≤ ∏ _i∈J,Q := prod_le_prod₀ (fun i _=>(hG i).1) hJ
            _ = _ := Finset.prod_const _)
        (prod_nonneg (fun i _=>(hG i).1)) (by norm_num)
      _ = _ := one_mul _
  have hCL : L.card≤4 := by simpa using card_le_univ L
  have hCJ := card_le_card hJL
  have hCenter : c^(4-J.card)*Q^J.card≤16*c^(4-L.card)*Q^L.card := by
    rw [show 4-J.card=(4-L.card)+(L.card-J.card) by omega,pow_add]
    have hC := pow_le_pow_left₀ hc hcQ (L.card-J.card)
    have hC' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (pow_nonneg hQ J.card))
      (pow_nonneg hc (4-L.card))
    rw [mul_pow,mul_assoc ((2:ℝ)^(L.card-J.card)),←pow_add,show L.card-J.card+J.card=L.card by omega] at hC'
    rw [mul_assoc (c^(4-L.card))]
    refine hC'.trans ?_
    have hP : (2:ℝ)^(L.card-J.card)≤16 := by
      exact (pow_le_pow_right₀ (by norm_num) (show L.card-J.card≤4 by omega)).trans_eq (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hP (pow_nonneg hQ L.card)) (pow_nonneg hc (4-L.card))]
  calc
    _ ≤ c^(4-J.card)*(10*ε*(u*Q^J.card)) := mul_le_mul_of_nonneg_left
      (hErr'.trans (mul_le_mul_of_nonneg_left hWeight (by positivity))) (pow_nonneg hc _)
    _ = (10*ε*u)*(c^(4-J.card)*Q^J.card) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hCenter (by have hu := hCh.1.trans hCh.2; positivity)).trans_eq (by ring)

end
end JSP960.TrueFourCycle
