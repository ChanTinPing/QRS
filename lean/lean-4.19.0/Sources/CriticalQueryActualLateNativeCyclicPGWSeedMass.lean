module

public import CriticalQueryActualLateNativeCyclicPGWCanonical
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Poissonization
open scoped Classical
noncomputable section

/-- For each length, permute its cycles and choose a rotation and a
direction independently for each of them. -/
def nativePgwSeedOrderCode {L : ℕ} (j : Fin L→ℕ) :=
  ∀ l : Fin L, Equiv.Perm (Fin (j l)) × (Fin (j l)→Fin (2*(l.val+4)))

instance native_pgw_seed_order_code_fintype {L : ℕ} (j : Fin L→ℕ) :
    Fintype (nativePgwSeedOrderCode j) := inferInstanceAs
      (Fintype (∀ l : Fin L, Equiv.Perm (Fin (j l)) × (Fin (j l)→Fin (2*(l.val+4)))))

theorem native_pgw_seed_order_code_card {L : ℕ} (j : Fin L→ℕ) :
    Fintype.card (nativePgwSeedOrderCode j)=
      ∏ l : Fin L,(j l).factorial*(2*(l.val+4))^(j l) := by
  change Fintype.card (∀ l : Fin L, Equiv.Perm (Fin (j l)) × (Fin (j l)→Fin (2*(l.val+4))))=_
  simp only [Fintype.card_pi,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,
    Fintype.card_fun,Finset.prod_const,Finset.card_univ]

theorem native_pgw_seed_count_mass_with_orbit {r L : ℕ} (μ : ℝ) (hμ : 0≤μ)
    (j : Fin L→Fin r) :
    (nativeCyclicCanonicalCountLaw r L μ hμ).mass (fun l=>some (j l)) *
      (Fintype.card (nativePgwSeedOrderCode (fun l=>(j l).val)):ℝ) =
      Real.exp (-(∑ l : Fin L,nativeCyclicLengthIntensity μ l)) *
        μ^(∑ l : Fin L,(l.val+4)*(j l).val) := by
  rw [native_pgw_seed_order_code_card,Nat.cast_prod]
  change (∏ l : Fin L,Real.exp (-(nativeCyclicLengthIntensity μ l))*
          (nativeCyclicLengthIntensity μ l)^(j l).val/((j l).val.factorial:ℝ))*
      (∏ l : Fin L,(((j l).val.factorial*(2*(l.val+4))^(j l).val:ℕ):ℝ)) =
    _
  push_cast
  rw [←prod_mul_distrib,←sum_neg_distrib,Real.exp_sum,←prod_pow_eq_pow_sum,←prod_mul_distrib]
  apply prod_congr rfl
  intro l _
  have hC : (0:ℝ)<2*((l.val:ℝ)+4) := by positivity
  have hJ : 0<((j l).val.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (j l).val
  unfold nativeCyclicLengthIntensity
  rw [div_pow,pow_mul]
  push_cast
  field_simp [hC.ne',hJ.ne']
  ring_nf
  simp

#print axioms native_pgw_seed_count_mass_with_orbit
end
end JSP960.CriticalQuery.FixedSample

