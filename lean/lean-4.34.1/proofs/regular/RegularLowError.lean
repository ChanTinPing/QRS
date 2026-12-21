module

public import RegularRejected
@[expose] public section

/-! A uniform eventual upper estimate gives a single vanishing sequence
of errors. This allows different comparison windows at different precisions. -/
open Filter Finset Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Marked Equiv Real

theorem error_sequence {l : Filter ℕ} (hl : l ≤ atTop) (Q : ℕ → ℝ → Prop)
    (mono : ∀ n a b, a ≤ b → Q n a → Q n b)
    (bound : ∀ ε > 0, ∀ᶠ n in l, Q n ε) :
    ∃ err : ℕ → ℝ, Tendsto err l (𝓝 0) ∧ ∀ᶠ n in l, Q n (err n) := by
  let S (n : ℕ) := {a : ℝ | 0 ≤ a ∧ Q n a}
  have bd (n) : BddBelow (S n) := ⟨0,fun _ h => h.1⟩
  have pos (n) : 0 ≤ sInf (S n) := Real.sInf_nonneg fun _ h => h.1
  have lim : Tendsto (fun n => sInf (S n)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [bound (ε/2) (half_pos hε)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (pos n)]
    exact (csInf_le (bd n) (show ε/2 ∈ S n from ⟨(half_pos hε).le,hn⟩)).trans_lt
      (half_lt_self hε)
  refine ⟨fun n => sInf (S n) + 1/((n:ℝ)+1), ?_, ?_⟩
  · simpa only [zero_add] using lim.add (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl)
  filter_upwards [bound 1 one_pos] with n hn
  have ne : (S n).Nonempty := ⟨1,zero_le_one,hn⟩
  obtain ⟨a,ha,lt⟩ := exists_lt_of_csInf_lt ne
    (show sInf (S n) < sInf (S n) + 1/((n:ℝ)+1) from lt_add_of_pos_right _ (by positivity))
  exact mono n a _ lt.le ha.2

theorem finite_coordinates {U : Type} [Fintype U]
    (τ : U → U) (turn : Function.Involutive τ) (free : ∀ s, τ s ≠ s) :
    ∃ (m : ℕ) (φ : Fin m × Bool ≃ U), ∀ a b, τ (φ (a,b)) = φ (a,!b) := by
  obtain ⟨A,φ,h⟩ := exists_pair_coordinates τ turn free
  let : Fintype (A × Bool) := Fintype.ofEquiv _ φ.symm
  let : Fintype A := Fintype.ofInjective (fun a : A => (a,true)) (fun _ _ e => congrArg Prod.fst e)
  let e := (Fintype.equivFin A).symm
  exact ⟨_,(prodCongr e (Equiv.refl Bool)).trans φ,fun a b => h (e a) b⟩

theorem average_pack {I : Type} [Fintype I] [DecidableEq I]
    (f g h : Perm I → ℕ) (hpack : ∀ σ, f σ + g σ ≤ h σ)
    (R : ℝ) (hr : 0 < R) :
    permAvg (fun σ => (f σ : ℝ)) / R + permAvg (fun σ => (g σ : ℝ)) / R ≤
      permAvg (fun σ => (h σ : ℝ)) / R := by
  rw [← add_div,permAvg,permAvg,permAvg,← add_div,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum fun σ _ => by exact_mod_cast hpack σ) (by positivity)) hr.le

#print axioms error_sequence
end Response.Regular.PairingLimit.Planted
