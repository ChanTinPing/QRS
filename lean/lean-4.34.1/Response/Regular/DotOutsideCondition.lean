module

public import Mathlib.Algebra.BigOperators.Field
public import Response.Regular.Uniform
@[expose] public section

/-! Actual graph-model transfer from any full labelled socket pairing to
uniform simple regular graphs. Simplicity convergence itself is independent. -/

open SimpleGraph Equiv Finset
noncomputable section
open scoped Classical
namespace Response.Regular.DotOuter

def mateHasColouring {n d : ℕ} (k : ℕ) (f : socket n d → socket n d) : Prop :=
  ∃ χ : Fin n → Fin k, ∀ s, χ s.1 ≠ χ (f s).1

theorem mateColouring_iff {n d k : ℕ} {G : SimpleGraph (Fin n)} {f : socket n d → socket n d}
    (h : realizes G f) : mateHasColouring k f ↔ G.Colorable k := by
  constructor
  · rintro ⟨χ,hχ⟩
    refine ⟨Coloring.mk χ ?_⟩
    intro v w vw
    obtain ⟨i,eq⟩ := (h.2.2 _ _).mp vw
    exact eq ▸ hχ (v,i)
  · rintro ⟨χ⟩
    exact ⟨χ,fun s => χ.valid ((h.2.2 _ _).mpr ⟨s.2,rfl⟩)⟩

theorem realizes_injective {n d : ℕ} {G H : SimpleGraph (Fin n)} {f : socket n d → socket n d}
    (g : realizes G f) (h : realizes H f) : G = H := by
  ext v w
  exact (g.2.2 v w).trans (h.2.2 v w).symm

def pairingColourMass {n d : ℕ} (k : ℕ) (τ : socket n d → socket n d) : ℝ :=
  (∑ σ : Perm (socket n d), if mateHasColouring k (mate τ σ) then (1:ℝ) else 0) /
    (Fintype.card (Perm (socket n d)):ℝ)

def pairingSimpleMass {n d : ℕ} (τ : socket n d → socket n d) : ℝ :=
  ∑ G : SimpleGraph (Fin n), graphMass τ G

theorem cdf_le_pairing {n d k : ℕ} {τ : socket n d → socket n d}
    (inv : Function.Involutive τ) (free : ∀ i, τ i ≠ i) :
    cdf d k n ≤ pairingColourMass k τ / pairingSimpleMass τ := by
  have c : cdf d k n =
      (∑ G : SimpleGraph (Fin n), graphMass τ G * (if G.Colorable k then (1:ℝ) else 0)) /
        pairingSimpleMass τ := by
    unfold cdf pairingSimpleMass
    rw [graph_conditioned inv free,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [c]
  unfold pairingColourMass
  have ds : 0 ≤ pairingSimpleMass τ := by
    unfold pairingSimpleMass graphMass
    apply sum_nonneg
    intro G _
    exact div_nonneg (sum_nonneg fun σ _ => by split <;> norm_num) (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ ds
  unfold graphMass
  simp_rw [div_mul_eq_mul_div,sum_mul]
  rw [←sum_div,sum_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun σ _ => ?_
  by_cases col : mateHasColouring k (mate τ σ)
  · rw [ite_eq_left col]
    by_cases real : ∃ G : SimpleGraph (Fin n), realizes G (mate τ σ)
    · obtain ⟨G,hG⟩ := real
      calc
        _ ≤ ∑ H : SimpleGraph (Fin n), if H=G then (1:ℝ) else 0 := by
          apply sum_le_sum
          intro H _
          by_cases hH : realizes H (mate τ σ)
          · rw [ite_eq_left hH,ite_eq_left (realizes_injective hH hG),
              ite_eq_left ((mateColouring_iff hH).mp col),one_mul]
          · simpa [hH] using (show 0 ≤ (if H=G then (1:ℝ) else 0) from by split <;> norm_num)
        _ = _ := by simp
    · simp [show ∀ G, ¬ realizes G (mate τ σ) from fun G g => real ⟨G,g⟩]
  · rw [ite_eq_right col]
    apply sum_nonpos
    intro G _
    by_cases h : realizes G (mate τ σ)
    · simp [h,show ¬ G.Colorable k from fun g => col ((mateColouring_iff h).mpr g)]
    · simp [h]

#print axioms mateColouring_iff
#print axioms cdf_le_pairing
end Response.Regular.DotOuter
