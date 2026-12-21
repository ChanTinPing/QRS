module

public import BookPrivateCavitySameMReservoirAdmissible
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E K : Type*} [DecidableEq E]

def SiteReady (Δ n : ℕ) (z : E→ℂ) (b : ℝ) : Prop :=
  ∀ (L : Finset E) (A : Finset K) (C : K→Finset E), L.card≤n → Admissible Δ L A C →
    partition L A C z≠0 ∧ ∀ v∈L, ‖pinnedPartition L A C {v} z/partition L A C z‖≤b

theorem siteReady_pinned_power {Δ n : ℕ} {z : E→ℂ} {b : ℝ}
    (h : SiteReady (K:=K) Δ n z b) (hb : 0≤b)
    (L : Finset E) (A : Finset K) (C : K→Finset E) (J : Finset E)
    (hn : L.card≤n) (hA : Admissible Δ L A C)
    (hsub : J⊆L) (hcomp : Compatible A C J) :
    ‖pinnedPartition L A C J z / partition L A C z‖≤b^J.card := by
  induction J using Finset.induction_on generalizing L A C with
  | empty =>
      rw [pinnedPartition_empty,div_self (h L A C hn hA).1]
      simp
  | @insert v J hv ih =>
      let L' := L.erase v
      let C' := oneConstraints C v
      have hvL : v∈L := hsub (Finset.mem_insert_self _ _)
      have hL' : L'.card≤n := Finset.card_erase_le.trans hn
      have hcomp₁ : Compatible A C {v} := by
        intro k hk hs
        exact hcomp k hk (hs.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
      have hA' : Admissible Δ L' A C' := admissible_one hA v hcomp₁
      have hJ' : J⊆L' := fun j hj => Finset.mem_erase.mpr
        ⟨fun he => hv (he ▸ hj),hsub (Finset.mem_insert_of_mem hj)⟩
      have hcomp' : Compatible A C' J := (compatible_one A C J v).mp hcomp
      have hOld := ih L' A C' hL' hA' hJ' hcomp'
      have hZ := (h L A C hn hA).1
      have hZ' := (h L' A C' hL' hA').1
      have hV := (h L A C hn hA).2 v hvL
      rw [pinnedPartition_single L A C z v hvL] at hV
      rw [pinnedPartition_pin L A C (insert v J) z v hvL (Finset.mem_insert_self _ _),
        Finset.erase_insert hv,Finset.card_insert_of_not_mem hv,pow_succ]
      change ‖z v*pinnedPartition L' A C' J z / partition L A C z‖≤b^J.card*b
      have he : z v*pinnedPartition L' A C' J z / partition L A C z=
          (pinnedPartition L' A C' J z / partition L' A C' z)*
            (z v*partition L' A C' z / partition L A C z) := by
        field_simp [hZ,hZ']
        ring
      rw [he,norm_mul]
      exact mul_le_mul hOld hV (norm_nonneg _) (pow_nonneg hb _)

theorem siteReady_pinned_bound {Δ n : ℕ} {z : E→ℂ} {b : ℝ}
    (h : SiteReady (K:=K) Δ n z b) (hb : 0≤b) (hb₁ : b≤1)
    (L : Finset E) (A : Finset K) (C : K→Finset E) (J : Finset E)
    (hn : L.card≤n) (hA : Admissible Δ L A C) (hJ : J.Nonempty) :
    ‖pinnedPartition L A C J z / partition L A C z‖≤b := by
  by_cases he : J⊆L ∧ Compatible A C J
  · apply (siteReady_pinned_power h hb L A C J hn hA he.1 he.2).trans
    have hcard : 0<J.card := Finset.card_pos.mpr hJ
    rcases Nat.exists_eq_succ_of_ne_zero hcard.ne' with ⟨k,hk⟩
    rw [hk,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ (n:=k) hb hb₁) hb]
  · push_neg at he
    have he' : ¬J⊆L ∨ ¬ Compatible A C J := by tauto
    simp [pinnedPartition_impossible L A C J z he',hb]

end JSP960.BookPrivateCavity.SameM.Reservoir
