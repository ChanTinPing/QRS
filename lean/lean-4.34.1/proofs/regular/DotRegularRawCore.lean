module

public import DotRegularBadTransfer
public import DotRegularBlueSwitch
@[expose] public section

/-! The uniform permutation of the fixed baseline pairing induces the
unweighted uniform law on actual fixed-point-free involutions. -/
open Finset Equiv SimpleGraph Response.Regular.PairingLimit
open scoped Classical
noncomputable section
namespace Response.Regular.DotOuter

abbrev RawPair (W : Type*) := {p : W → W // Function.Involutive p ∧ ∀ i, p i ≠ i}

variable {W : Type*}

def inPermutation (τ : RawPair W) (σ : Perm W) : RawPair W :=
  ⟨mate τ.val σ,by intro x; simp [mate,τ.property.1 _],
    by intro x h; exact τ.property.2 (σ.symm x) (by simpa [mate] using congrArg σ.symm h)⟩

theorem permutation_law_on_pairings [Fintype W] [DecidableEq W] (τ : RawPair W) (E : RawPair W → Prop) :
    (∑ σ : Perm W, if E (inPermutation τ σ) then (1:ℝ) else 0) / (Fintype.card (Perm W) : ℝ) =
      ((univ.filter E).card : ℝ) / (Fintype.card (RawPair W) : ℝ) := by
  let L : RawPair W → ℝ := fun f => if E f then 1 else 0
  have weighted (w : RawPair W → ℝ) :
      (∑ σ : Perm W, w (inPermutation τ σ)) / (Fintype.card (Perm W) : ℝ) =
        ∑ f : RawPair W, matchProb τ.val f.val * w f := by
    simp only [matchProb,div_mul_eq_mul_div,← sum_div,sum_mul]
    apply congrArg (fun x : ℝ => x / (Fintype.card (Perm W) : ℝ))
    rw [sum_comm]
    apply sum_congr rfl
    intro σ _
    have e (f : RawPair W) : mate τ.val σ = f.val ↔ f = inPermutation τ σ :=
      ⟨fun h => (Subtype.ext h).symm,fun h => congrArg Subtype.val h.symm⟩
    simp [e]
  let C := ∏ i ∈ range (Fintype.card W / 2), ((Fintype.card W : ℝ) - (2*i+1))⁻¹
  have mass (f : RawPair W) : matchProb τ.val f.val = C :=
    match_uniform τ.property.1 τ.property.2 f.property.1 f.property.2
  have all := weighted (fun _ => 1)
  simp only [mass,sum_const,card_univ,nsmul_eq_mul,mul_one] at all
  have nN : (Fintype.card (RawPair W) : ℝ) ≠ 0 := by
    have card := Fintype.card_pos_iff.mpr (show Nonempty (RawPair W) from ⟨τ⟩)
    exact_mod_cast card.ne'
  have c : C = (Fintype.card (RawPair W) : ℝ)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff nN).mpr
    have nz : (Fintype.card (Perm W) : ℝ) ≠ 0 := by positivity
    simpa only [div_self nz,mul_comm] using all.symm
  calc
    _ = ∑ f : RawPair W, matchProb τ.val f.val * L f := weighted L
    _ = _ := by
      simp_rw [mass,c]
      rw [← mul_sum,div_eq_mul_inv,mul_comm ((Fintype.card (RawPair W):ℝ)⁻¹)]
      unfold L
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

def Blue.rawEquiv (n : ℕ) : Blue.Pairing n ≃ RawPair (Blue.Port n) where
  toFun P := ⟨P.val,P.property⟩
  invFun f := ⟨Equiv.ofBijective f.val ⟨f.property.1.injective,f.property.1.surjective⟩,
    f.property⟩
  left_inv P := by
    apply Subtype.ext
    exact Equiv.ext (fun x => rfl)
  right_inv f := by
    apply Subtype.ext
    rfl

@[simp] theorem Blue.rawEquiv_apply {n : ℕ} (P : Blue.Pairing n) (x : Blue.Port n) :
    (Blue.rawEquiv n P).val x = Blue.mate P x := rfl

@[simp] theorem Blue.rawEquiv_symm_apply {n : ℕ} (f : RawPair (Blue.Port n)) (x : Blue.Port n) :
    Blue.mate ((Blue.rawEquiv n).symm f) x = f.val x := rfl


def BadSimple {n d : ℕ} (k : ℕ) (P : RawPair (socket n d)) : Prop :=
  ∃ G : SimpleGraph (Fin n), realizes G P.val ∧ ¬ G.Colorable k

def rawBadProbability {n d : ℕ} (k : ℕ) : ℝ :=
  ((univ.filter (BadSimple (n:=n) (d:=d) k)).card : ℝ) /
    (Fintype.card (RawPair (socket n d)) : ℝ)

#print axioms permutation_law_on_pairings
end Response.Regular.DotOuter
