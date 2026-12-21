module

public import NorthKernelCheck
public import SATDotRayRead
@[expose] public section
open Response.SATSign.Middle.NorthFinite
open Response.SATSign.Middle.NorthFinite.Atom
open Response.SATSign.Middle.NorthFinite.Pack
open Response.SATSign.Middle.NorthFinite.Pack.Batch
namespace NorthCert.Kernel
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option exponentiation.threshold 2400

def ZSpec (M : ℕ → ℕ → ℕ → ℝ) (Z : MomTab) : Prop :=
  ∀ S T : ℕ, S ≤ 120 → T ≤ 120 →
    ∃ F : Fin (S+1) → ℕ, Z S T = reverse lane F ∧ (∀ k, F k ≤ 2^372) ∧
      ∀ k : Fin (S+1), k.val ≤ T →
        M (S-k.val) (T-k.val) (k.val+2) * (grid:ℝ) + bias ≤ (F k:ℝ)

theorem rows_upper (M : ℕ → ℕ → ℕ → ℝ) (Z : MomTab)
    {L R : PairTab} {xs : List ℕ}
    (hL : ∀ s r, s < 96 → r < 96 → L s r = coeff 2 s r)
    (hR : ∀ t l, t < 26 → l < 26 → R t l = coeff 0 t l)
    (hspec : ZSpec M Z)
    (hcheck : allRows (lower L R Z) 0 xs) (hlen : xs.length=2496) :
    ∀ i j : RayIndex, j < i → scaleEta *
       kernelRead M (rayS i) (rayT i) (rayS j) (rayT j) ≤
       decodeZ rayY (matrix xs i j)*weight (rayS i) := by
  intro i j hij
  have hi : i.val < xs.length := by rw [hlen]; exact i.isLt
  have h := allRows_get hcheck i.val hi
  rw [zero_add] at h
  have h' := point_of_lower h j.val hij
  have is : rayS i < 96 := by unfold rayS; omega
  have it : rayT i < 26 := by unfold rayT; omega
  have js : rayS j < 96 := by unfold rayS; omega
  have jt : rayT j < 26 := by unfold rayT; omega
  obtain ⟨F,hF,hf,hm⟩ := hspec (rayS i + rayT i) (rayS j + rayT j) (by omega) (by omega)
  have l := (hL _ _ is js).trans (coeff_eq 2 _ _)
  have r := (hR _ _ it jt).trans (coeff_eq 0 _ _)
  change cell (rayS i) (rayT i) (L (rayS i) (rayS j)) (R (rayT i) (rayT j))
     (Z (rayS i + rayT i) (rayS j + rayT j)) (signedRow xs[i.val] j.val) at h'
  rw [l,r,hF] at h'
  simp only [cell,Bool.and_eq_true,decide_eq_true_eq] at h'
  rw [matrix,List.getElem?_eq_getElem hi,Option.getD_some]
  exact read_compare M _ _ _ _ F (by omega) h'.1 hf hm _ h'.2

#print axioms rows_upper
end NorthCert.Kernel
