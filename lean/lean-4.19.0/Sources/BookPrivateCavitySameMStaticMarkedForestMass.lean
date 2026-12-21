module

public import BookPrivateCavitySameMStaticForestCompositions
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sum over all i seeds, all m-slot compositions of total attachment length L, and
all l ordered marks on the resulting distinct physical tips. -/
theorem actual_marked_forest_mass (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (Base : RowState V) (p : Finset V) (d parity r : ℕ) (uv : Bool)
    (hData : StaticExteriorInput A sym b Base p d)
    (hParity : ∀ S T : RowState V,rowPairEligible d S T→actualCropParityBounds A sym b Base S T p)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hD : ∀x,degreeReal A x≤d)
    (hRoom : r+1+d*d+3*d≤Fintype.card V) (hRoom' : (1/5:ℝ)*(d:ℝ)^2≤r)
    (i m L l : ℕ) :
    let F := fullExposedEdges A sym b
    let R := fullMaskedEdges b
    let N := frozenNeighborhood F
    let z := pinActivityCap (Fintype.card V)
    let M := exactOutsideFullBudget A sym b Base
    let W := ∑ X∈cappedRowStates F uv d parity,rowWeight F R p uv M X
    (∑ S∈(Finset.univ : Finset V).powersetCard i,∑ ks∈lengthCompositions m L,
      ∑ ps∈forestAttachmentRoster N ks S,∑ c∈forestColourRoster N S ps,
      ((forestTouched S ps).card:ℝ)^l*
        (∑ X∈cappedPinnedRows F uv d parity (forestPins S ps c),rowWeight F R p uv M X)) ≤
      ((200*Real.exp 4)*W)*(2*(Fintype.card V:ℝ)*z)^i*
        ((L+1:ℕ):ℝ)^m*((i+L:ℕ):ℝ)^(m+l)*(117/125:ℝ)^L := by
  dsimp only
  let F := fullExposedEdges A sym b
  let R := fullMaskedEdges b
  let N := frozenNeighborhood F
  let z := pinActivityCap (Fintype.card V)
  let M := exactOutsideFullBudget A sym b Base
  let W := ∑ X∈cappedRowStates F uv d parity,rowWeight F R p uv M X
  let C := (200*Real.exp 4)*W
  let E := ((i+L:ℕ):ℝ)^l*(C*(2*z)^i*((i+L:ℕ):ℝ)^m*(117/125:ℝ)^L)
  have hW : 0≤W := Finset.sum_nonneg fun x _=>by unfold rowWeight; positivity
  have hz : 0≤z := by unfold z pinActivityCap; positivity
  have hE : 0≤E := by unfold E C; positivity
  have hfixed (S : Finset V) (hS : S∈(Finset.univ : Finset V).powersetCard i)
      (ks : List ℕ) (hks : ks∈lengthCompositions m L) :
      (∑ ps∈forestAttachmentRoster N ks S,∑ c∈forestColourRoster N S ps,
        ((forestTouched S ps).card:ℝ)^l*
          (∑ X∈cappedPinnedRows F uv d parity (forestPins S ps c),rowWeight F R p uv M X))≤E := by
    have hi := (Finset.mem_powersetCard.mp hS).2
    have hk := (mem_lengthCompositions m L ks).mp hks
    have h := actual_conditional_forest_mass A sym b Base p d parity r uv hData hParity hZ hdLo hdHi hD
       hRoom hRoom' S ks
    have hp (ps : List (List V)) (hps : ps∈forestAttachmentRoster N ks S) :
        (forestTouched S ps).card=i+L := by rw [forestTouched_card N ks S ps hps,hi,hk.2]
    rw [Finset.sum_congr rfl (fun ps hps=>by rw [hp ps hps])]
    simp_rw [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [C,W,F,R,N,M,z,hi,hk.1,hk.2] using h
  have hm : ((lengthCompositions m L).card:ℝ)≤((L+1:ℕ):ℝ)^m := by exact_mod_cast lengthCompositions_card_le m L
  have hS : (((Finset.univ:Finset V).powersetCard i).card:ℝ)≤(Fintype.card V:ℝ)^i := by
    rw [Finset.card_powersetCard,Finset.card_univ]
    exact_mod_cast Nat.choose_le_pow (Fintype.card V) i
  calc
    _ ≤ ∑ S∈(Finset.univ : Finset V).powersetCard i,∑ ks∈lengthCompositions m L,E :=
      Finset.sum_le_sum fun S hS=>Finset.sum_le_sum fun ks hks=>hfixed S hS ks hks
    _ ≤ (Fintype.card V:ℝ)^i*(((L+1:ℕ):ℝ)^m*E) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul hS _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hm hE
    _ = _ := by
      unfold E
      rw [pow_add,mul_pow,mul_pow]
      ring

end JSP960.BookPrivateCavity.SameM
