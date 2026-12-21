module

public import ZigzagPosMomWindow
@[expose] public section

/-! Divide the relative moment into two oriented sums by AM–GM.
The leading interaction has two negative local scores. One score
pays for the row sum and the other is averaged by switching. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

variable {n x b k f : ℕ} {P Q : Finset (Block n)} {V V' : Block n}

theorem local_common (pv : ∀ D ∈ P, D ⊆ V) (V' : Block n) (b : ℕ) (T β : ℝ) :
    localScore P (V ∩ V') b T β = localScore P V' b T β := by
  have e : internal P ⊆ inside V := by
    intro e he
    obtain ⟨D,hD,h⟩ := mem_biUnion.mp he
    have u := pv D hD
    obtain ⟨a,c⟩ := mem_product.mp (mem_filter.mp h).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨u a,u c⟩,(mem_filter.mp h).2⟩
  have t : containedTop P (V ∩ V') b = containedTop P V' b := by
    ext D
    simp only [containedTop,mem_filter]
    refine and_congr_right fun h => ⟨fun a => a.trans inter_subset_right,?_⟩
    exact fun a => subset_inter (pv _ (mem_filter.mp h).1) a
  rw [localScore,localScore,t,inside_inter,← inter_assoc,inter_eq_left.mpr e]

theorem crossKernel_swap (P Q : Finset (Block n)) (b : ℕ) (T β : ℝ) :
    crossKernel P Q b T β = crossKernel Q P b T β := by
  unfold crossKernel
  rw [inter_comm (internal P),inter_comm (topBlocks P b)]

def orientedCost (P Q : Finset (Block n)) (V V' : Block n) (x b k f : ℕ) (η : ℝ) :=
  let T := localT x f
  let β := topTilt x k b
  exp (localBase x (V ∩ V').card b f k + η - 2*localScore P V' b T β) *
    crossKernel P Q b T β

theorem leading_factor (pv : ∀ D ∈ P, D ⊆ V) (qv : ∀ D ∈ Q, D ⊆ V') (x b k f : ℕ) (η : ℝ) :
    let T := localT x f
    let β := topTilt x k b
    exp (leadingInteraction P Q V V' b β T + η) =
      exp (localBase x (V ∩ V').card b f k + η - localScore P V' b T β - localScore Q V b T β) *
        crossKernel P Q b T β := by
  intro T β
  have reduce {U W : Block n} {R : Finset (Block n)} (p : ∀ D ∈ R, D ⊆ U) :
      containedTop R (U ∩ W) b = containedTop R W b := by
    ext D
    simp only [containedTop,mem_filter]
    refine and_congr_right fun h => ⟨fun a => a.trans inter_subset_right,?_⟩
    exact fun a => subset_inter (p _ (mem_filter.mp h).1) a
  have hu := reduce (W:=V) qv
  rw [inter_comm] at hu
  unfold leadingInteraction crossKernel localScore localBase
  dsimp only
  rw [hu,reduce pv]
  have pow (j : ℕ) : (2:ℝ)^j = exp (j*log 2) := by rw [exp_natCast_mul,exp_log (by norm_num : (0:ℝ) < 2)]
  rw [pow (internal P ∩ internal Q).card,← exp_add,← exp_add,← exp_add]
  unfold T β
  congr 1
  ring

theorem score_amgm (μ a b : ℝ) :
    2*exp (μ-a-b) ≤ exp (μ-2*a)+exp (μ-2*b) := by
  have e (a : ℝ) : exp (μ-2*a) = exp (μ/2-a)^2 := by
    rw [sq,← exp_add]
    congr 1
    ring
  have c : exp (μ-a-b) = exp (μ/2-a)*exp (μ/2-b) := by
    rw [← exp_add]
    congr 1
    ring
  rw [e,e,c]
  linarith only [sq_nonneg (exp (μ/2-a)-exp (μ/2-b))]

theorem leading_amgm (pv : ∀ D ∈ P, D ⊆ V) (qv : ∀ D ∈ Q, D ⊆ V') (x b k f : ℕ) (η : ℝ) :
    2*exp (leadingInteraction P Q V V' b (topTilt x k b) (localT x f) + η) ≤
      orientedCost P Q V V' x b k f η + orientedCost Q P V' V x b k f η := by
  rw [leading_factor pv qv x b k f η]
  unfold orientedCost
  dsimp only
  rw [inter_comm V' V,crossKernel_swap Q P,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (score_amgm _ _ _) (by unfold crossKernel; positivity)

#print axioms leading_amgm

end Response.Zigzag.Replica.FibreRepair
