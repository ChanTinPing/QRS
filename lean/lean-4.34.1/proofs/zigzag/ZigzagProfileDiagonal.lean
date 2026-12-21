module

public import ZigzagProfileTrials
public import ZigzagLowMomentCutoff
public import ZigzagLowSingleApprox
@[expose] public section

/-! The diagonal of the two-residue bound suffices to cut off
exceptionally heavy terms. No second change of measure is needed. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Residue FibreRepair
variable {n x k b f : ℕ} {P : Finset (Block n)} {V : Block n}

theorem diagonal (h : OnResidue P V x b k f) (hx : 2 ≤ x)
    (hk : 0 < k) (hb : b ≤ x) :
    leadingInteraction P P V V b (topTilt x k b) (f/(ER.pairs x).card) ≤
      f*log 2 + 4*(b:ℝ)^2 + topPoissonMean x k b := by
  have ht : containedTop P V b = topBlocks P b :=
    filter_eq_self.mpr fun A hA => h.sub A (mem_filter.mp hA).1
  have hi : internal P ⊆ inside V := by
    intro e he
    obtain ⟨A,hA,ha⟩ := mem_biUnion.mp he
    obtain ⟨hs,hlt⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨h.sub _ hA (mem_product.mp hs).1,h.sub _ hA (mem_product.mp hs).2⟩,hlt⟩
  have hp : topTilt x k b ^ 2 * expected x b = topPoissonMean x k b := by
    rw [sq,mul_assoc,topTilt_mul_expected hk hb,topTilt,div_mul_cancel₀ _ (by positivity)]
  have xp : (0:ℝ) < x := by positivity
  have hN := pair_count_lower hx
  have hN' : (0:ℝ) < (ER.pairs x).card := lt_of_lt_of_le (by positivity) hN
  have hu : (f:ℝ)^2 / (ER.pairs x).card ≤ 4*(b:ℝ)^2 := by
    calc
      _ ≤ ((x:ℝ)*b)^2/(ER.pairs x).card :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.edge_le 2) hN'.le
      _ ≤ ((x:ℝ)*b)^2/((x:ℝ)^2/4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hN
      _ = _ := by field_simp
  have he : (x.choose 2:ℝ) * ((f:ℝ)/(ER.pairs x).card)^2 = (f:ℝ)^2 / (ER.pairs x).card := by
    have hn : (ER.pairs x).card = x.choose 2 := by
      rw [show ER.pairs x = inside univ by ext; simp [inside,ER.pairs],
        inside_size,card_univ,Fintype.card_fin]
    rw [← hn]
    field_simp
  simp only [leadingInteraction,inter_self,inter_eq_left.mpr hi,h.edges,h.size,
    ht,hp,he]
  linarith only [hu]

#print axioms diagonal
end Response.Zigzag.Replica.Profile
