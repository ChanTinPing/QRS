module

public import CriticalQueryTrueResidualForestActualOriginalRowExponent
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_original_row_physical_omission_gate
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (k D B K : ℕ) (R p d σ a : ℝ)
    (hR : 16≤R) (hN : (H.card:ℝ)=R^2) (hkU : (k:ℝ)≤2*R) (hDU : (D:ℝ)≤2*R)
    (hBU : ((B:ℝ)+1)^2≤4*R^(1/100:ℝ)) (hB : ∀ x∈H,∀ y∈H,y≠x →
      (H.filter (fun z=>G.Adj x z∧G.Adj y z)).card≤B)
    (hD : ∀ x∈H,(H.filter (G.Adj x)).card≤D)
    (hp : 0≤p) (hpU : p≤2/R) (hd : d=p*(H.card:ℝ)) (hdU : d≤2*R)
    (hσ : 0≤σ) (hσU : σ≤a*R) (hCorr : ∀ y∈H,|((H.filter (G.Adj y)).card:ℝ)-d|≤σ)
    (ha : 0<a) (ha1 : a≤1) :
    let E := 16*a*R+1400*(1+(B:ℝ)+(K:ℝ)*((B:ℝ)+1))
    sliceMean H k (fun S=>if ∃ J⊆S,J.card≤K ∧
      ∃ v∈residualClosedHole G H (S\J),
        E≤|(∑ y∈residualClosedHole G H (S\J),forestAdjMatrix G v y)-
          p*((residualClosedHole G H (S\J)).card:ℝ)| then 1 else 0)≤
      (2+2*R^2)*Real.exp (-(a^2/256)*R^(99/100:ℝ)) := by
  dsimp only
  let E := 16*a*R+1400*(1+(B:ℝ)+(K:ℝ)*((B:ℝ)+1))
  let θs := a/(128*R)
  let θr := a/(8*((B:ℝ)+1)^2)
  let ts := a*R^2
  let tr := a*R
  let N₀ := ((H.card-(D+1):ℕ):ℝ)
  have hR0 : 0<R := by linarith only [hR]
  have hR1 : 1≤R := by linarith only [hR]
  have hd0 : 0≤d := hd.symm ▸ mul_nonneg hp (Nat.cast_nonneg _)
  have hDegk : (k:ℝ)+3*(D:ℝ)+1<(H.card:ℝ) := by
    rw [hN]
    nlinarith only [hkU,hDU,mul_le_mul_of_nonneg_right hR hR0.le,hR]
  have hhN : k+3*D+1<H.card := by exact_mod_cast hDegk
  have hRoom : k<H.card-(D+1) := by omega
  have hSmall : 2*D≤H.card-(D+1)-k := by omega
  have hSize : 2*(D+1)≤H.card-k := by omega
  have hN' : N₀=R^2-((D:ℝ)+1) := by
    unfold N₀
    rw [Nat.cast_sub (by omega : D+1≤H.card),Nat.cast_add,Nat.cast_one,hN]
  obtain ⟨hθs,hθr,hcs,hcr,heS,heR⟩ :=
    forest_original_row_exp_choices R k D B a hR1 hkU (Nat.cast_nonneg _) hDU (Nat.cast_nonneg _) ha ha1
  have h0 := forest_actual_hole_all_centered_rows G H k D B K hRoom hSmall hSize hD hB
    p d σ hp hd hCorr θs θr ts tr hθs hθr hcs hcr
  dsimp only at h0
  let es := forestHoleSizeCenterBudget (H.card:ℝ) k D σ
  let er := forestHoleRowCenterBudget (H.card:ℝ) N₀ k D B K d σ
  let E₀ := tr+(K:ℝ)*((B:ℝ)+1)+(D:ℝ)*er+σ+
      p*(ts+(K:ℝ)*((D:ℝ)+1)+(H.card:ℝ)*es)
  have hE : E₀≤E := by
    have hh := forest_original_row_center_scale R k D B K d p σ ts tr (by linarith only [hR])
      (Nat.cast_nonneg _) hkU (Nat.cast_nonneg _) hDU (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hd0 hdU hpU hσ (by unfold ts; positivity)
    dsimp only at hh
    have he : tr+2*ts/R+13*σ+1400*(1+(B:ℝ)+(K:ℝ)*((B:ℝ)+1))≤E := by
      have hts : 2*ts/R=2*a*R := by unfold ts; field_simp; ring
      rw [hts]
      unfold E tr
      linarith only [hσU]
    unfold E₀ er es forestHoleSizeCenterBudget forestHoleRowCenterBudget
    rw [hN',hN]
    exact hh.trans he
  refine le_trans ?_ (h0.trans ?_)
  · apply sliceMean_mono
    intro S
    split
    · rename_i h
      obtain ⟨J,hJ,hJk,x,hx,hxE⟩ := h
      exact le_of_eq (if_pos ⟨J,hJ,hJk,x,hx,hE.trans hxE⟩).symm
    · split <;> norm_num
  · rw [hN]
    refine (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr heS) (by norm_num))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (heR hBU)) (by norm_num))
        (sq_nonneg R))).trans_eq ?_
    ring

#print axioms forest_original_row_physical_omission_gate
end
end JSP960.CriticalQuery.FixedSample
