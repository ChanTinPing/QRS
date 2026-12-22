module

public import CriticalQueryTrueResidualForestActualHoleMean
public import CriticalQueryTrueResidualForestActualHoleUniform
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_hole_insert_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) (z : V) : residualClosedHole G R (insert z S)⊆residualClosedHole G R S := by
  intro x hx
  obtain ⟨hR,hN,hA⟩ := (mem_residualClosedHole_iff G R (insert z S) x).mp hx
  exact (mem_residualClosedHole_iff G R S x).mpr
    ⟨hR,fun h=>hN (mem_insert_of_mem h),fun y hy=>hA y (mem_insert_of_mem hy)⟩

theorem forest_hole_insert_card_loss (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) (z : V) (D : ℕ) (hD : (R.filter (G.Adj z)).card≤D) :
    (residualClosedHole G R S).card≤(residualClosedHole G R (insert z S)).card+D+1 := by
  let A := residualClosedHole G R S
  let B := residualClosedHole G R (insert z S)
  have hB : B⊆A := forest_hole_insert_subset G R S z
  have hSub : A\B⊆insert z (R.filter (G.Adj z)) := by
    intro x hx
    obtain ⟨hxA,hxB⟩ := mem_sdiff.mp hx
    obtain ⟨hxR,hxN,hNo⟩ := (mem_residualClosedHole_iff G R S x).mp hxA
    by_cases he : x=z
    · exact mem_insert.mpr (Or.inl he)
    · refine mem_insert_of_mem (mem_filter.mpr ⟨hxR,?_⟩)
      by_contra h
      apply hxB
      refine (mem_residualClosedHole_iff G R (insert z S) x).mpr
        ⟨hxR,fun hh=>(mem_insert.mp hh).elim he hxN,?_⟩
      intro y hy hxy
      rcases mem_insert.mp hy with rfl|hy
      · exact h hxy.symm
      · exact hNo y hy hxy
  have h := card_le_card hSub
  rw [card_sdiff_of_subset hB] at h
  have hh := (card_insert_le z (R.filter (G.Adj z))).trans (Nat.add_le_add_right hD 1)
  have hBA := card_le_card hB
  change A.card≤B.card+D+1
  omega

theorem forest_hole_size_swap (G : SimpleGraph V) [DecidableRel G.Adj]
    (R T : Finset V) (x y : V) (D : ℕ) (hx : (R.filter (G.Adj x)).card≤D)
    (hy : (R.filter (G.Adj y)).card≤D) :
    |((residualClosedHole G R (insert x T)).card:ℝ)-
      ((residualClosedHole G R (insert y T)).card:ℝ)|≤(D:ℝ)+1 := by
  have hX := card_le_card (forest_hole_insert_subset G R T x)
  have hY := card_le_card (forest_hole_insert_subset G R T y)
  have ha := forest_hole_insert_card_loss G R T x D hx
  have hb := forest_hole_insert_card_loss G R T y D hy
  have h1 : ((residualClosedHole G R (insert x T)).card:ℝ)≤
      ((residualClosedHole G R (insert y T)).card:ℝ)+(D:ℝ)+1 := by exact_mod_cast hX.trans hb
  have h2 : ((residualClosedHole G R (insert y T)).card:ℝ)≤
      ((residualClosedHole G R (insert x T)).card:ℝ)+(D:ℝ)+1 := by exact_mod_cast hY.trans ha
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

theorem forest_hole_size_tail (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (k D : ℕ) (hk : k≤R.card)
    (hD : ∀ x∈R,(R.filter (G.Adj x)).card≤D)
    (θ t : ℝ) (hθ : 0≤θ) (hθD : θ*((D:ℝ)+1)≤1) :
    let f := fun S=>((residualClosedHole G R S).card:ℝ)
    sliceMean R k (fun S=>if t≤|f S-sliceMean R k f| then 1 else 0)≤
      2*Real.exp ((k:ℝ)*(θ*((D:ℝ)+1))^2-θ*t) :=
  forest_slice_exchange_tail k R hk (fun S=>((residualClosedHole G R S).card:ℝ))
    ((D:ℝ)+1) θ t (by positivity) hθ hθD
    (fun T x y _ hx hy _ _=>forest_hole_size_swap G R T x y D (hD x hx) (hD y hy))

theorem forest_hole_size_exact_mean (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (k : ℕ) :
    sliceMean R k (fun S=>((residualClosedHole G R S).card:ℝ)) =
      ∑ x∈R,(((forestHoleExclusion G R x).card.choose k):ℝ)/(R.card.choose k:ℝ) := by
  classical
  have he (S : Finset V) : ((residualClosedHole G R S).card:ℝ)=
      ∑ x∈R,if x∈residualClosedHole G R S then (1:ℝ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,inter_eq_right.mpr]
    exact sdiff_subset
  simp only [he,sliceMean_sum]
  apply sum_congr rfl
  intro x hx
  rw [forest_hole_survivor_slice G R x hx k (fun _=>1)]
  by_cases h : k≤(forestHoleExclusion G R x).card
  · rw [sliceMean_const _ _ h 1,mul_one]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
    simp

theorem forest_hole_size_omit_lipschitz (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S J : Finset V) (hSR : S⊆R) (D : ℕ)
    (hD : ∀ x∈R,(R.filter (G.Adj x)).card≤D) :
    (residualClosedHole G R S).card≤(residualClosedHole G R (S\J)).card ∧
    (residualClosedHole G R (S\J)).card≤(residualClosedHole G R S).card+J.card*(D+1) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert z J hz ih =>
    rw [card_insert_of_notMem hz]
    by_cases h : z∈S
    · have hzR := hSR h
      have hSet : insert z (S\insert z J)=S\J := by
        ext x
        simp only [mem_insert,mem_sdiff]
        constructor
        · rintro (rfl|⟨hx,hn⟩)
          · exact ⟨h,hz⟩
          · exact ⟨hx,fun hj=>hn (Or.inr hj)⟩
        · rintro ⟨hx,hn⟩
          by_cases hxz : x=z
          · exact Or.inl hxz
          · exact Or.inr ⟨hx,fun h=>h.elim hxz hn⟩
      have hMo := card_le_card (forest_hole_insert_subset G R (S\insert z J) z)
      have hLo := forest_hole_insert_card_loss G R (S\insert z J) z D (hD z hzR)
      rw [hSet] at hMo hLo
      refine ⟨ih.1.trans hMo,?_⟩
      rw [Nat.add_mul,one_mul]
      have hOld := ih.2
      omega
    · have he : S\insert z J=S\J := by
        ext x
        simp only [mem_sdiff,mem_insert]
        constructor
        · exact fun h=>⟨h.1,fun j=>h.2 (Or.inr j)⟩
        · exact fun hh=>⟨hh.1,fun hj=>hj.elim (fun e=>h (e ▸ hh.1)) hh.2⟩
      rw [he]
      refine ⟨ih.1,ih.2.trans ?_⟩
      rw [Nat.add_mul,one_mul]
      omega

theorem forest_hole_size_all_omissions_tail (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (k D K : ℕ) (hk : k≤R.card)
    (hD : ∀ x∈R,(R.filter (G.Adj x)).card≤D)
    (θ t : ℝ) (hθ : 0≤θ) (hθD : θ*((D:ℝ)+1)≤1) :
    let f := fun S=>((residualClosedHole G R S).card:ℝ)
    let μ := sliceMean R k f
    sliceMean R k (fun S=>if ∃ J⊆S,J.card≤K ∧
      t+(K:ℝ)*((D:ℝ)+1)≤|f (S\J)-μ| then 1 else 0)≤
      2*Real.exp ((k:ℝ)*(θ*((D:ℝ)+1))^2-θ*t) := by
  classical
  dsimp only
  refine le_trans ?_ (forest_hole_size_tail G R k D hk hD θ t hθ hθD)
  unfold sliceMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro S hS
  dsimp only
  split
  · rename_i h
    obtain ⟨J,hJS,hJK,hBad⟩ := h
    obtain ⟨hm,ht⟩ := forest_hole_size_omit_lipschitz G R S J (mem_powersetCard.mp hS).1 D hD
    have ht' := ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (D+1) hJK) _)
    let μ := sliceMean R k (fun S=>((residualClosedHole G R S).card:ℝ))
    let a := ((residualClosedHole G R (S\J)).card:ℝ)
    let b := ((residualClosedHole G R S).card:ℝ)
    have hab : b≤a := by dsimp [a,b]; exact_mod_cast hm
    have ha : a≤b+(K:ℝ)*((D:ℝ)+1) := by dsimp [a,b]; exact_mod_cast ht'
    have hA : |a-μ|≤(K:ℝ)*((D:ℝ)+1)+|b-μ| := by
      rw [show a-μ=a-b+(b-μ) by ring]
      exact (abs_add_le _ _).trans (add_le_add_left (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; linarith only [ha]) _)
    change t+(K:ℝ)*((D:ℝ)+1)≤|a-μ| at hBad
    change (1:ℝ) ≤ (if t≤|b-μ| then 1 else 0)
    rw [ite_eq_left (show t≤|b-μ| by linarith only [hBad,hA])]
  · split <;> norm_num

end
end JSP960.CriticalQuery.FixedSample

