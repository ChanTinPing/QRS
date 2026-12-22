module

public import CriticalQueryTrueResidualSiteSupersolution
public import CriticalQueryTrueResidualWeightedSlice
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem TrueBFSRun.unseen_retention_pool_lower
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (Δ : ℕ)
    (h1 : 1≤Δ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    {T F : LiveState V} {ys : List (Observation V)} (h : TrueBFSRun G S T ys F) :
    T.unseen.card≤F.unseen.card+ys.length*Δ := by
  induction h with
  | nil => simp
  | cons T U F y ys hy hRun ih =>
    have hNear : T.unseen.card≤U.unseen.card+Δ := by
      cases hy with
      | pop x old hQ born hn hb =>
        have hSub : hostHits G x T.unseen⊆neighbors G x :=
          filter_subset_filter _ (subset_univ _)
        have hD := (card_le_card hSub).trans (hΔ x)
        have hExact := card_sdiff_add_card_eq_card (show hostHits G x T.unseen⊆T.unseen from filter_subset _ _)
        change T.unseen.card≤(T.unseen\hostHits G x T.unseen).card+Δ
        omega
      | restart x hQ hx hd =>
        have hE := card_erase_of_mem (mem_inter.mp hx).2
        change T.unseen.card≤(T.unseen.erase x).card+Δ
        have hN := card_pos.mpr ⟨x,(mem_inter.mp hx).2⟩
        omega
    simp only [List.length_cons,Nat.add_mul,one_mul]
    omega

/-- A genuine finite fixed-sample offspring row pays the Perron
parent potential at any eligible cutoff. A deterministic budget on
consumed host rows is enough: there is no independent Bernoulli
replacement of the retained sample. -/
theorem trueFIFO_parent_potential_at_exact_prefix
    (G : SimpleGraph V) [DecidableRel G.Adj] (R S : Finset V) (hS : S⊆R)
    (Δ : ℕ) (hΔ1 : 1≤Δ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    {F : LiveState V} {ys : List (Observation V)} (hRun : TrueBFSRun G S (initialState R) ys F)
    (hE : sliceMean R S.card (eagerWeight (fun _=>1) ys)≠0)
    (p δ : ℝ) (hp : 0≤p) (hδ : 0≤δ)
    (hRoom : ys.length*Δ<R.card) (hRate : (S.card:ℝ)/(R.card-ys.length*Δ:ℕ)≤p)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hRow : ∀ x,p*(∑ y∈neighbors G x,φ y)≤(1-δ/2)*φ x) (x : V) :
    let f := fun S' => ∏ z∈children G x F.unseen S',(1+δ*φ z/16)
    Real.exp (δ^2/256)*
      (sliceMean R S.card (eagerWeight f ys)/sliceMean R S.card (eagerWeight (fun _=>1) ys))≤
        1+δ*φ x/16 := by
  classical
  dsimp only
  obtain ⟨_,hFeas,hC,_⟩ := actual_fifo_from_initial G S R hS hRun
  have hDen : R.card-ys.length*Δ≤F.unseen.card := by
    have H := hRun.unseen_retention_pool_lower G S Δ hΔ1 hΔ
    change R.card≤F.unseen.card+ys.length*Δ at H
    omega
  have hBase : (0:ℝ)<(R.card-ys.length*Δ:ℕ) := by exact_mod_cast (show 0<R.card-ys.length*Δ by omega)
  have hDenR : ((R.card-ys.length*Δ:ℕ):ℝ)≤(F.unseen.card:ℝ) := by exact_mod_cast hDen
  have hk : (S∩F.unseen).card≤F.unseen.card := card_le_card inter_subset_right
  have hR : (((S∩F.unseen).card:ℝ)/F.unseen.card)≤p := by
    calc
      _ ≤ (S.card:ℝ)/F.unseen.card :=
        div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (show S∩F.unseen⊆S from inter_subset_left)) (by positivity)
      _ ≤ (S.card:ℝ)/(R.card-ys.length*Δ:ℕ) := div_le_div_of_nonneg_left (by positivity) hBase hDenR
      _ ≤ _ := hRate
  have hf (z : V) : 0≤δ*φ z/16 := by have := (hφ z).1; positivity
  have hW := real_FIFO_weighted_birth_posterior G R S.card ys hFeas hE x
    (fun z=>δ*φ z/16) hf p (by rw [hC]; exact hk) (by rw [hC]; exact hR)
  rw [hC] at hW
  dsimp only at hW
  refine (mul_le_mul_of_nonneg_left hW (Real.exp_nonneg _)).trans ?_
  apply le_trans _ (residual_site_mgf_supersolution G p δ hp hδ φ hφ hRow x)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  have hSub : hostHits G x F.unseen⊆neighbors G x := filter_subset_filter _ (subset_univ _)
  simp_rw [show ∀ y,1-p+p*(1+δ*φ y/16)=1+p*(δ*φ y/16) from fun _=>by ring]
  let B := hostHits G x F.unseen
  let f y := 1+p*(δ*φ y/16)
  change (∏ y∈B,f y)≤∏ y∈neighbors G x,f y
  have h1 (y : V) : 1≤f y := le_add_of_nonneg_right (mul_nonneg hp (hf y))
  have hP : 1≤∏ y∈neighbors G x\B,f y := by
    calc
      1 = ∏ y∈neighbors G x\B,(1:ℝ) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _=>zero_le_one) (fun y _=>h1 y)
  calc
    _ ≤ (∏ y∈neighbors G x\B,f y)*(∏ y∈B,f y) :=
      le_mul_of_one_le_left (prod_nonneg (fun y _=>(zero_le_one : (0:ℝ)≤1).trans (h1 y))) hP
    _ = _ := by rw [←prod_union sdiff_disjoint,sdiff_union_of_subset hSub]

end
end JSP960.CriticalQuery.FixedSample
