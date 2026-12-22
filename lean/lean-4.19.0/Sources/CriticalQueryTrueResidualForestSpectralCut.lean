module

public import CriticalQueryTrueResidualForestSpectralNoPointwise
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

theorem forest_spectral_cut_square (H : Finset X) (A : X→X→ℝ) (q L : ℝ)
    (hOp : ∀ f : X→ℝ, forestSq H (forestKernelApply H (fun x y=>A x y-q) f)≤
      L^2*forestSq H f)
    (S T : Finset X) (hS : S⊆H) (hT : T⊆H) :
    ((∑ x∈S,∑ y∈T,A x y)-q*(S.card:ℝ)*(T.card:ℝ))^2≤
      L^2*(S.card:ℝ)*(T.card:ℝ) := by
  classical
  let f : X→ℝ := fun x=>if x∈S then 1 else 0
  let g : X→ℝ := fun x=>if x∈T then 1 else 0
  let B := fun x y=>A x y-q
  have hf : forestSq H f=S.card := by
    simp only [forestSq,f,ite_pow,one_pow,zero_pow (by decide : (2:ℕ)≠0)]
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hS]
    simp [nsmul_eq_mul]
  have hg : forestSq H g=T.card := by
    simp only [forestSq,g,ite_pow,one_pow,zero_pow (by decide : (2:ℕ)≠0)]
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hT]
    simp [nsmul_eq_mul]
  have hBe (x : X) : forestKernelApply H B g x=∑ y∈T,B x y := by
    unfold forestKernelApply
    simp only [g,mul_ite,mul_one,mul_zero]
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hT]
  have he : forestInner H f (forestKernelApply H B g)=
      (∑ x∈S,∑ y∈T,A x y)-q*(S.card:ℝ)*(T.card:ℝ) := by
    unfold forestInner
    simp only [f,ite_mul,one_mul,zero_mul,hBe]
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hS]
    simp only [B,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  rw [←he]
  have h := forest_inner_square H f (forestKernelApply H B g)
  rw [hf] at h
  have hG := hOp g
  rw [hg] at hG
  exact h.trans ((mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _)).trans_eq (by ring))

/-- A removed set for which the final cross degree of each removed vertex
is small cannot have intermediate density in a host with signed gap. -/
theorem forest_spectral_small_removed_set [DecidableEq X] (H S : Finset X) (hS : S⊆H)
    (A : X→X→ℝ) (q L : ℝ) (hQ : 0<q)
    (hOp : ∀ f : X→ℝ, forestSq H (forestKernelApply H (fun x y=>A x y-q) f)≤
      L^2*forestSq H f)
    (hSmall : 4*S.card≤H.card)
    (hCross : (∑ x∈S,∑ y∈H\S,A x y)≤(S.card:ℝ)*(q*H.card/2)) :
    (S.card:ℝ)*(q*H.card)^2≤16*L^2*H.card := by
  classical
  let s := (S.card:ℝ)
  let n := (H.card:ℝ)
  by_cases hs : S.card=0
  · rw [hs,Nat.cast_zero,zero_mul]
    positivity
  have hs0 : 0<s := by unfold s; exact_mod_cast Nat.pos_of_ne_zero hs
  have hsN : 4*s≤n := by unfold s n; exact_mod_cast hSmall
  have hn0 : 0≤n := by positivity
  have hT : (H\S).card=H.card-S.card := card_sdiff_of_subset hS
  have hT' : ((H\S).card:ℝ)=n-s := by
    rw [hT,Nat.cast_sub (card_le_card hS)]
  have h := forest_spectral_cut_square H A q L hOp S (H\S) hS sdiff_subset
  rw [hT'] at h
  have hgap : s*(q*n/4)≤q*s*(n-s) - (∑ x∈S,∑ y∈H\S,A x y) := by
    change (∑ x∈S,∑ y∈H\S,A x y)≤s*(q*n/2) at hCross
    have hM := mul_le_mul_of_nonneg_left (show s≤n/4 by linarith) (mul_nonneg hQ.le hs0.le)
    nlinarith only [hM,hCross]
  have hgapSq := pow_le_pow_left₀ (by positivity : 0≤s*(q*n/4)) hgap 2
  have hTotal : (s*(q*n/4))^2≤L^2*s*n := by
    refine hgapSq.trans ?_
    have he : (q*s*(n-s)-(∑ x∈S,∑ y∈H\S,A x y))^2 =
        ((∑ x∈S,∑ y∈H\S,A x y)-q*s*(n-s))^2 := by ring
    rw [he]
    exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self n hs0.le) (by positivity))
  change s*(q*n)^2≤_
  apply (mul_le_mul_iff_right₀ hs0).mp
  linarith only [hTotal,show s*(s*(q*n)^2)=16*(s*(q*n/4))^2 by ring,
    show s*(16*L^2*n)=16*(L^2*s*n) by ring]
end
end JSP960.CriticalQuery.FixedSample
