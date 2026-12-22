module

public import BookPrivateCavitySameMStaticObservedHostRegime
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def staticSiteCodegree (A : V→V→Bool) (e : Sym2 V) : ℕ :=
  (Finset.univ.filter (fun z=>A (physicalU e) z=true ∧ A (physicalV e) z=true)).card

noncomputable def staticBookSum (A : V→V→Bool) (j : ℕ) : ℝ :=
  ∑ e∈(allOffDiagonal : Finset (Sym2 V)), ((staticSiteCodegree A e).choose j:ℝ)

theorem third_bonferroni_choose (c : ℕ) :
    1-(c:ℝ)+(c.choose 2:ℝ)-(c.choose 3:ℝ)≤(if c=0 then 1 else 0) := by
  cases c with
  | zero => norm_num
  | succ c =>
    rw [Nat.choose_succ_succ c 1,Nat.choose_succ_succ c 2,Nat.choose_one_right]
    simp only [Nat.cast_add,Nat.cast_succ,Nat.succ_ne_zero,ite_false]
    linarith only [show (0:ℝ)≤(c.choose 3:ℝ) from Nat.cast_nonneg _]

theorem staticFreeSites_third_Bonferroni (A : V→V→Bool) :
    ((allOffDiagonal : Finset (Sym2 V)).card:ℝ)-staticBookSum A 1+
        staticBookSum A 2-staticBookSum A 3≤(freeFullSites A).card := by
  classical
  let U : Finset (Sym2 V) := allOffDiagonal
  have hpoint (e : Sym2 V) := third_bonferroni_choose (staticSiteCodegree A e)
  have hsum := Finset.sum_le_sum (s:=U) (fun e _=>hpoint e)
  have hi : (∑ e∈U,if staticSiteCodegree A e=0 then (1:ℝ) else 0)=(freeFullSites A).card := by
    rw [←Finset.sum_filter]
    have hF : U.filter (fun e=>staticSiteCodegree A e=0)=freeFullSites A := by
      ext e
      unfold U freeFullSites staticSiteCodegree
      simp only [Finset.mem_filter,Finset.card_eq_zero,Finset.filter_eq_empty_iff,
        Finset.mem_univ,true_implies,not_exists]
    rw [hF]
    simp
  rw [hi] at hsum
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hsum
  unfold staticBookSum
  simp only [Nat.choose_one_right]
  exact hsum

theorem static_allOffDiagonal_card_choose :
    (allOffDiagonal : Finset (Sym2 V)).card=(Fintype.card V).choose 2 := by
  have hEq : (allOffDiagonal:Finset (Sym2 V)) =
      (Finset.univ : Finset V).offDiag.image Sym2.mk.uncurry := by
    ext e
    refine Sym2.inductionOn e fun x y => ?_
    constructor
    · intro h
      have hxy : x≠y := fun he => (Finset.mem_filter.mp h).2 (Sym2.mk_isDiag_iff.mpr he)
      exact Finset.mem_image.mpr ⟨(x,y),by simp [hxy],rfl⟩
    · intro h
      obtain ⟨p,hp,hE⟩ := Finset.mem_image.mp h
      have hxy : p.1≠p.2 := by simpa using hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [←hE]
      exact fun h => hxy (Sym2.mk_isDiag_iff.mp h)
  rw [hEq,Sym2.card_image_offDiag,Finset.card_univ]

theorem staticFreeSites_ge_of_book_budgets (A : V→V→Bool) (hN : 1000≤Fintype.card V)
    (h₁ : staticBookSum A 1≤(2505/10000:ℝ)*(Fintype.card V:ℝ)^2)
    (h₂ : (623/10000:ℝ)*(Fintype.card V:ℝ)^2≤staticBookSum A 2)
    (h₃ : staticBookSum A 3≤(105/10000:ℝ)*(Fintype.card V:ℝ)^2) :
    (3/10:ℝ)*(Fintype.card V:ℝ)^2≤(freeFullSites A).card := by
  let N := Fintype.card V
  let n := (N:ℝ)
  have hn : 1000≤n := by
    change (1000:ℝ)≤(Fintype.card V:ℝ)
    exact_mod_cast hN
  have hL := Nat.pow_le_choose (α:=ℝ) 2 N
  have hp : N+1-2=N-1 := by change 1000≤N at hN; omega
  have hN' : 1≤N := by change 1000≤N at hN; omega
  rw [hp,Nat.cast_sub hN',Nat.cast_one] at hL
  norm_num [Nat.factorial_succ] at hL
  change (n-1)^2/2≤(N.choose 2:ℝ) at hL
  have hNlo : (499/1000:ℝ)*n^2≤(N.choose 2:ℝ) := by
    have hh := mul_nonneg (show 0≤n by linarith) (show 0≤n-1000 by linarith)
    nlinarith only [hL,hh]
  have h := staticFreeSites_third_Bonferroni A
  rw [static_allOffDiagonal_card_choose] at h
  change (3/10:ℝ)*n^2≤_
  change staticBookSum A 1≤(2505/10000:ℝ)*n^2 at h₁
  change (623/10000:ℝ)*n^2≤staticBookSum A 2 at h₂
  change staticBookSum A 3≤(105/10000:ℝ)*n^2 at h₃
  change (N.choose 2:ℝ)-staticBookSum A 1+staticBookSum A 2-staticBookSum A 3≤_ at h
  linarith only [hNlo,h,h₁,h₂,h₃,sq_nonneg n]

end JSP960.BookPrivateCavity.SameM
