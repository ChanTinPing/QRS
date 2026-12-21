module

public import BookPrivateCavitySameMReservoirNoncrossMask
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
open Classical
variable {K : Type*} [Fintype K] [DecidableEq K]

theorem mask_all_selected (q : ℝ) (T : Finset K) :
    (∑ b : K→Bool, if ∀ x∈T,b x=true then maskWeight q b else 0)=q^T.card := by
  have hM := maskSubset_marginal q (fun x => x∈T)
    (fun c => if ∀ x,c x=true then (1:ℝ) else 0)
  simp_rw [mul_ite,mul_one,mul_zero] at hM
  have he (b : K→Bool) : (∀ x : {x // x∈T}, b x.1=true) ↔ ∀ x∈T,b x=true :=
    ⟨fun h x hx => h ⟨x,hx⟩, fun h x => h x.1 x.2⟩
  simp_rw [he] at hM
  rw [hM]
  have hh (b : {x // x∈T}→Bool) : (∀ x,b x=true) ↔ b=fun _ => true :=
    ⟨fun h => funext h,fun h x => congrFun h x⟩
  simp_rw [hh]
  rw [Finset.sum_ite_eq']
  simp [maskWeight]

variable {L : Type*} [DecidableEq L]

def maskGroupSuccess (U : Finset L) (group : L→Finset K) (b : K→Bool) : Finset L :=
  U.filter (fun w => ∀ x ∈ group w, b x=true)

omit [DecidableEq L] in
theorem mask_group_tail (U : Finset L) (group : L→Finset K) (q : ℝ)
    (hq : 0≤q) (hq₁ : q≤1) (r k : ℕ)
    (hcard : ∀ x∈U,(group x).card=r) (hdisj : ∀ x∈U,∀ y∈U,x≠y→Disjoint (group x) (group y)) :
    (∑ b : K→Bool, if k≤(maskGroupSuccess U group b).card then maskWeight q b else 0)≤
      (U.card.choose k : ℝ)*q^(r*k) := by
  let f (S : Finset L) (b : K→Bool) := if ∀ x∈ S.biUnion group,b x=true then maskWeight q b else 0
  have hn (S : Finset L) (b : K→Bool) : 0≤f S b := by
    dsimp [f]
    split
    · exact maskWeight_nonneg q hq hq₁ b
    · rfl
  calc
    _ ≤ ∑ b : K→Bool,∑ S∈U.powersetCard k,f S b := by
      refine Finset.sum_le_sum fun b _ => ?_
      split
      · rename_i hk
        obtain ⟨S,hS,hSCard⟩ := Finset.exists_subset_card_eq hk
        have hSU : S⊆U := hS.trans (Finset.filter_subset _ _)
        have hMem := Finset.mem_powersetCard.mpr ⟨hSU,hSCard⟩
        have hGood (x : K) (hx : x∈S.biUnion group) : b x=true := by
          obtain ⟨w,hw,hxw⟩ := Finset.mem_biUnion.mp hx
          exact (Finset.mem_filter.mp (hS hw)).2 x hxw
        have he : f S b=maskWeight q b := if_pos hGood
        rw [←he]
        exact Finset.single_le_sum (fun S _ => hn S b) hMem
      · exact Finset.sum_nonneg fun S _ => hn S b
    _ = ∑ S∈U.powersetCard k,∑ b : K→Bool,f S b := Finset.sum_comm
    _ = _ := by
      calc
        _ = ∑ S∈U.powersetCard k, q^(r*k) := by
          apply Finset.sum_congr rfl
          intro S hS
          obtain ⟨hSU,hSC⟩ := Finset.mem_powersetCard.mp hS
          unfold f
          rw [mask_all_selected]
          have hD : (↑S : Set L).PairwiseDisjoint group := by
            intro x hx y hy hxy
            exact hdisj x (hSU hx) y (hSU hy) hxy
          rw [Finset.card_biUnion hD]
          have h (x : L) (hx : x∈S) : (group x).card=r := hcard x (hSU hx)
          rw [Finset.sum_congr rfl h,Finset.sum_const,hSC]
          simp [nsmul_eq_mul,mul_comm]
        _ = _ := by simp [nsmul_eq_mul,Finset.card_powersetCard]

omit [DecidableEq L] in
theorem mask_group_tail_exp (U : Finset L) (group : L→Finset K) (q : ℝ)
    (hq : 0≤q) (hq₁ : q≤1) (r k : ℕ)
    (hcard : ∀ x∈U,(group x).card=r) (hdisj : ∀ x∈U,∀ y∈U,x≠y→Disjoint (group x) (group y)) :
    (∑ b : K→Bool, if k≤(maskGroupSuccess U group b).card then maskWeight q b else 0)≤
      Real.exp (2*U.card*q^r)/(2:ℝ)^k := by
  have h := mask_group_tail U group q hq hq₁ r k hcard hdisj
  refine h.trans ?_
  have hpow := Nat.choose_le_pow_div (α:=ℝ) k U.card
  have hterm : (2*(U.card:ℝ)*q^r)^k/(k.factorial:ℝ)≤Real.exp (2*U.card*q^r) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0≤2*(U.card:ℝ)*q^r by positivity) (k+1)
    exact (Finset.single_le_sum (f:=fun i => (2*(U.card:ℝ)*q^r)^i/(i.factorial:ℝ))
      (fun _ _ => by positivity) (by simp : k∈Finset.range (k+1))).trans hsum
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((U.card:ℝ)^k/(k.factorial:ℝ))*q^(r*k)*(2:ℝ)^k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
    _ = (2*(U.card:ℝ)*q^r)^k/(k.factorial:ℝ) := by rw [mul_pow,mul_pow,pow_mul]; ring
    _ ≤ _ := hterm

end JSP960.BookPrivateCavity.SameM.Reservoir

