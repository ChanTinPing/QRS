module

public import CriticalQueryTrueResidualRootSizeMoment
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- Exact source-to-root disintegration for a uniform fixed-size sample.
A sum over all selected roots equals sample size times the average of
the rooted conditional slice. -/
theorem forest_slice_sum_selected_roots (R : Finset V) (k : ℕ) (hk : k+1≤R.card)
    (f : Finset V→V→ℝ) :
    sliceMean R (k+1) (fun S=>∑ v∈S,f S v) =
      ((k+1:ℕ):ℝ)/(R.card:ℝ)*(∑ v∈R,sliceMean (R.erase v) k (fun S=>f (insert v S) v)) := by
  classical
  let U := R.powersetCard (k+1)
  have hNorm : 0<((R.card.choose (k+1)):ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hR : 0<R.card := by omega
  let b := ((R.card-1).choose k:ℝ)
  have hbp : 0<b := by
    unfold b
    exact_mod_cast Nat.choose_pos (by omega : k≤R.card-1)
  have hFact : (R.card:ℝ)*b=((R.card.choose (k+1)):ℝ)*((k+1:ℕ):ℝ) := by
    have hh := Nat.succ_mul_choose_eq (R.card-1) k
    rw [show Nat.succ (R.card-1)=R.card by omega] at hh
    unfold b
    exact_mod_cast hh
  have hSwap : (∑ S∈U,∑ v∈S,f S v)=∑ v∈R,∑ S∈U.filter (fun S=>v∈S),f S v := by
    calc
      _ = ∑ S∈U,∑ v∈R,if v∈S then f S v else 0 := by
        apply sum_congr rfl
        intro S hS
        rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powersetCard.mp hS).1]
      _ = _ := by rw [sum_comm]; simp only [sum_filter]
  have hB (v : V) (hv : v∈R) :
      (∑ S∈U.filter (fun S=>v∈S),f S v)=∑ T∈(R.erase v).powersetCard k,f (insert v T) v := by
    symm
    apply sum_bij (fun T _=>insert v T)
    · intro T ht
      obtain ⟨hSub,hK⟩ := mem_powersetCard.mp ht
      have hn : v∉T := fun hh=>not_mem_erase v R (hSub hh)
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset hv (hSub.trans (erase_subset _ _)),by rw [card_insert_of_not_mem hn,hK]⟩,
        mem_insert_self _ _⟩
    · intro a ha d hd he
      have hn (T : Finset V) (hT : T∈(R.erase v).powersetCard k) : v∉T :=
        fun hvT=>not_mem_erase v R ((mem_powersetCard.mp hT).1 hvT)
      simpa only [erase_insert (hn a ha),erase_insert (hn d hd)] using congrArg (fun S=>S.erase v) he
    · intro S hS
      obtain ⟨hS,hvS⟩ := mem_filter.mp hS
      obtain ⟨hSub,hK⟩ := mem_powersetCard.mp hS
      refine ⟨S.erase v,mem_powersetCard.mpr ⟨?_,?_⟩,insert_erase hvS⟩
      · intro x hx
        exact mem_erase.mpr ⟨(mem_erase.mp hx).1,hSub (mem_erase.mp hx).2⟩
      · rw [card_erase_of_mem hvS,hK]; omega
    · intro _ _
      rfl
  unfold sliceMean
  rw [hSwap]
  simp_rw [card_powersetCard]
  have hInner : (∑ v∈R, (∑ T∈(R.erase v).powersetCard k,f (insert v T) v)/
      (((R.erase v).card.choose k):ℝ)) =
      (∑ v∈R,∑ S∈U.filter (fun S=>v∈S),f S v)/b := by
    rw [sum_div]
    apply sum_congr rfl
    intro v hv
    rw [card_erase_of_mem hv,←hB v hv]
  rw [hInner]
  field_simp [hNorm.ne',hbp.ne',show (R.card:ℝ)≠0 by exact_mod_cast hR.ne']
  rw [hFact]
  push_cast
  ring

theorem forest_slice_sum_root_bound (R : Finset V) (k : ℕ) (hk : k+1≤R.card)
    (f : Finset V→V→ℝ) (B : ℝ)
    (h : ∀ v∈R,sliceMean (R.erase v) k (fun S=>f (insert v S) v)≤B) :
    sliceMean R (k+1) (fun S=>∑ v∈S,f S v) ≤ ((k+1:ℕ):ℝ)*B := by
  rw [forest_slice_sum_selected_roots R k hk]
  have hR : (0:ℝ)<(R.card:ℝ) := by exact_mod_cast (by omega : 0<R.card)
  have hSum : (∑ v∈R,sliceMean (R.erase v) k (fun S=>f (insert v S) v))≤(R.card:ℝ)*B := by
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum h : _≤∑ _∈R,B)
  exact (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq (by field_simp [hR.ne']; ring)

theorem forest_actual_sampled_root_square_budget [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (k n Δ : ℕ) (hk : k+1≤R.card) (hNz : 1<R.card)
    (hOne : 1≤Δ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1)
    (hLoss : ((n*Δ:ℕ):ℝ)≤δ*((R.card-1:ℕ):ℝ)/4)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hRow : ∀ x,((k:ℝ)/(R.card-1:ℕ))*(∑ y∈neighbors G x,φ y)≤(1-δ)*φ x) :
    sliceMean R (k+1) (fun S=>∑ v∈S,((rootedSampleComponent G S v).card:ℝ)^2)≤
      ((k+1:ℕ):ℝ) * (16384/δ^3+((k:ℝ)+1)^2*((1+δ/8)*Real.exp (-(δ^2/256*(n:ℝ))))) := by
  apply forest_slice_sum_root_bound R k hk
  intro v hv
  exact true_rooted_component_full_second G R v hv k n Δ
    (by rw [card_erase_of_mem hv]; omega) hOne hΔ δ hδ hδ1
    (by rw [card_erase_of_mem hv]; omega)
    (by rw [card_erase_of_mem hv]; exact hLoss) φ hφ
    (by simpa only [card_erase_of_mem hv] using hRow)

end
end JSP960.CriticalQuery.FixedSample

