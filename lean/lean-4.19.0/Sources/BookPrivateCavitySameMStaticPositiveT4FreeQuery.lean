module

public import BookPrivateCavitySameMStaticPositiveT4FreeGeometry
public import BookPrivateCavitySameMStaticPositiveT4FreeL2
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CriticalQuery.FixedSample JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw Reservoir
open scoped BigOperators Topology Classical
noncomputable section

def t4FinAdj (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) : Fin n→Fin n→Bool :=
  finiteTerminalGraphBool (Equiv.refl (Fin n))
    (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r)

theorem t4_fin_book_query_eq (r n : ℕ) (f : (Bool⊕Fin r) ↪ Fin n)
    (a : ActualRank (physicalCompleteOffers n)) :
    t4BookQuery (t4FinAdj n a) f =
      t4SeedHit (t4BookHostSeed f) (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) a) := by
  classical
  apply Bool.eq_iff_iff.mpr
  have hne (b : Bool) (i : Fin r) : f (.inl b)≠f (.inr i) := fun h=>Sum.noConfusion (f.injective h)
  simp only [t4BookQuery,decide_eq_true_eq,t4FinAdj,finiteTerminalGraphBool,Equiv.refl_apply,
    hne,if_false,t4SeedHit_spec,t4_book_seed_image,image_subset_iff,mem_univ,forall_true_left,Prod.forall,
    List.mem_toFinset]

theorem t4_weightedTest_fullWeight {X : Type*} [Fintype X] [DecidableEq X] (D : OutcomeLaw X) (f : X→Bool) :
    weightedTest (fullWeight D) f=prob D f := by
  rw [prob_eq_fullWeight]
  unfold weightedTest
  apply sum_congr rfl
  intro a _
  cases h : f a <;> simp [h,bit]

theorem t4_book_single_weighted_eq (r n : ℕ) (f : (Bool⊕Fin r)↪Fin n) :
    weightedTest (fullWeight (t4RankN n)) (fun a=>t4BookQuery (t4FinAdj n a) f) =
      t4OriginalPositive n (t4BookHostSeed f) := by
  rw [t4_weightedTest_fullWeight]
  simp only [t4_fin_book_query_eq]
  rfl

theorem t4_book_double_weighted_eq (r n : ℕ) (f g : (Bool⊕Fin r)↪Fin n) :
    weightedTest (fullWeight (t4RankN n)) (fun a=>t4BookQuery (t4FinAdj n a) f && t4BookQuery (t4FinAdj n a) g) =
      t4OriginalPositive n (t4BookHostSeed f∪t4BookHostSeed g) := by
  rw [t4_weightedTest_fullWeight]
  simp only [t4_fin_book_query_eq]
  unfold prob t4OriginalPositive
  apply sum_congr rfl
  intro a _
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp [t4SeedHit_spec,union_subset_iff]

theorem t4_small_host_upper (η : ℝ) (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Finset Edge),2≤F.card → F.card≤12 →
      (∀ e∈F,e∈physicalCompleteGraph n) →
      t4OriginalPositive n F≤(1+η)*(t4Nominal n)^F.card := by
  classical
  let P (k n : ℕ) := 2≤k → k≤12 → ∀ (F : Finset Edge),F.card=k →
      (∀ e∈F,e∈physicalCompleteGraph n) →
      t4OriginalPositive n F≤(1+η)*(t4Nominal n)^k
  have hP (k : ℕ) : ∀ᶠ n : ℕ in atTop, P k n := by
    by_cases hk : 2≤k ∧ k≤12
    · have hRange : ((k:ℝ)+55)*sharedCutEta<1/2 := by
        have hk12 : (k:ℝ)≤12 := by exact_mod_cast hk.2
        norm_num [sharedCutEta]
        linarith
      filter_upwards [t4_uniform_fixed_template_positive k (k+k) hk.1 hRange η hη,
        eventually_ge_atTop (1:ℕ)] with n hn hN _ _ F hF hC
      by_cases hTF : ∀ t : Offer,¬faceEdges t⊆F
      · obtain ⟨labels,hLabel⟩ := t4_choose_support_labels F k hF
        have hUp := (abs_lt.mp (hn F hF hC hTF labels hLabel)).2
        have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
        have hp : 0<(t4Nominal n)^k := by unfold t4Nominal; positivity
        exact ((div_lt_iff₀ hp).mp (by linarith only [hUp])).le
      · push_neg at hTF
        obtain ⟨t,ht⟩ := hTF
        rw [forest_native_template_triangle_zero n F t ht]
        unfold t4Nominal
        positivity
    · exact Eventually.of_forall fun _ h1 h2=>False.elim (hk ⟨h1,h2⟩)
  have hAll := (eventually_all_finset (range 13) (p:=P)).mpr (fun k _=>hP k)
  filter_upwards [hAll] with n hn F h2 h12 hC
  exact hn F.card (mem_range.mpr (by omega)) h2 h12 F rfl hC

def t4FreeB : ℝ := (Real.sqrt 2)⁻¹

theorem t4_free_nominal_pow (n : ℕ) (hn : 0<n) (k : ℕ) :
    (t4Nominal n)^k=t4FreeB^k*(n:ℝ)^(-(k:ℝ)/2) := by
  have h0 : 0<(n:ℝ) := by exact_mod_cast hn
  unfold t4Nominal t4FreeB
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),mul_inv,mul_pow,Real.sqrt_eq_rpow (n:ℝ),
    ←Real.rpow_neg h0.le,←Real.rpow_natCast ((n:ℝ)^(-(1/2:ℝ))),←Real.rpow_mul h0.le]
  congr 2
  ring
end
end JSP960.BookPrivateCavity.SameM
