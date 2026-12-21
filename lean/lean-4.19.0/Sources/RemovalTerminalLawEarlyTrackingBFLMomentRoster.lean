module

public import RemovalTerminalLawEarlyTrackingBFLQuotientCopies
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open scoped BigOperators

/-- Counting labelled overlap partitions: roots are fixed, collided
labels can use only the finite exposed support; others may use any
host label. Injectivity/live-edge tests need not be relaxed when
applying this upper bound. -/
theorem labelled_overlap_card_bound {L H : Type*} [Fintype L] [Fintype H]
    [DecidableEq L] [DecidableEq H] (R C : Finset L) (V : Finset H)
    (rho : L→H) (A : Finset (L→H))
    (hR : ∀ f∈A,∀ i∈R,f i=rho i)
    (hC : ∀ f∈A,∀ i∈C,f i∈V) :
    A.card≤V.card^C.card*(Fintype.card H)^(Finset.univ \ (R∪C)).card := by
  classical
  let U : Finset L := Finset.univ \ (R∪C)
  let enc (f : {f // f∈A}) : ({i // i∈C}→{v // v∈V})×({i // i∈U}→H) :=
    (fun i => ⟨f.1 i.1,hC f.1 f.2 i.1 i.2⟩,fun i => f.1 i.1)
  have hi : Function.Injective enc := by
    intro f g hg
    apply Subtype.ext
    funext i
    by_cases hir : i∈R
    · rw [hR f.1 f.2 i hir,hR g.1 g.2 i hir]
    · by_cases hic : i∈C
      · exact congrArg Subtype.val (congrFun (congrArg Prod.fst hg) ⟨i,hic⟩)
      · have hu : i∈U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simp [hir,hic]⟩
        exact congrFun (congrArg Prod.snd hg) ⟨i,hu⟩
  have HC := Fintype.card_le_of_injective enc hi
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,U] using HC

/-- Previously seen resource edges can only be charged where both of
their old labels land in exposed support. Other old edges in that mask
need not actually be present: their full allowance is a safe upper bound. -/
theorem overlap_new_resource_lower {L H : Type*} [DecidableEq L] [DecidableEq H]
    (E I : Finset L) (S : Finset H) (f : L→H)
    (hf : Set.InjOn f ↑E) (hseen : ∀ e∈E,f e∈S → e∈I) :
    E.card-I.card≤((E.image f) \ S).card := by
  have hsub : (E \ I).image f⊆E.image f \ S := by
    intro u hu
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨heE,heI⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem f heE,fun hs => heI (hseen e heE hs)⟩
  have H := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (by
    intro e he e' he'
    exact hf (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp he').1)] at H
  have Ha := Finset.card_sdiff_add_card_inter E I
  have Hb : (E∩I).card≤I.card := Finset.card_le_card Finset.inter_subset_right
  omega

/-- One overlap cell costs no more than its labelled count times the
scale for exactly the unseen edges. -/
theorem overlap_weight_sum_bound {I H : Type*} [DecidableEq H]
    (A : Finset I) (S : I→Finset H) (W : Finset H) (p : ℝ) (hp : 0≤p) (hp' : p≤1)
    (e K : ℕ) (he : ∀ f∈A,e≤(S f \ W).card) (hA : A.card≤K) :
    (∑ f∈A,p^(S f \ W).card)≤(K:ℝ)*p^e := by
  calc
    _ ≤ ∑ _f∈A,p^e := Finset.sum_le_sum fun f hf => pow_le_pow_of_le_one hp hp' (he f hf)
    _ = (A.card:ℝ)*p^e := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (pow_nonneg hp _)

end JSP960.RemovalTerminalLaw
