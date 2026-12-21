module

public import RemovalTerminalLawEarlyTrackingBFLMomentAttachment
@[expose] public section
namespace JSP960.RemovalTerminalLaw
open scoped BigOperators
set_option maxHeartbeats 800000 in
/-- Uniform weighted attachment sum at a fixed exposed host. The
overlap class is actual image overlap, not overlap in an abstract tuple. -/
theorem t4_weighted_template_attachments {L H G : Type*}
    [Fintype L] [Fintype H] [DecidableEq L] [DecidableEq H] [DecidableEq G]
    (R : Finset L) (V : Finset H) (E : Finset (L×L)) (W : Finset G)
    (rho : L→H) (A : Finset (L→H)) (I : (L→H)→(L×L)→G)
    (B : ℕ) (hB : 1≤B) (hV : V.card≤B)
    (p C : ℝ) (hp : 0≤p) (hp' : p≤1)
    (hR : ∀ f∈A,∀ j∈R,f j=rho j)
    (hI : ∀ f∈A,Set.InjOn (I f) ↑E)
    (hOld : ∀ f∈A,∀ e∈E,I f e∈W → f e.1∈V ∧ f e.2∈V)
    (hscale : ∀ D⊆Finset.univ \ R,
      ((Fintype.card H:ℕ):ℝ)^(Finset.univ \ (R∪D)).card *
        p^(E.card-(exposedTestEdges E R D).card)≤C) :
    (∑ f∈A,p^((E.image (I f)) \ W).card)≤
      (2:ℝ)^(Finset.univ \ R).card*(B:ℝ)^(Finset.univ \ R).card*C := by
  classical
  let U : Finset L := Finset.univ \ R
  let P := U.powerset
  let G := exposedFreeMask R V
  let weight f := p^((E.image (I f)) \ W).card
  have Ubound (f : L→H) : G f⊆U := Finset.filter_subset _ _
  have Hmaps : ∀ f∈A,G f∈P := fun f _ =>
    Finset.mem_powerset.mpr (Ubound f)
  rw [←Finset.sum_fiberwise_of_maps_to Hmaps weight]
  calc
    _ ≤ ∑ _D∈P,(B:ℝ)^U.card*C := by
      apply Finset.sum_le_sum
      intro D hDP
      have hsub := Finset.mem_powerset.mp hDP
      let A' := A.filter fun f => G f=D
      let q := E.card-(exposedTestEdges E R D).card
      have hfit : ∀ f∈A',∀ j∈D,f j∈V := by
        intro f hf j hj
        have hd := (Finset.mem_filter.mp hf).2
        exact (Finset.mem_filter.mp (hd.symm ▸ hj : j∈G f)).2
      have hCA := labelled_overlap_card_bound R D V rho A' (fun f hf => hR f (Finset.mem_filter.mp hf).1) hfit
      have hnew : ∀ f∈A',q≤((E.image (I f)) \ W).card := by
        intro f hf
        obtain ⟨hfA,hfD⟩ := Finset.mem_filter.mp hf
        apply overlap_new_resource_lower E _ W (I f) (hI f hfA)
        intro e he hW
        have inc := hOld f hfA e he hW
        have lift (j : L) (hj : f j∈V) : j∈R∪D := by
          by_cases hR : j∈R
          · exact Finset.mem_union_left _ hR
          · have hh : j∈G f :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hR⟩,hj⟩
            exact Finset.mem_union_right _ (hfD ▸ hh)
        exact Finset.mem_filter.mpr ⟨he,lift _ inc.1,lift _ inc.2⟩
      have Hsum := overlap_weight_sum_bound A' (fun f => E.image (I f)) W p hp hp' q _ hnew hCA
      change (∑ f∈A',weight f)≤_
      apply Hsum.trans
      push_cast
      have Hv : (V.card:ℝ)^D.card≤(B:ℝ)^U.card := by
        have H₁ : (V.card:ℝ)≤B := by exact_mod_cast hV
        have H₂ : (1:ℝ)≤B := by exact_mod_cast hB
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) H₁ _).trans
          (pow_le_pow_right₀ H₂ (Finset.card_le_card hsub))
      have Hq := hscale D hsub
      change (V.card:ℝ)^D.card * (Fintype.card H:ℝ)^(Finset.univ \ (R∪D)).card * p^q≤_
      rw [mul_assoc]
      exact mul_le_mul Hv Hq (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hp _)) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      rw [show P.card=2^U.card from Finset.card_powerset U]
      push_cast
      ring_nf
      exact le_rfl


theorem t4_rooted_unbalanced_quotient {L : Type*} [Fintype L] [DecidableEq L]
    (R : Finset L) (E : Finset (L×L)) (n p c : ℝ) (hn : 0<n) (hp : 0<p) (hc : 0<c)
    (hMin : ∀ D⊆Finset.univ \ R,
      c≤n^D.card*p^(exposedTestEdges E R D).card)
    (D : Finset L) (hD : D⊆Finset.univ \ R) :
    n^(Finset.univ \ (R∪D)).card*p^(E.card-(exposedTestEdges E R D).card) ≤
      n^(Finset.univ \ R).card*p^E.card/c := by
  let U : Finset L := Finset.univ \ R
  let s := (exposedTestEdges E R D).card
  have hS : s≤E.card := Finset.card_filter_le _ _
  have hC : (Finset.univ \ (R∪D)).card+D.card=U.card := by
    rw [←Finset.card_sdiff_add_card_eq_card hD]
    congr 2
    ext j
    simp [U,not_or, and_assoc]
  have hQ : n^(Finset.univ \ (R∪D)).card*p^(E.card-s)*(n^D.card*p^s)=n^U.card*p^E.card := by
    rw [show n^(Finset.univ \ (R∪D)).card*p^(E.card-s)*(n^D.card*p^s)=
      (n^(Finset.univ \ (R∪D)).card*n^D.card)*(p^(E.card-s)*p^s) by ring,
      ←pow_add,←pow_add,hC,Nat.sub_add_cancel hS]
  change n^(Finset.univ \ (R∪D)).card*p^(E.card-s)≤n^U.card*p^E.card/c
  apply (le_div_iff₀ hc).mpr
  exact (mul_le_mul_of_nonneg_left (hMin D hD) (by positivity)).trans_eq hQ

end JSP960.RemovalTerminalLaw
