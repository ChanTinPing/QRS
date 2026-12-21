module

public import BookPrivateCavitySameMStaticSamplePermutation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {L V : Type*} [Fintype L] [Fintype V] [DecidableEq V]

theorem uniform_perm_embedding_marginal (f : L↪V) (v : (L↪V)→ℝ) :
    (∑ e : Equiv.Perm V,v (permImageEmbedding e f))/(Fintype.card (Equiv.Perm V):ℝ)=
      (∑ g : L↪V,v g)/(Fintype.card (L↪V):ℝ) := by
  classical
  let a := ((permEmbeddingFibre f f).card:ℝ)
  have hs (w : (L↪V)→ℝ) :
      (∑ e : Equiv.Perm V,w (permImageEmbedding e f))=a*(∑ g : L↪V,w g) := by
    rw [←Finset.sum_fiberwise (g:=fun e : Equiv.Perm V=>permImageEmbedding e f)]
    have h' (g : L↪V) : (∑ e∈permEmbeddingFibre f g,w (permImageEmbedding e f))=a*w g := by
      have hEq : (∑ e∈permEmbeddingFibre f g,w (permImageEmbedding e f))=
          ∑ _e∈permEmbeddingFibre f g,w g := by
        apply Finset.sum_congr rfl
        intro e he
        unfold permEmbeddingFibre at he
        exact congrArg w (Finset.mem_filter.mp he).2
      rw [hEq]
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [permEmbeddingFibre_card_constant f g f]
    change (∑ g : L↪V,∑ e∈permEmbeddingFibre f g,w (permImageEmbedding e f))=_
    simp_rw [h',Finset.mul_sum]
  have hN := hs (fun _=>1)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hN
  have ha : 0<a := by
    apply Nat.cast_pos.mpr
    apply Finset.card_pos.mpr
    refine ⟨Equiv.refl V,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    ext j
    rfl
  rw [hs v,hN,mul_div_mul_left _ _ ha.ne']

end JSP960.BookPrivateCavity.SameM
