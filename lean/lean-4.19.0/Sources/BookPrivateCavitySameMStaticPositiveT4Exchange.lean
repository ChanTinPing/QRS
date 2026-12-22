module


public import BookPrivateCavitySameMStaticPositiveT4Moment
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]

noncomputable def labelledStaticPositiveTest {k : ℕ} (H : Finset (U×U)) (f : U↪(V⊕Bool))
    (G : StaticParityGraphType V k) : Bool := positiveHostHit G.1 (H.map (positiveEdgeEmbedding f))

omit [Fintype U] in
theorem labelledStaticPositiveTest_relabel {k : ℕ} (H : Finset (U×U)) (f : U↪(V⊕Bool))
    (e : Equiv.Perm (V⊕Bool)) (G : StaticParityGraphType V k) :
    labelledStaticPositiveTest H (permImageEmbedding e f) (relabelStaticGraph e G)=
      labelledStaticPositiveTest H f G := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [labelledStaticPositiveTest,positiveHostHit,decide_eq_true_eq]
  constructor
  · intro h edge hE
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hE
    have ht := h (positiveEdgeEmbedding (permImageEmbedding e f) q) (Finset.mem_map.mpr ⟨q,hq,rfl⟩)
    change G.1 (e.symm (e (f q.1))) (e.symm (e (f q.2)))=true at ht
    simpa only [Equiv.symm_apply_apply] using! ht
  · intro h edge hE
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hE
    have ht := h (positiveEdgeEmbedding f q) (Finset.mem_map.mpr ⟨q,hq,rfl⟩)
    change G.1 (e.symm (e (f q.1))) (e.symm (e (f q.2)))=true
    simpa only [Equiv.symm_apply_apply] using! ht

theorem weighted_labelledPositiveTest_constant {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hEx : ∀ e : Equiv.Perm (V⊕Bool), ∀ G,P (relabelStaticGraph e G)=P G)
    (H : Finset (U×U)) (f g : U↪(V⊕Bool)) :
    weightedTest P (labelledStaticPositiveTest H f)=weightedTest P (labelledStaticPositiveTest H g) := by
  classical
  obtain ⟨e,he⟩ := permImageEmbedding_transitive f g
  have h := Equiv.sum_comp (relabelStaticGraphEquiv e) (fun G=>if labelledStaticPositiveTest H g G then P G else 0)
  unfold weightedTest
  change (∑ G,if labelledStaticPositiveTest H g (relabelStaticGraph e G) then P (relabelStaticGraph e G) else 0)=_ at h
  rw [←he] at h ⊢
  simpa only [labelledStaticPositiveTest_relabel,hEx] using h

theorem labelledPositiveTest_exact_average {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hEx : ∀ e : Equiv.Perm (V⊕Bool), ∀ G,P (relabelStaticGraph e G)=P G)
    (H : Finset (U×U)) (f : U↪(V⊕Bool)) :
    weightedTest P (labelledStaticPositiveTest H f) =
      finiteWeightedMean P (literalPositiveCount (fun g G=>labelledStaticPositiveTest H g G))/
        (Fintype.card (U↪(V⊕Bool)):ℝ) := by
  classical
  rw [literalPositiveCount_expectation]
  simp_rw [←weighted_labelledPositiveTest_constant P hEx H f]
  have hn : 0<(Fintype.card (U↪(V⊕Bool)):ℝ) := by
    let : Nonempty (U↪(V⊕Bool)) := ⟨f⟩
    exact_mod_cast Fintype.card_pos
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm, mul_div_cancel_right₀ _ hn.ne']

end JSP960.BookPrivateCavity.SameM

