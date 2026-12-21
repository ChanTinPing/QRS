module

public import TrueFourCycleLongInjectivePhysicalFrameRelative
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Count the original wide retained length cell over its actual
closing types. The global reindexing is proved, not a hypothesis.
Only uniform relative trunk and physical frame bills remain below. -/
theorem longInjective_actual_shape_count_relative
    (N d k B L J a b : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (hB : B≤k) (hJ : k+1+a+b≤J) (hD : J<d) (hOut : L<a∨L<b) (hLong : 2≤a+b)
    (h Deg ε δ : ℝ) (hh : 0<h) (hDeg : 0<Deg) (hε : 0≤ε) (hδ : 0≤δ)
    (hTrunk :
      |((longInjectiveLastBirthRoster (liveProposals (physicalCompleteOffers N) G)
        k e.val none (longInjectiveEdgeEnds e.val)).card:ℝ)-h*(2*h)^k|≤ε*(h*(2*h)^k))
    (fini : ∀ (t : LongInjectivePhysicalCountedTrunk N k G e)
      (q : ↥(longInjectiveActualForkRoles t.pivot.val t.birth.val)),
      Fintype {P : List ℕ×List ℕ // (t.frame hComp hSort q).Paths a b P})
    (hFrame : ∀ (t : LongInjectivePhysicalCountedTrunk N k G e)
      (q : ↥(longInjectiveActualForkRoles t.pivot.val t.birth.val)),
      let C := (@Fintype.card _ (fini t q):ℝ)
      |C-h^(a+b+1)/Deg|≤δ*(h^(a+b+1)/Deg)) :
    let S := longInjectiveActualAllTypeShape N d k B L J a b G base e
      (fun f=>(hSort f.val f.property).le)
    let M := longInjectivePhaseCountPrediction h Deg k a b
    |(S.card:ℝ)-M|≤(ε+δ*(1+ε))*M := by
  classical
  intro S M
  let T := liveProposals (physicalCompleteOffers N) G
  let C := LongInjectivePhysicalCountedTrunk N k G e
  letI : Fintype C :=
    Fintype.ofEquiv _ (longInjective_counted_trunk_equiv (fun _ ht=>(mem_filter.mp ht).2)
      e (hSort _ e.property) k).symm
  let roles (t : C) := longInjectiveActualForkRoles t.pivot.val t.birth.val
  let cnt (t : C) (v : Edge×Edge×ℕ) : ℝ :=
    if H : v∈roles t then (@Fintype.card _ (fini t ⟨v,H⟩):ℝ) else 0
  have hT : |((Finset.univ : Finset C).card:ℝ)-h*(2*h)^k|≤ε*(h*(2*h)^k) := by
    rw [card_univ,Fintype.card_congr (longInjective_counted_trunk_equiv
      (fun _ ht=>(mem_filter.mp ht).2) e (hSort _ e.property) k),Fintype.card_coe]
    exact hTrunk
  have hR (t : C) (_ : t∈Finset.univ) : (roles t).card=6 :=
    longInjective_actual_fork_roles_count _ _ (hSort _ t.pivot.property)
      (mem_faceEdges.mp ((mem_physicalFace G T (fun _ ht=>(mem_filter.mp ht).2) t.birth t.pivot).mp t.inFace))
  have hF (t : C) (_ : t∈Finset.univ) (v : Edge×Edge×ℕ) (hv : v∈roles t) :
      |cnt t v-h^(a+b+1)/Deg|≤δ*(h^(a+b+1)/Deg) := by
    simp only [cnt,dif_pos hv]
    exact hFrame t ⟨v,hv⟩
  have H := longInjective_shape_count_fold (Finset.univ : Finset C) roles cnt
    (h*(2*h)^k) (h^(a+b+1)/Deg) ε δ (by positivity) (by positivity) hε hδ hT hR hF
  letI (t : C) (q : ↥(roles t)) : Fintype {P : List ℕ×List ℕ // (t.frame hComp hSort q).Paths a b P} :=
    fini t q
  let X := LongInjectiveShapeKey N k a b G e hComp hSort
  letI : Fintype X := inferInstanceAs (Fintype (Σ t : C, Σ q : ↥(roles t),
    {P : List ℕ×List ℕ // (t.frame hComp hSort q).Paths a b P}))
  have hN : (S.card:ℝ)=∑ t : C,∑ v∈roles t,cnt t v := by
    rw [←Fintype.card_coe,←Fintype.card_congr
      (longInjective_actual_shape_key_equiv N d k B L J a b G base e hComp hSort hB hJ hD hOut hLong)]
    change (Fintype.card (Σ t : C,Σ q : ↥(roles t),
      {P : List ℕ×List ℕ // (t.frame hComp hSort q).Paths a b P}):ℝ)=_
    simp only [Fintype.card_sigma,Nat.cast_sum]
    apply sum_congr rfl
    intro t _
    rw [Finset.univ_eq_attach]
    have hE (q : ↥(roles t)) :
        (@Fintype.card _ (fini t q):ℝ)=cnt t q.val := by simp [cnt,q.property]
    simp only [hE,Finset.sum_attach]
  have hM : 6*(h*(2*h)^k)*(h^(a+b+1)/Deg)=M := by
    unfold M longInjectivePhaseCountPrediction
    rw [mul_pow]
    have Hexp : h^k*h^(a+b+1)=h^(k+1+a+b) := by rw [←pow_add]; congr 1; omega
    rw [show 6*(h*(2^k*h^k))*(h^(a+b+1)/Deg)=
      (6*h/Deg)*2^k*(h^k*h^(a+b+1)) by ring,Hexp]
  rw [hM,←hN] at H
  exact H

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
