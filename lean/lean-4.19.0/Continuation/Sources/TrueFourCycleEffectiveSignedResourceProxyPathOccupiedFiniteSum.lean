module

public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedPairFaceVerts
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookSingleSurvival.AllPairPool
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 6000000 in
/-- The matrix word fibre sums literal roster entries, rather than
using a separately chosen finite law on native cores. No symmetry
factor: the occupied endpoints are ordered. -/
theorem effective_proxy_occupied_finite_word_sum
    {N q k : ℕ} {g : Graph} {D : ℝ} (hD : 0<D)
    (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (hBound : ∀ e∈g.toFinset,e.2<N)
    (hk : 3≤k+2) (hDepth : k+2≤2*q)
    (u : GraphVertex g) (x y : effectivePhysicalSpoke g u) (T : Offer)
    (hx : x.val.val∈faceEdges T) (hy : y.val.val∈faceEdges T)
    (hNe : x.val.val≠y.val.val) (F : (Fin (k+3)↪ℕ)→ℝ) :
    let Physical := {p : Fin (k+3)↪effectivePhysicalSpoke g u //
      p 0=x ∧ p (Fin.last (k+2))=y ∧
      (∀ j : Fin (k+2),effectivePhysicalLink g u D (p j.castSucc) (p j.succ)≠0) ∧
      effectivePhysicalLink g u D (p (Fin.last (k+2))) (p 0)≠0 ∧
      let zs := effectiveProxyStarRecover g u hSort p
      within (conePathVertices u.val zs) g.toFinset⊆conePathCore u.val zs}
    (∑ p : Physical,F (effectiveProxyStarRecover g u hSort p.val)) =
      ∑ xs∈nativeBoundedConeWords N (k+2),
        if (OwnedMarkedCore.cone u.val (k+2) xs).valid T g x.val.val ∧
          coneSpoke u.val xs (Fin.last (k+2))=y.val.val then F xs else 0 := by
  classical
  intro Physical
  let P (xs : Fin (k+3)↪ℕ) : Prop :=
    (OwnedMarkedCore.cone u.val (k+2) xs).valid T g x.val.val ∧
      coneSpoke u.val xs (Fin.last (k+2))=y.val.val
  let A := (nativeBoundedConeWords N (k+2)).filter P
  let B := {xs : Fin (k+3)↪ℕ // (OwnedMarkedCore.cone u.val (k+2) xs).valid T g x.val.val ∧
    coneSpoke u.val xs (Fin.last (k+2))=y.val.val ∧
    OwnedMarkedCore.cone u.val (k+2) xs∈nativeOwnedCoreRoster N q}
  obtain ⟨e,he⟩ := effective_proxy_exact_occupied_pair_equiv hD hSort hBound hk hDepth
    u x y T (effective_proxy_occupied_pair_face_verts hSort T u x y hx hy hNe)
  change Physical≃B at e
  have hA (xs : Fin (k+3)↪ℕ) : xs∈A ↔ P xs ∧
      OwnedMarkedCore.cone u.val (k+2) xs∈nativeOwnedCoreRoster N q := by
    rw [show A=(nativeBoundedConeWords N (k+2)).filter P by rfl,mem_filter]
    constructor
    · rintro ⟨_,hp⟩
      obtain ⟨hv,hx⟩ := actual_induced_cone_vertices_bounded u.val xs hBound
        hp.1.2.2.2.2.1
      exact ⟨hp,native_owned_roster_mem_cone xs hDepth hv hx⟩
    · rintro ⟨hp,_⟩
      obtain ⟨_,hx⟩ := actual_induced_cone_vertices_bounded u.val xs hBound
        hp.1.2.2.2.2.1
      exact ⟨native_bounded_cone_word_mem _ _ xs hx,hp⟩
  let f : B≃↑A :=
    { toFun := fun b=>⟨b.val,(hA b.val).2 ⟨⟨b.property.1,b.property.2.1⟩,b.property.2.2⟩⟩
      invFun := fun a=>let H := (hA a.val).1 a.property; ⟨a.val,H.1.1,H.1.2,H.2⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  calc
    _ = ∑ p : Physical,F ((e.trans f) p).val := by
      apply sum_congr rfl
      intro p _
      exact congrArg F (he p).symm
    _ = ∑ a : ↑A,F a.val := (e.trans f).sum_comp (fun a=>F a.val)
    _ = ∑ xs ∈ A,F xs := by
      change (∑ a ∈ A.attach,F a.val)=_
      exact sum_attach A F
    _ = _ := by
      change (∑ xs ∈ (nativeBoundedConeWords N (k+2)).filter P,F xs)=_
      rw [sum_filter]

#print axioms effective_proxy_occupied_finite_word_sum
end
end JSP960.TrueFourCycle
