module

public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedExactFiber
public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedAnchorUnique
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookSingleSurvival.AllPairPool
open scoped Classical
noncomputable section

def effectiveProxyStarRecover (g : Graph) (u : GraphVertex g)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) {L : ℕ}
    (w : Fin (L+1)↪effectivePhysicalSpoke g u) : Fin (L+1)↪ℕ :=
  w.trans ⟨fun f=>offEndpoint u.val f.1.1,
    effective_physical_offendpoint_injective g u hSort⟩

set_option maxHeartbeats 6000000 in
/-- Exact fixed occupied-pair fibre. In the physical extension the
single retained path is globally injective, and the final closing
edge is checked just like the other host edges. The induced
restriction is stated separately. Thus the later matrix sum over
non-simple and non-induced words is not the literal native sum. -/
theorem effective_proxy_exact_occupied_pair_equiv
    {N q k : ℕ} {g : Graph} {D : ℝ} (hD : 0<D)
    (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (hBound : ∀ e∈g.toFinset,e.2<N)
    (hk : 3≤k+2) (hDepth : k+2≤2*q)
    (u : GraphVertex g) (x y : effectivePhysicalSpoke g u) (T : Offer)
    (hSeed : faceVerts T={u.val,offEndpoint u.val x.1.1,offEndpoint u.val y.1.1}) :
    let Native := {xs : Fin (k+3)↪ℕ //
      (OwnedMarkedCore.cone u.val (k+2) xs).valid T g x.val.val ∧
      coneSpoke u.val xs (Fin.last (k+2))=y.val.val ∧
      OwnedMarkedCore.cone u.val (k+2) xs∈nativeOwnedCoreRoster N q}
    let Physical := {p : Fin (k+3)↪effectivePhysicalSpoke g u //
      p 0=x ∧ p (Fin.last (k+2))=y ∧
      (∀ j : Fin (k+2),effectivePhysicalLink g u D (p j.castSucc) (p j.succ)≠0) ∧
      effectivePhysicalLink g u D (p (Fin.last (k+2))) (p 0)≠0 ∧
      let zs := effectiveProxyStarRecover g u hSort p
      within (conePathVertices u.val zs) g.toFinset⊆conePathCore u.val zs}
    ∃ e : Physical≃Native,∀ p : Physical,
      (e p).val=effectiveProxyStarRecover g u hSort p.val := by
  intro Native Physical
  let f : Physical→Native := fun p=>by
    let z := effectiveProxyStarRecover g u hSort p.val
    refine ⟨z,?_⟩
    have hCycle (j : Fin (k+3)) : effectivePhysicalLink g u D (p.val j) (p.val (rimNext j))≠0 := by
      by_cases hj : j.val<k+2
      · let i : Fin (k+2) := ⟨j.val,hj⟩
        have hI : i.castSucc=j := Fin.ext rfl
        have hNext : rimNext i.castSucc=i.succ := by
          unfold rimNext
          rw [dite_eq_left (by have := i.isLt; omega)]; rfl
        rw [←hI,hNext]
        exact p.property.2.2.1 i
      · have hI : j=Fin.last (k+2) := Fin.ext (by
          have h := j.isLt
          simp only [Fin.val_last]
          omega)
        have hNext : rimNext (Fin.last (k+2))=(0:Fin (k+3)) := by
          unfold rimNext
          rw [dite_eq_right (by simp)]; rfl
        rw [hI,hNext]
        exact p.property.2.2.2.1
    let W : effectivePhysicalClosedPath g k D := ⟨u,⟨p.val,hCycle⟩⟩
    have hT : faceVerts T={W.1.val,
        offEndpoint W.1.val (W.2.1 0).1.1,
        offEndpoint W.1.val (W.2.1 (Fin.last (k+2))).1.1} := by
      change faceVerts T={u.val,offEndpoint u.val (p.val 0).1.1,
        offEndpoint u.val (p.val (Fin.last (k+2))).1.1}
      rw [p.property.1,p.property.2.1]
      exact hSeed
    have hFirst : x.val.val=(W.2.1 0).1.1 :=
      (congrArg (fun a : effectivePhysicalSpoke g u=>a.1.1) p.property.1).symm
    have hNoExtra (xs : Fin (k+3)↪ℕ)
        (hLabels : ∀ j,offEndpoint W.1.val (W.2.1 j).1.1=xs j) :
        within (conePathVertices W.1.val xs) g.toFinset⊆conePathCore W.1.val xs := by
      have hEq : xs=z := Function.Embedding.ext fun j=>(hLabels j).symm
      subst xs
      exact p.property.2.2.2.2
    obtain ⟨xs,⟨hLabels,hV,hR⟩,_⟩ := effective_proxy_retained_wheel_fixed_seed_fibre
      W hSort hBound hk hDepth hT hFirst hNoExtra
    have hEq : xs=z := Function.Embedding.ext fun j=>(hLabels j).symm
    subst xs
    have hOpp : coneSpoke u.val z (Fin.last (k+2))=y.val.val := by
      change edge u.val (offEndpoint u.val (p.val (Fin.last (k+2))).1.1)=y.val.val
      rw [p.property.2.1]
      exact (star_edge_offEndpoint u.val y.val.val (hSort _ y.val.property) y.property).1
    exact ⟨hV,hOpp,hR⟩
  have hf (p : Physical) : (f p).val=effectiveProxyStarRecover g u hSort p.val := rfl
  have hInject : Function.Injective f := by
    intro p p' hh
    apply Subtype.ext
    apply Function.Embedding.ext
    intro j
    apply effective_physical_offendpoint_injective g u hSort
    have hH := congrArg (fun z : Native=>z.val j) hh
    exact hH
  have hSurject : Function.Surjective f := by
    intro zs
    obtain ⟨p,hp,hR,hC⟩ := effective_proxy_native_cone_closed_walk u zs.val zs.property.1
    have hRes : effectiveProxyStarRecover g u hSort p=zs.val :=
      Function.Embedding.ext hp
    have hs (j : Fin (k+3)) : coneSpoke u.val zs.val j=(p j).1.1 := by
      rw [coneSpoke,←hp j]
      exact (star_edge_offEndpoint u.val (p j).1.1 (hSort _ (p j).1.2) (p j).2).1
    have hx : p 0=x := Subtype.ext (Subtype.ext ((hs 0).symm.trans zs.property.1.2.2.2.2.2.1.symm))
    have hy : p (Fin.last (k+2))=y := Subtype.ext (Subtype.ext
      ((hs (Fin.last (k+2))).symm.trans zs.property.2.1))
    have hNo : let z := effectiveProxyStarRecover g u hSort p
        within (conePathVertices u.val z) g.toFinset⊆conePathCore u.val z := by
      dsimp only
      rw [hRes,zs.property.1.2.2.2.2.1]
    let P : Physical := ⟨p,hx,hy,
      (fun j=>by rw [hR j D]; exact inv_ne_zero hD.ne'),
      (by rw [hC D]; exact inv_ne_zero hD.ne'),hNo⟩
    exact ⟨P,Subtype.ext hRes⟩
  exact ⟨Equiv.ofBijective f ⟨hInject,hSurject⟩,hf⟩

#print axioms effective_proxy_exact_occupied_pair_equiv
end
end JSP960.TrueFourCycle
