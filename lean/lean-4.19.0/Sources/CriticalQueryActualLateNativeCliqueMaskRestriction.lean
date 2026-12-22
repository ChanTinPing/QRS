module

public import CriticalQueryActualLateNativeMaskedAdjacency
public import CriticalQueryActualLateNativeTunedRestrictionCompare
@[expose] public section

/-! A clique subquery on a smaller roster discards the large reference's
invisible triangles at the two-replica cost, rather than a cost proportional
to the fraction of discarded vertices. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem native_visible_clique_triangle_roster {V : Type*} [DecidableEq V]
    (S R : Finset V) (hs : S⊆R) :
    maskedVisibleTriangleRoster (triangleRoster R) (S.powersetCard 2)=triangleRoster S := by
  ext t
  simp only [maskedVisibleTriangleRoster,mem_filter,triangleRoster,mem_powersetCard]
  constructor
  · rintro ⟨⟨hR,h3⟩,hP⟩
    refine ⟨?_,h3⟩
    intro x hx
    have hy : ∃ y∈t,y≠x := by
      by_contra! hh
      have hSub : t⊆({x}:Finset V) := fun y hy=>mem_singleton.mpr (hh y hy)
      have hm := card_le_card hSub
      simp [h3] at hm
    obtain ⟨y,hy,hn⟩ := hy
    have hp : ({x,y}:Finset V)∈triangleMask t := by
      apply mem_powersetCard.mpr
      exact ⟨by simp [insert_subset,hx,hy],by simp [hn.symm]⟩
    exact (mem_powersetCard.mp (hP hp)).1 (mem_insert_self _ _)
  · rintro ⟨hS,h3⟩
    refine ⟨⟨hS.trans hs,h3⟩,?_⟩
    intro e he
    obtain ⟨hE,h2⟩ := mem_powersetCard.mp he
    exact mem_powersetCard.mpr ⟨hE.trans hS,h2⟩

set_option maxHeartbeats 4000000 in
theorem native_small_clique_visible_law {V : Type*} [Fintype V] [DecidableEq V]
    (S R : Finset V) (hs : S⊆R) (q : ℝ) (hq : 0<q) (h1 : q<1)
    (hA : 0<eventProb (bitField (E:=↥(S.powersetCard 2)) q hq.le h1.le)
      (nativeVisibleMaskGood R (S.powersetCard 2))) :
    let M := S.powersetCard 2
    mapLaw (criticalReferenceTFLaw S q hq h1) (fun x (i : ↥M)=>x i.val) =
      nativeVetoNormalizedLaw (bitField (E:=↥M) q hq.le h1.le) (nativeVisibleMaskGood R M) hA := by
  intro M
  let B := bitField (E:={e : Finset V // e∉M}) q hq.le h1.le
  have hR : maskedVisibleTriangleRoster (triangleRoster R) M=triangleRoster S :=
    native_visible_clique_triangle_roster S R hs
  have hGood (v : VisibleMaskBits M) (w : HiddenMaskBits M) :
      nativeMaskedOkBool S M v w=true ↔ nativeVisibleMaskGood R M v := by
    rw [native_masked_ok_bool_iff]
    have e := native_visible_constraints_independent_of_hidden R M v w
    rw [hR] at e
    exact e.symm
  have hComp : completion B (nativeMaskedOkBool S M)=vetoWeight (nativeVisibleMaskGood R M) := by
    funext v
    unfold completion vetoWeight
    by_cases hv : nativeVisibleMaskGood R M v
    · have hYes : ∀ w : HiddenMaskBits M, nativeMaskedOkBool S M v w=true :=
        fun w=>(hGood v w).mpr hv
      simp [hYes,hv,B.total]
    · have hNo : ∀ w : HiddenMaskBits M, nativeMaskedOkBool S M v w=false :=
        fun w=>Bool.eq_false_of_not_eq_true fun h=>hv ((hGood v w).mp h)
      simp [hNo,hv]
  let P : FiniteLaw (Finset V→Bool) := bitField q hq.le h1.le
  let A : FiniteLaw (VisibleMaskBits M) := bitField q hq.le h1.le
  let proj (x : Finset V→Bool) (i : ↥M) := x i.val
  have hProj : pushMass proj (tiltedMass P (vetoWeight (erTriangleFree S))) =
      tiltedMass A (completion B (nativeMaskedOkBool S M)) :=
    native_masked_reference_projection_exact S M q hq.le h1.le
  have hVeto : tiltedMass A (completion B (nativeMaskedOkBool S M)) =
      tiltedMass A (vetoWeight (nativeVisibleMaskGood R M)) := congrArg (tiltedMass A) hComp
  apply eqLaw_of_mass
  exact hProj.trans hVeto

def nativeCliqueMaskRead {r k : ℕ} (e : Fin k↪Fin r)
    (y : VisibleMaskBits (((univ : Finset (Fin k)).map e).powersetCard 2)) : Finset (Fin k×Fin k) :=
  (univ.product univ).filter fun z=>
    if h : z.1≠z.2 then y ⟨{e z.1,e z.2},mem_powersetCard.mpr
      ⟨by simp [insert_subset],by simp [e.injective.ne h]⟩⟩=true
    else False

theorem native_clique_mask_read_exact {r k : ℕ} (e : Fin k↪Fin r)
    (x : Finset (Fin r)→Bool) :
    let S : Finset (Fin r) := (univ : Finset (Fin k)).map e
    let M := S.powersetCard 2
    ∀ R : Finset (Fin r), S⊆R →
      nativeCliqueMaskRead e (fun i : ↥M=>x i.val)=
        readEnumerationPairs e (literalInducedPairs (referenceRosterGraph R x) R) := by
  intro S M R hR
  have he (i : Fin k) : e i∈R := hR (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  ext ij
  obtain ⟨i,j⟩ := ij
  simp only [readEnumerationPairs,mem_filter,mem_univ,true_and,literalInducedPairs,mem_product]
  by_cases hij : i=j
  · subst j
    simp [nativeCliqueMaskRead,referenceRosterGraph]
  · simp [nativeCliqueMaskRead,referenceRosterGraph,
      hij,e.injective.ne hij,he]

#print axioms native_small_clique_visible_law
#print axioms native_clique_mask_read_exact
end
end JSP960.CriticalQuery.FixedSample

