module

public import CriticalQueryActualLateOrderedHoleSplice
public import CriticalQueryReferenceKernelAssembly
public import CriticalQueryReferenceVetoPrefixTV
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Attach a replacement graph law only at an actual empty queue. The
compared laws retain the same true fine ordered prefix. The input is
precisely a conditional TV bound for the induced residual graph, not
a hypothetical refreshed host and not a separate unconditional sample. -/
theorem ordered_sample_empty_residual_kernel_tv
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r W n : ℕ) (hr : r≤P.card) (hTF : NoTriangle G)
    (hCap : ∀ x,(hostHits G x P).card≤W+2)
    (L : Path (IntegerAction W×OrderedArrival W V) n→FiniteLaw (Finset (V×V)))
    (δ : Path (IntegerAction W×OrderedArrival W V) n→ℝ)
    (hLocal :
      let T := initCanonical P r hr
      let F := orderedForwardCursor G W n T
      ∀ w,active (F w).state.queue=[] →
        EventTVBound
          (mapLaw (retainedSliceLaw (F w).state.unseen (F w).quota (F w).valid)
            (literalInducedPairs G)).mass (L w).mass (δ w)) :
    letI : DecidableEq (Option (Path (IntegerAction W×OrderedArrival W V) n × Finset (V×V))) :=
      Classical.decEq _
    let T := initCanonical P r hr
    let F := orderedForwardCursor G W n T
    let p := orderedTrueTape G W n T
    let A := mapLaw (orderedSampleJoint G T W n) (fun z=>
      if active (F z.2).state.queue=[] then some (z.2,literalInducedPairs G z.1) else none)
    let B := mapLaw (join p L) (fun z=>
      if active (F z.1).state.queue=[] then some (z.1,
        exactTapeEdges (orderedExactRecording G W n T z.1)∪z.2) else none)
    EventTVBound A.mass B.mass (mean p (fun w=>if active (F w).state.queue=[] then δ w else 0)) := by
  classical
  let T := initCanonical P r hr
  let F := orderedForwardCursor G W n T
  let p := orderedTrueTape G W n T
  let E := fun w=>active (F w).state.queue=[]
  let U := fun w=>retainedSliceLaw (F w).state.unseen (F w).quota (F w).valid
  let K := fun w=>mapLaw (U w) (literalInducedPairs G)
  let L' := fun w=>if E w then L w else K w
  let A := Path (IntegerAction W×OrderedArrival W V) n
  let : DecidableEq (Option (A×Finset (V×V))) := Classical.decEq _
  let f : A×Finset (V×V)→Option (A×Finset (V×V)) := fun z=>
    if E z.1 then some (z.1,exactTapeEdges (orderedExactRecording G W n T z.1)∪z.2) else none
  have hJ : mapLaw (join p U) (fun z : A×Finset V=>f (z.1,literalInducedPairs G z.2))=
      mapLaw (join p K) f := by
    apply eqLaw_of_mass
    funext b
    change (∑ z : A×Finset V,if f (z.1,literalInducedPairs G z.2)=b then
      p.mass z.1*(U z.1).mass z.2 else 0)=
      ∑ z : A×Finset (V×V),if f z=b then p.mass z.1*(K z.1).mass z.2 else 0
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro w _
    change (∑ s : Finset V,if f (w,literalInducedPairs G s)=b then p.mass w*(U w).mass s else 0)=
      ∑ e : Finset (V×V),if f (w,e)=b then
        p.mass w*(∑ s : Finset V,if literalInducedPairs G s=e then (U w).mass s else 0) else 0
    simp_rw [mul_sum,mul_ite,mul_zero]
    have hSwap :
        (∑ e : Finset (V×V),if f (w,e)=b then
          ∑ s : Finset V,if literalInducedPairs G s=e then p.mass w*(U w).mass s else 0 else 0) =
        ∑ e : Finset (V×V),∑ s : Finset V,
          if f (w,e)=b then
            (if literalInducedPairs G s=e then p.mass w*(U w).mass s else 0) else 0 := by
      apply sum_congr rfl
      intro e _
      by_cases hb : f (w,e)=b <;> simp [hb]
    rw [hSwap,sum_comm]
    apply sum_congr rfl
    intro s _
    rw [sum_eq_single (literalInducedPairs G s)]
    · simp
    · intro y _ hy
      have hne : literalInducedPairs G s≠y := Ne.symm hy
      by_cases hb : f (w,y)=b <;> simp [hb,hne]
    · simp
  have hKm (w : A) : EventTVBound (K w).mass (L' w).mass (if E w then δ w else 0) := by
    by_cases hE : E w
    · simpa [L',hE] using hLocal w hE
    · intro S
      simp [L',hE]
  have hP : EventTVBound p.mass p.mass 0 := fun S=>by simp
  have hB := reference_joint_kernel_tv p p K L' 0 _ hP hKm
  have hF := reference_push_tv_any_target hB f
  have hFL : mapLaw (join p L') f=mapLaw (join p L) f := by
    apply eqLaw_of_mass
    funext b
    change (∑ z : A×Finset (V×V),if f z=b then p.mass z.1*(L' z.1).mass z.2 else 0)=
      ∑ z : A×Finset (V×V),if f z=b then p.mass z.1*(L z.1).mass z.2 else 0
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro w _
    by_cases hE : E w
    · simp [L',hE]
    · by_cases hb : (none : Option (A×Finset (V×V)))=b
      · simp [L',hE,f,hb,←mul_sum,FiniteLaw.total]
      · simp [f,hE,hb]
  have hSp := ordered_sample_joint_empty_graph_splice G P r W n hr hTF hCap
  dsimp only at hSp ⊢
  rw [hSp]
  change EventTVBound
    (mapLaw (join p U) (fun z : A×Finset V=>f (z.1,literalInducedPairs G z.2))).mass
    (mapLaw (join p L) f).mass (mean p (fun w=>if E w then δ w else 0))
  rw [hJ,←hFL]
  simpa only [zero_add] using! hF

end
end JSP960.CriticalQuery.FixedSample
