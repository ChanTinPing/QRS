module

public import TrueFourCycleNativeMarkedCoreOwner
public import TrueFourCycleNativeTetraNamedSeed
public import TrueFourCycleEffectiveSignedResourceProxyTetraOrderedRosterTail
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Finset
open scoped BigOperators ENNReal Classical
noncomputable section

def effectiveProxyTetraOccupiedTuples (N : ℕ) (L : Finset Offer) (g : Graph) :
    Finset (Offer × Fin N) :=
  (L ×ˢ (univ : Finset (Fin N))).filter (fun x=>x.1.c<N ∧
    (OwnedMarkedCore.tetra x.2.val).valid x.1 g (x.1.a,x.1.b))

def effectiveProxyTetraTupleWheel {N : ℕ} {T : Offer} {z : Fin N}
    (hT : T.c<N) (hz : z.val∉faceVerts T) : effectiveWheelRoster N 0 := by
  let a : Fin N := ⟨T.a,lt_trans T.ab (lt_trans T.bc hT)⟩
  let b : Fin N := ⟨T.b,lt_trans T.bc hT⟩
  let c : Fin N := ⟨T.c,hT⟩
  have hvo (x : ℕ) (hx : x∈faceVerts T) : z.val≠x :=
    fun he=>hz (he.symm ▸ hx)
  have hza : z≠a := fun he=>hvo a.val (by simp [a,faceVerts]) (congrArg Fin.val he)
  have hzb : z≠b := fun he=>hvo b.val (by simp [b,faceVerts]) (congrArg Fin.val he)
  have hzc : z≠c := fun he=>hvo c.val (by simp [c,faceVerts]) (congrArg Fin.val he)
  have hab : a≠b := fun he=>(ne_of_lt T.ab) (congrArg Fin.val he)
  have hbc : b≠c := fun he=>(ne_of_lt T.bc) (congrArg Fin.val he)
  have hac : a≠c := fun he=>(ne_of_lt (T.ab.trans T.bc)) (congrArg Fin.val he)
  let v : Fin 3→Fin N := ![b,c,z]
  have hv : Function.Injective v := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [v]
  refine ⟨a,⟨⟨v,hv⟩,?_⟩⟩
  intro i he
  have H : v i=a := Fin.ext he
  fin_cases i <;> simp_all [v,ne_comm]

theorem effective_proxy_tetra_tuple_wheel_live {N : ℕ} {T : Offer} {z : Fin N}
    {g : Graph} (hT : T.c<N) (h : (OwnedMarkedCore.tetra z.val).valid T g (T.a,T.b)) :
    ∀ e∈effectiveWheelRosterEdges (effectiveProxyTetraTupleWheel hT h.1),e∈g := by
  let R := effectiveProxyTetraTupleWheel hT h.1
  let V := insert z.val (faceVerts T)
  have ha : R.1.val∈V := by change T.a∈V; simp [V,faceVerts]
  have hr (i : Fin 3) : (R.2.rim i).val∈V := by
    fin_cases i
    · change T.b∈V; simp [V,faceVerts]
    · change T.c∈V; simp [V,faceVerts]
    · change z.val∈V; simp [V]
  have he (x y : ℕ) (hx : x∈V) (hy : y∈V) (hxy : x≠y) : edge x y∈g := by
    have hR : edge x y∈tetraNamedSeed V := by
      rw [mem_tetraNamedSeed]
      rcases lt_or_gt_of_ne hxy with hx'|hy'
      · simpa [edge,min_eq_left hx'.le,max_eq_right hx'.le] using And.intro hx (And.intro hy hx')
      · simpa [edge,min_eq_right hy'.le,max_eq_left hy'.le] using And.intro hy (And.intro hx hy')
    rw [←h.2] at hR
    exact List.mem_toFinset.mp (Finset.mem_filter.mp hR).1
  intro e hE
  change e∈wheelSpokes R.2 ∪ wheelRim R.2 at hE
  rcases Finset.mem_union.mp hE with hE|hE
  · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hE
    exact he _ _ ha (hr i) (R.2.noHub i).symm
  · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hE
    exact he _ _ (hr i) (hr (rimNext i))
      (fun H=>(rimNext_ne i).symm (R.2.rim.injective (Fin.ext H)))

theorem effective_proxy_tetra_tuple_wheel_injective {N : ℕ} {T U : Offer} {z w : Fin N}
    (hT : T.c<N) (hU : U.c<N) (hz : z.val∉faceVerts T) (hw : w.val∉faceVerts U)
    (h : effectiveProxyTetraTupleWheel hT hz=effectiveProxyTetraTupleWheel hU hw) :
    (T,z)=(U,w) := by
  have h1 := congrArg (fun R : effectiveWheelRoster N 0=>R.1.val) h
  have h2 := congrArg (fun R : effectiveWheelRoster N 0=>(R.2.rim 0).val) h
  have h3 := congrArg (fun R : effectiveWheelRoster N 0=>(R.2.rim 1).val) h
  have h4 := congrArg (fun R : effectiveWheelRoster N 0=>(R.2.rim 2).val) h
  change T.a=U.a at h1
  change T.b=U.b at h2
  change T.c=U.c at h3
  change z.val=w.val at h4
  refine Prod.ext ?_ (Fin.ext h4)
  cases T
  cases U
  simp_all

theorem effective_proxy_tetra_actual_tuple_count_le_wheels (N : ℕ) (L : Finset Offer) (g : Graph) :
    ((effectiveProxyTetraOccupiedTuples N L g).card:ℝ)≤effectiveCountOccupiedWheels N 0 g := by
  let A := effectiveProxyTetraOccupiedTuples N L g
  let B := (univ : Finset (effectiveWheelRoster N 0)).filter
    (fun x=>∀ e∈effectiveWheelRosterEdges x,e∈g)
  let f (x : A) : B := by
    have h := (Finset.mem_filter.mp x.property).2
    exact ⟨effectiveProxyTetraTupleWheel h.1 h.2.1,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,effective_proxy_tetra_tuple_wheel_live h.1 h.2⟩⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply effective_proxy_tetra_tuple_wheel_injective
      (Finset.mem_filter.mp x.property).2.1 (Finset.mem_filter.mp y.property).2.1
      (Finset.mem_filter.mp x.property).2.2.1 (Finset.mem_filter.mp y.property).2.2.1
    exact congrArg Subtype.val hxy
  have hC : (B.card:ℝ)=effectiveCountOccupiedWheels N 0 g := by
    unfold effectiveCountOccupiedWheels hostSeedIndicator
    rw [←Finset.sum_boole]
  rw [←hC]
  have H : A.card≤B.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  exact_mod_cast H

#print axioms effective_proxy_tetra_actual_tuple_count_le_wheels
end
end JSP960.TrueFourCycle

