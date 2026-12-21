module

public import CriticalQueryActualLateNativeReferenceForestPins
public import CriticalQueryActualLateNativeCriticalSignedComplete
@[expose] public section

/-! A sample position and its physical host address are different
observables. This supplies the exact atom bound for the consistency test
which can be run if the physical addresses are disclosed. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical Topology
noncomputable section

theorem native_reference_raw_tf_lower_union (k : ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1) :
    1-(k.choose 3:ℝ)*q^3≤eventProb (bitField (E:=Finset (Fin k)) q hq.le h1.le)
      (erTriangleFree (univ : Finset (Fin k))) := by
  let p := bitField (E:=Finset (Fin k)) q hq.le h1.le
  let R : Finset (Fin k) := univ
  let T := triangleRoster R
  let A := fun t : Finset (Fin k)=>allPresent (triangleMask t)
  have HH := eventProb_union_le p T A
  have hA (t : Finset (Fin k)) (ht : t∈T) : eventProb p (A t)=q^3 := by
    rw [show A t=allPresent (triangleMask t) by rfl,eventProb_all_present,triangleMask_card ht]
  have hMean : ∑ t∈T,eventProb p (A t)=(k.choose 3:ℝ)*q^3 := by
    have hCard : T.card=k.choose 3 := by
      unfold T triangleRoster R
      rw [card_powersetCard,card_univ,Fintype.card_fin]
    rw [sum_congr rfl hA,sum_const,nsmul_eq_mul,hCard]
  have hNot : (fun x=>∃ t∈T,A t x) = (fun x=>¬erTriangleFree R x) := by
    funext x
    apply propext
    simp [T,A,erTriangleFree,avoids]
  rw [hMean,hNot] at HH
  have he : eventProb p (erTriangleFree R) + eventProb p (fun x=>¬erTriangleFree R x)=1 := by
    unfold eventProb
    rw [←sum_add_distrib]
    calc
      _=∑ x,p.mass x := by
        apply sum_congr rfl
        intro x _
        by_cases hx : erTriangleFree R x <;> simp [hx]
      _=1 := p.total
  change 1-(k.choose 3:ℝ)*q^3≤eventProb p (erTriangleFree R)
  linarith only [HH,he]

set_option maxHeartbeats 1050000 in
theorem native_reference_labelled_atom_upper (k : ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1)
    (hh : q≤1/2) (hZ : 0<1-(k.choose 3:ℝ)*q^3) (F : Finset (Fin k×Fin k)) :
    (nativeERResidualOrdinalLaw k q hq h1).mass F≤(1-q)^(k.choose 2)/(1-(k.choose 3:ℝ)*q^3) := by
  let R : Finset (Fin k) := univ
  let S := R.powersetCard 2
  let p := bitField (E:=Finset (Fin k)) q hq.le h1.le
  let P (y : Finset (Fin k)→Bool) := literalInducedPairs (referenceRosterGraph R y) R
  by_cases hx : ∃ x : Finset (Fin k)→Bool,P x=F
  · obtain ⟨x,hx⟩ := hx
    have hPin (y : Finset (Fin k)→Bool) (hy : P y=F) : ∀ e∈S,y e=x e := by
      intro e he
      obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
      have hPair (z : Finset (Fin k)→Bool) : (a,b)∈P z ↔ z {a,b}=true := by
        unfold P literalInducedPairs referenceRosterGraph R
        simp [hab]
      have hSame : (a,b)∈P y ↔ (a,b)∈P x := by rw [hy,hx]
      rw [hPair,hPair] at hSame
      cases hy : y {a,b} <;> cases hz : x {a,b} <;> simp_all
    have hm : eventProb p (fun y=>erTriangleFree R y ∧ P y∈({F} : Finset _))≤
        eventProb p (fun y=>∀ e∈S,y e=x e) :=
      eventProb_mono _ _ _ (fun y hy=>hPin y (mem_singleton.mp hy.2))
    rw [eventProb_bitfield_prescribed_product S q hq.le h1.le x] at hm
    have hb : (∏ e : ↥S,bernWeight q (x e.val))≤(1-q)^(k.choose 2) := by
      have hc : Fintype.card ↥S=k.choose 2 := by
        rw [Fintype.card_coe,card_powersetCard,show R.card=k by simp [R]]
      have hp := Finset.prod_le_prod (s:=(univ : Finset ↥S))
        (f:=fun e=>bernWeight q (x e.val)) (g:=fun _=>1-q)
        (fun e _=>by cases he:x e.val <;> simp [bernWeight,he,hq.le,h1.le])
        (fun e _=>by cases he:x e.val <;> simp [bernWeight,he]; linarith)
      simpa only [prod_const,card_univ,hc] using hp
    have hz := native_reference_raw_tf_lower_union k q hq h1
    have he := native_er_residual_ordinal_exact_mass k q hq h1 ({F} : Finset _)
    simp only [sum_singleton] at he
    change _=eventProb p (fun y=>erTriangleFree R y ∧ P y∈({F} : Finset _)) /
      eventProb p (erTriangleFree R) at he
    rw [he]
    exact (div_le_div_of_nonneg_right (hm.trans hb) (hZ.le.trans hz)).trans
      (div_le_div_of_nonneg_left (pow_nonneg (sub_nonneg.mpr h1.le) _) hZ hz)
  · have he := native_er_residual_ordinal_exact_mass k q hq h1 ({F} : Finset _)
    simp only [sum_singleton] at he
    change _=eventProb p (fun y=>erTriangleFree R y ∧ P y∈({F} : Finset _)) /
      eventProb p (erTriangleFree R) at he
    have h0 : eventProb p (fun y=>erTriangleFree R y ∧ P y∈({F} : Finset _))=0 := by
      unfold eventProb
      simp [show ∀ y,P y≠F by simpa only [not_exists] using hx]
    rw [he,h0,zero_div]
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr h1.le) _) hZ.le

#print axioms native_reference_labelled_atom_upper
end
end JSP960.CriticalQuery.FixedSample

