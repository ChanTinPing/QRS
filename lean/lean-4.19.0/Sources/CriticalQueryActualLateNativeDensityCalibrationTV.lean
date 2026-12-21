module

public import CriticalQueryActualLateNativeDensityHellinger
@[expose] public section

/-! Replacing the real edge density in the whole labelled TF reference
is a separate estimate from putting its sample size in the critical window. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem native_reference_roster_graph_congr_edge_bits (R : Finset V)
    (x y : Finset V→Bool) (h : ∀ e∈R.powersetCard 2,x e=y e) :
    referenceRosterGraph R x=referenceRosterGraph R y := by
  ext i j
  constructor
  · intro hx
    obtain ⟨hi,hj,hij,hx⟩:=hx
    have hp : ({i,j} : Finset V)∈R.powersetCard 2 := mem_powersetCard.mpr
      ⟨by simp [insert_subset,hi,hj],by simp [hij]⟩
    exact ⟨hi,hj,hij,(h _ hp).symm.trans hx⟩
  · intro hy
    obtain ⟨hi,hj,hij,hy⟩:=hy
    have hp : ({i,j} : Finset V)∈R.powersetCard 2 := mem_powersetCard.mpr
      ⟨by simp [insert_subset,hi,hj],by simp [hij]⟩
    exact ⟨hi,hj,hij,(h _ hp).trans hy⟩

def nativeExtendRosterEdgeBits (R : Finset V) (x : ↥(R.powersetCard 2)→Bool) : Finset V→Bool :=
  fun e=>if h : e∈R.powersetCard 2 then x ⟨e,h⟩ else false

omit [Fintype V] in
theorem native_extend_roster_matches_edge_bits (R : Finset V)
    (x : Finset V→Bool) (e : Finset V) (he : e∈R.powersetCard 2) :
    x e=nativeExtendRosterEdgeBits R (fun a=>x a.val) e := by
  simp [nativeExtendRosterEdgeBits,he]

set_option maxHeartbeats 1900000 in
theorem native_tf_reference_density_change_tv
    (k : ℕ) (p q γ : ℝ) (hp : 0<p) (hp1 : p<1) (hq : 0<q) (hq1 : q<1)
    (hγ : 0<γ)
    (hTF : γ≤eventProb (bitField (E:=Finset (Fin k)) p hp.le hp1.le)
      (erTriangleFree (univ : Finset (Fin k)))) :
    EventTVBound (nativeERResidualOrdinalLaw k p hp hp1).mass
      (nativeERResidualOrdinalLaw k q hq hq1).mass
      (2*√((k.choose 2:ℝ)*(p-q)^2/(q*(1-q)))/γ) := by
  classical
  let R : Finset (Fin k) := univ
  let S := R.powersetCard 2
  let L := nativeExtendRosterEdgeBits R
  let P := bitField (E:=↥S) p hp.le hp1.le
  let Q := bitField (E:=↥S) q hq.le hq1.le
  let C := fun x=>erTriangleFree R (L x)
  let D := fun x : ↥S→Bool=>literalInducedPairs (referenceRosterGraph R (L x)) R
  intro F
  let B := fun x : ↥S→Bool=>D x∈F
  have cEq : erTriangleFree R=(fun x=>C (fun a=>x a.val)) := by
    funext x
    exact propext (erTriangleFree_congr_inside R _ _ (native_extend_roster_matches_edge_bits R x))
  have dEq (x : Finset (Fin k)→Bool) :
      literalInducedPairs (referenceRosterGraph R x) R=D (fun a=>x a.val) := by
    unfold D
    have h := native_reference_roster_graph_congr_edge_bits R x _ (native_extend_roster_matches_edge_bits R x)
    unfold literalInducedPairs
    simp only [Finset.ext_iff]
    intro ab
    simp only [mem_filter,h,L]
    rfl
  have pq (b : ℝ) (hb : 0≤b) (hb1 : b≤1) :
      eventProb (bitField (E:=Finset (Fin k)) b hb hb1) (erTriangleFree R)=
        eventProb (bitField (E:=↥S) b hb hb1) C := by
    rw [cEq]
    exact eventProb_bit_restrict S b hb hb1 C
  have pa (b : ℝ) (hb : 0≤b) (hb1 : b≤1) :
      eventProb (bitField (E:=Finset (Fin k)) b hb hb1)
        (fun x=>erTriangleFree R x∧literalInducedPairs (referenceRosterGraph R x) R∈F)=
        eventProb (bitField (E:=↥S) b hb hb1) (fun x=>C x∧B x) := by
    have hE : (fun x=>erTriangleFree R x∧literalInducedPairs (referenceRosterGraph R x) R∈F)=
        (fun x : Finset (Fin k)→Bool=>(fun y=>C y∧B y) (fun s=>x s.val)) := by
      funext x
      simp only [congrFun cEq x,dEq x,B]
      rfl
    rw [hE]
    exact eventProb_bit_restrict S b hb hb1 (fun y=>C y∧B y)
  have hP : γ≤eventProb P C := (pq p hp.le hp1.le) ▸ hTF
  have hQ : 0<eventProb Q C := by
    rw [←pq q hq.le hq1.le]
    exact eventProb_of_positive_atom _ _ (fun _=>false) (reference_zero_bits_triangle_free R)
      (er_bit_atom_positive hq hq1 _)
  rw [native_er_residual_ordinal_exact_mass,native_er_residual_ordinal_exact_mass]
  change |eventProb _ (fun x=>erTriangleFree R x∧literalInducedPairs (referenceRosterGraph R x) R∈F)/
      eventProb _ (erTriangleFree R)-
      eventProb _ (fun x=>erTriangleFree R x∧literalInducedPairs (referenceRosterGraph R x) R∈F)/
      eventProb _ (erTriangleFree R)|≤_
  rw [pa p hp.le hp1.le,pa q hq.le hq1.le,pq p hp.le hp1.le,pq q hq.le hq1.le]
  have hCard : Fintype.card ↥S=k.choose 2 := by
    rw [Fintype.card_coe,card_powersetCard]
    simp [R]
  have he := native_bit_field_hsq_rate (I:=↥S) p q hp.le hp1.le hq hq1
  rw [hCard] at he
  have he' := Real.sqrt_le_sqrt he
  exact native_conditioned_ratio_tv P Q C B _ γ
    (fun f=>(eventTVBound_hsq P Q f).trans he') hγ hP hQ

#print axioms native_tf_reference_density_change_tv
end
end JSP960.CriticalQuery.FixedSample
