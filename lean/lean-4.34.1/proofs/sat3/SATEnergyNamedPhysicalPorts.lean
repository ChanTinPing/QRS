module

public import SATEnergyWordPortDisintegrate
@[expose] public section

/-! A fixed physical root word with one actual selected occurrence
does not redraw marks between label depths. The source intensity
uses only the original word length. On every projected countable
alphabet it pushes exactly to that depth's named word measure. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Set Filter
namespace Response.SATModel.EnergyBridge

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

def namedPhysicalPorts (μ : Measure Ω) (len : Ω→ℕ) : Measure (Ω×ℕ) :=
  Measure.sum (fun j : ℕ=>Measure.map (fun x=> (x,j)) (μ.restrict {x | j<len x}))

def readNamedPhysicalPort (w : Ω→CountedReport X) (fallback : AtWordPort X)
    (p : Ω×ℕ) : AtWordPort X :=
  if h : p.2<(w p.1).1 then ⟨w p.1,⟨p.2,h⟩⟩ else fallback

theorem readNamedPhysicalPort_measurable {w : Ω→CountedReport X} (hw : Measurable w)
    (fallback : AtWordPort X) : Measurable (readNamedPhysicalPort w fallback) := by
  let F := fun p : CountedReport X×ℕ => readNamedPhysicalPort id fallback p
  let _ : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  have hF : Measurable F := measurable_of_countable _
  exact hF.comp (hw.prodMap measurable_id)

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
private theorem atWordPort_ext {p q : AtWordPort X} (h : p.1=q.1) (hi : p.2.val=q.2.val) : p=q := by
  rcases p with ⟨v,i⟩
  rcases q with ⟨u,j⟩
  change v=u at h
  cases h
  exact congrArg (fun k : Fin v.1 => (⟨v,k⟩ : AtWordPort X)) (Fin.ext hi)

theorem namedPhysicalPorts_project (μ : Measure Ω) {w : Ω→CountedReport X} (hw : Measurable w)
    (fallback : AtWordPort X) :
    Measure.map (readNamedPhysicalPort w fallback) (namedPhysicalPorts μ (fun x=>(w x).1)) =
      atWordPortLaw (Measure.map w μ) := by
  apply Measure.ext_of_singleton
  intro a
  let _ : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  let S : Set (Ω×ℕ) := readNamedPhysicalPort w fallback ⁻¹' {a}
  have hm : MeasurableSet S := (readNamedPhysicalPort_measurable hw fallback) (measurableSet_singleton _)
  rw [Measure.map_apply (readNamedPhysicalPort_measurable hw fallback) (measurableSet_singleton _),
    atWordPort_singleton,Measure.map_apply hw (measurableSet_singleton _)]
  change namedPhysicalPorts μ (fun x=>(w x).1) S = _
  unfold namedPhysicalPorts
  rw [Measure.sum_apply _ hm]
  have h (j : ℕ) :
    (fun x : Ω=>(x,j)) ⁻¹' S ∩ {x | j<(w x).1} =
      if j=a.2.val then w ⁻¹' {a.1} else ∅ := by
    ext x
    constructor
    · rintro ⟨hx,hj⟩
      have hh : readNamedPhysicalPort w fallback (x,j)=a := hx
      change j<(w x).1 at hj
      simp only [readNamedPhysicalPort,dite_eq_left hj] at hh
      have he := congrArg (fun p : AtWordPort X=>p.2.val) hh
      change j=a.2.val at he
      rw [ite_eq_left he]
      exact congrArg AtWordPort.fst hh
    · intro hx
      by_cases hj : j=a.2.val
      · rw [ite_eq_left hj] at hx
        have hwx : w x=a.1 := hx
        have hlt : j<(w x).1 := by rw [hj,hwx]; exact a.2.isLt
        refine ⟨?_,hlt⟩
        change readNamedPhysicalPort w fallback (x,j)=a
        simp only [readNamedPhysicalPort,dite_eq_left hlt]
        exact atWordPort_ext hwx hj
      · rw [ite_eq_right hj] at hx
        exact hx.elim
  have H (j : ℕ) :
    (Measure.map (fun x : Ω=>(x,j)) (μ.restrict {x | j<(w x).1})) S =
      if j=a.2.val then μ (w ⁻¹' {a.1}) else 0 := by
    have hmap : Measurable (fun x : Ω=>(x,j)) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply hmap hm,Measure.restrict_apply (hmap hm),h j]
    split
    · rfl
    · exact measure_empty
  simp_rw [H]
  rw [tsum_eq_single a.2.val]
  · rw [ite_eq_left rfl]
  · intro j hj
    rw [ite_eq_right hj]

theorem namedPhysicalPorts_ignore_invalid (μ : Measure Ω) {len : Ω→ℕ} (hL : Measurable len) :
    ∀ᵐ p ∂namedPhysicalPorts μ len,p.2<len p.1 := by
  have hS : MeasurableSet {p : Ω×ℕ | ¬p.2<len p.1} := by
    have hM : Measurable (fun x : Ω×ℕ=>(x.2,len x.1)) :=
      measurable_snd.prodMk (hL.comp measurable_fst)
    exact ((Set.to_countable {x : ℕ×ℕ | ¬x.1<x.2}).measurableSet).preimage hM
  rw [ae_iff,namedPhysicalPorts,Measure.sum_apply _ hS]
  apply (_root_.tsum_eq_zero_iff (α := ENNReal)).mpr
  intro j
  have hm : Measurable (fun x : Ω => (x,j)) := measurable_id.prodMk measurable_const
  rw [Measure.map_apply hm hS,Measure.restrict_apply (hm hS)]
  have hE : ((fun x : Ω=>(x,j)) ⁻¹' {p : Ω×ℕ | ¬p.2<len p.1}) ∩ {x | j<len x}=∅ := by
    ext x
    change (¬j<len x ∧ j<len x)↔False
    exact ⟨fun hx=>hx.1 hx.2,False.elim⟩
  rw [hE,measure_empty]

#print axioms namedPhysicalPorts_project
#print axioms namedPhysicalPorts_ignore_invalid
end Response.SATModel.EnergyBridge
