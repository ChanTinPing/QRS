module

public import CriticalQuerySeededReferenceGatedTV
public import CriticalQuerySeededReferencePins
@[expose] public section

/-! Seed-pinned birth comparison with a fixed gate; no subcriticality is used. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Topology Predictable Poissonization Reference
open scoped Classical Topology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_seeded_reference_pins_to_gated_pgw (R : Finset V) (roots : List V)
    (hRoots : roots.toFinset⊆R) (hND : roots.Nodup) (T W H : ℕ)
    (hr : 0<R.card) (hT : 2*T≤R.card) (hW : R.card≤W+2)
    (q : ℝ) (hq : 0<q) (hq1 : q<1)
    (Z : Finset (Finset V)) (hZ : ∀ e∈Z,e⊆roots.toFinset)
    (A : (↥Z→Bool)→Prop) (hA : 0<eventProb (bitField (E:=↥Z) q hq.le hq1.le) A)
    (U : Finset (Path (IntegerAction W) H)) :
    let μ := (R.card:ℝ)*q
    let P := bitField (E:=Finset V) q hq.le hq1.le
    let out := referenceGraphReportPath (seededReferenceCountStep R roots (seededReferenceCapGate T) W) H 0
    |eventProb P (fun x=>A (fun e : ↥Z=>x e.val) ∧ out x∈U) /
        eventProb (bitField (E:=↥Z) q hq.le hq1.le) A -
      eventProb (pathLaw (seededReferenceGatedPgw roots.length T W μ (by positivity)) [] H) (fun x=>x∈U)|≤
      Real.sqrt ((H:ℝ)*seededReferenceOneDebt R.card T q μ) := by
  dsimp only
  have h := seeded_reference_graph_tape_independent_of_pins R roots hRoots hND (seededReferenceCapGate T) W H
    Z hZ q hq.le hq1.le A (fun x=>x∈U)
  dsimp only at h
  rw [h,mul_div_cancel_left₀ _ hA.ne']
  have hTV := seeded_reference_graph_to_gated_pgw R roots hRoots hND T W H hr hT hW q hq hq1
  dsimp only at hTV
  have hE (K : FiniteLaw (Path (IntegerAction W) H)) :
      eventProb K (fun x=>x∈U)=∑ x∈U,K.mass x := by
    unfold eventProb
    have he := Finset.sum_filter (s:=(univ : Finset (Path (IntegerAction W) H))) (p:=fun x=>x∈U) K.mass
    rw [filter_mem_eq_inter,univ_inter] at he
    refine Eq.trans ?_ he.symm
    apply sum_congr rfl
    intro x _
    by_cases h : x∈U <;> simp [h]
  let P := bitField (E:=Finset V) q hq.le hq1.le
  let f := referenceGraphReportPath (seededReferenceCountStep R roots (seededReferenceCapGate T) W) H 0
  have hMap := reference_event_mapLaw P f (fun x=>x∈U)
  change eventProb (mapLaw P f) (fun x=>x∈U)=eventProb P (fun x=>f x∈U) at hMap
  change |eventProb P (fun x=>f x∈U)-_|≤_
  rw [←hMap,hE,hE]

  exact hTV U

#print axioms native_seeded_reference_pins_to_gated_pgw
end
end JSP960.CriticalQuery.FixedSample

