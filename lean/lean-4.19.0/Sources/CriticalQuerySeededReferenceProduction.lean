module

public import CriticalQuerySeededReferenceUngatedPGW
public import CriticalQuerySeededReferencePins
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Topology Predictable Poissonization Reference
open scoped Classical Topology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def seededReferenceProductionDebt (r s T W H : ℕ) (q μ : ℝ) : ℝ :=
  Real.sqrt ((H:ℝ)*seededReferenceOneDebt r T q μ) +
    (s:ℝ)/((1-μ)*(H:ℝ))+(H:ℝ)*(μ/((W:ℝ)+2))

theorem seeded_reference_graph_to_plain_pgw (R : Finset V) (roots : List V)
    (hRoots : roots.toFinset⊆R) (hND : roots.Nodup) (T W H : ℕ)
    (hr : 0<R.card) (hT : 2*T≤R.card) (hW : R.card≤W+2) (hH : 0<H) (hHT : H≤T)
    (q : ℝ) (hq : 0<q) (hq1 : q<1) (hSub : (R.card:ℝ)*q<1) :
    let μ := (R.card:ℝ)*q
    EventTVBound
      (mapLaw (bitField (E:=Finset V) q hq.le hq1.le)
        (referenceGraphReportPath (seededReferenceCountStep R roots (seededReferenceCapGate T) W) H 0)).mass
      (pathLaw (forestPlantedVisibleKernel roots.length W μ (by positivity)) [] H).mass
      (seededReferenceProductionDebt R.card roots.length T W H q μ) := by
  dsimp only
  have h1 := seeded_reference_graph_to_gated_pgw R roots hRoots hND T W H hr hT hW q hq hq1
  have h2 := seeded_gated_pgw_path_vs_plain roots.length T W H hH hHT ((R.card:ℝ)*q) (by positivity) hSub
  dsimp only at h1
  intro u
  dsimp only [seededReferenceProductionDebt]
  refine (abs_sub_le _ (∑ a∈u,(pathLaw (seededReferenceGatedPgw roots.length T W ((R.card:ℝ)*q) (by positivity)) [] H).mass a) _).trans ?_
  linarith only [h1 u,h2 u]

theorem seeded_reference_conditioned_graph_to_plain_pgw (R : Finset V) (roots : List V)
    (hRoots : roots.toFinset⊆R) (hND : roots.Nodup) (T W H : ℕ)
    (hr : 0<R.card) (hT : 2*T≤R.card) (hW : R.card≤W+2) (hH : 0<H) (hHT : H≤T)
    (q : ℝ) (hq : 0<q) (hq1 : q<1) (hSub : (R.card:ℝ)*q<1)
    (Z : Finset (Finset V)) (hZ : ∀ e∈Z,e⊆roots.toFinset)
    (A : (↥Z→Bool)→Prop) (hA : 0<eventProb (bitField (E:=↥Z) q hq.le hq1.le) A)
    (U : Finset (Path (IntegerAction W) H)) :
    let μ := (R.card:ℝ)*q
    let P := bitField (E:=Finset V) q hq.le hq1.le
    let out := referenceGraphReportPath (seededReferenceCountStep R roots (seededReferenceCapGate T) W) H 0
    |eventProb P (fun x=>A (fun e : ↥Z=>x e.val) ∧ out x∈U) /
        eventProb (bitField (E:=↥Z) q hq.le hq1.le) A -
      eventProb (pathLaw (forestPlantedVisibleKernel roots.length W μ (by positivity)) [] H) (fun x=>x∈U)|≤
      seededReferenceProductionDebt R.card roots.length T W H q μ := by
  dsimp only
  have h := seeded_reference_graph_tape_independent_of_pins R roots hRoots hND (seededReferenceCapGate T) W H
    Z hZ q hq.le hq1.le A (fun x=>x∈U)
  dsimp only at h
  rw [h,mul_div_cancel_left₀ _ hA.ne']
  have hTV := seeded_reference_graph_to_plain_pgw R roots hRoots hND T W H hr hT hW hH hHT q hq hq1 hSub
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

#print axioms seeded_reference_conditioned_graph_to_plain_pgw
end
end JSP960.CriticalQuery.FixedSample
