module

public import CriticalQuerySupercriticalPinnedGatedReference
public import CriticalQuerySupercriticalAnyMeanGatedTail
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Poissonization
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_seeded_reference_pins_to_plain_fixed_horizon
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (T W H : ℕ) (hT0 : 0<T) (hr : 0<R.card) (hT : 2*T≤R.card) (hW : R.card≤W+2)
    (q : ℝ) (hq : 0<q) (h1 : q<1)
    (Z : Finset (Finset V)) (hZ : ∀ e∈Z,e⊆roots.toFinset)
    (A : (↥Z→Bool)→Prop) (hA : 0<eventProb (bitField (E:=↥Z) q hq.le h1.le) A)
    (U : Finset (Path (IntegerAction W) H)) :
    let μ := (R.card:ℝ)*q
    let P := bitField (E:=Finset V) q hq.le h1.le
    let out := referenceGraphReportPath (seededReferenceCountStep R roots (seededReferenceCapGate T) W) H 0
    |eventProb P (fun x=>A (fun e : ↥Z=>x e.val) ∧ out x∈U) /
        eventProb (bitField (E:=↥Z) q hq.le h1.le) A -
      eventProb (pathLaw (forestPlantedVisibleKernel roots.length W μ (by positivity)) [] H) (fun x=>x∈U)|≤
        Real.sqrt ((H:ℝ)*seededReferenceOneDebt R.card T q μ)+((roots.length:ℝ)+(H:ℝ)*μ)/T := by
  dsimp only
  let μ := (R.card:ℝ)*q
  have hμ : 0≤μ := by positivity
  have hA₁ := native_seeded_reference_pins_to_gated_pgw R roots hRoots hND T W H hr hT hW
    q hq h1 Z hZ A hA U
  have hA₂ := native_seeded_gated_pgw_fixed_horizon_tv roots.length T W H hT0 μ hμ
  have hM (P : FiniteLaw (Path (IntegerAction W) H)) :
      eventProb P (fun x=>x∈U)=∑ x∈U,P.mass x := by
    unfold eventProb
    have he := Finset.sum_filter (s:=(univ : Finset (Path (IntegerAction W) H))) (p:=fun x=>x∈U) P.mass
    rw [filter_mem_eq_inter,univ_inter] at he
    refine Eq.trans ?_ he.symm
    apply sum_congr rfl
    intro x _
    by_cases h : x∈U <;> simp [h]
  have hB := hA₂ U
  rw [←hM,←hM] at hB
  exact (abs_sub_le _ _ _).trans (add_le_add hA₁ hB)

#print axioms native_seeded_reference_pins_to_plain_fixed_horizon
end
end JSP960.CriticalQuery.FixedSample

