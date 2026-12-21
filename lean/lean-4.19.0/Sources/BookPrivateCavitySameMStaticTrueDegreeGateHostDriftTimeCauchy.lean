module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostVectorInnovation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators Classical
noncomputable section

theorem degree_gate_vertex_time_weighted_Cauchy {I V : Type*} [Fintype V]
    (T : Finset I) (b : I→ℝ) (hB : ∀ i∈T,0<b i) (f : I→V→ℝ) :
    degreeGateVectorSq (fun x=>∑ i∈T,f i x)≤
      (∑ i∈T,b i)*(∑ i∈T,degreeGateVectorSq (f i)/b i) := by
  classical
  let r : I→ℝ := fun i=>Real.sqrt (b i)
  have hR (i : I) (hi : i∈T) : r i^2=b i := Real.sq_sqrt (hB i hi).le
  have hR₀ (i : I) (hi : i∈T) : r i≠0 := (Real.sqrt_pos.mpr (hB i hi)).ne'
  have hVec (v : V) : (∑ i∈T,f i v)^2≤(∑ i∈T,b i)*(∑ i∈T,(f i v)^2/b i) := by
    have H := sum_mul_sq_le_sq_mul_sq T r (fun i=>f i v/r i)
    have hv : (∑ i∈T,r i*(f i v/r i))=∑ i∈T,f i v := by
      exact sum_congr rfl (fun i hi=>by field_simp [hR₀ i hi])
    have hb : (∑ i∈T,r i^2)=∑ i∈T,b i := sum_congr rfl hR
    have hf : (∑ i∈T,(f i v/r i)^2)=∑ i∈T,(f i v)^2/b i :=
      sum_congr rfl (fun i hi=>by rw [div_pow,hR i hi])
    rwa [hv,hb,hf] at H
  unfold degreeGateVectorSq
  refine (sum_le_sum (fun v _=>hVec v)).trans_eq ?_
  rw [←mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl (fun i _=>by rw [sum_div])

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
