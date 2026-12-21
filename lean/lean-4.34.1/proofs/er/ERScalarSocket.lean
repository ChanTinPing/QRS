module

public import ERHistoryEdgePrice
@[expose] public section

/-! A socket test may also inspect the two underlying scalar inputs.
The opposite input is the scalar message of the deleted branch. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {n : ℕ} (hs : Stationary hk H.ν H.U hd H.build)
    (F : H.J → Scalars → ℝ) (cf : ∀ i, Continuous (F i))

include hs in
theorem stationary_test (g : UnitInterval → ℝ) (cg : Continuous g) :
    avg (tag hd l) (fun j => raw H.ν H.U (fun (_ : Fin j.val → H.J) u => g (message hk u))) =
      avg H.ν (fun i => ∫ s, g s ∂(H.U i).toMeasure) := by
  let f (j : Z l) (i : H.J) (h : Fin j.val → H.J) (u : Inputs j.val) :=
    if H.build j h = i then g (message hk u) else 0
  have c (j i h) : Continuous (f j i h) := by
    unfold f
    split
    · exact cg.comp (continuous_message hk _)
    exact continuous_const
  have eq (j : Z l) :
      raw H.ν H.U (fun (_ : Fin j.val → H.J) u => g (message hk u)) =
        ∑ i, raw H.ν H.U (f j i) := by
    rw [← raw_sum _ _ univ (f j) (c j)]
    simp [f]
  simp_rw [eq]
  rw [avg_finset_sum']
  exact sum_congr rfl fun i _ => hs i g cg

def socketTest (b : Fin (n+1)) (h : Fin (n+1) → H.J) (u : Inputs (n+1)) :=
  F (h b) (message hk (tail b u),u b)

def otherTest (s : UnitInterval) :=
  avg H.ν (fun i => ∫ t, F i (s,t) ∂(H.U i).toMeasure)

include cf in
theorem other_cont : Continuous (otherTest H F) := by
  change Continuous (fun s : UnitInterval => ∑ i, H.ν.w i *
    (∫ t, F i (s,t) ∂(H.U i).toMeasure))
  apply continuous_finsetSum
  intro i _
  have hc : Continuous (fun s : UnitInterval => ∫ t, F i (s,t) ∂(H.U i).toMeasure) := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ:=(H.U i).toMeasure) (f:=fun s t => F i (s,t)) (cf i) isCompact_univ
  exact continuous_const.mul hc

include cf in
theorem socket_test (b : Fin (n+1)) :
    raw H.ν H.U (socketTest hk H F b) =
      raw H.ν H.U (fun (_ : Fin n → H.J) u => otherTest H F (message hk u)) := by
  let G (h : Fin (n+1) → H.J) (u : Inputs (n+1)) (i : H.J) :=
    if h b = i then F i (message hk (tail b u),u b) else 0
  have c (i) : Continuous (fun x : Inputs n × UnitInterval => F i (message hk x.1,x.2)) :=
    (cf i).comp (((continuous_message hk n).comp continuous_fst).prodMk continuous_snd)
  have d (i h) : Continuous (fun u => G h u i) := by
    unfold G
    split
    · apply (c i).comp (f:=fun u : Inputs (n+1) => (tail b u,u b))
      unfold tail
      fun_prop
    exact continuous_const
  have e (h u) : socketTest hk H F b h u = ∑ i, G h u i := by simp [socketTest,G]
  rw [show socketTest hk H F b = fun h u => ∑ i, G h u i from funext fun h => funext (e h)]
  rw [raw_sum H.ν H.U univ (fun i h u => G h u i) d]
  let R (i : H.J) (u : Inputs n) := ∫ t, F i (message hk u,t) ∂(H.U i).toMeasure
  have cr (i) : Continuous (R i) := by
    simpa [R] using continuous_parametric_integral_of_continuous (μ:=(H.U i).toMeasure)
      (f:=fun u t => F i (message hk u,t)) (c i) isCompact_univ
  unfold otherTest avg
  rw [raw_sum H.ν H.U univ (fun i (_ : Fin n → H.J) u => H.ν.w i * R i u)
    (fun i _ => continuous_const.mul (cr i))]
  apply sum_congr rfl
  intro i _
  rw [raw_scale]
  exact raw_pick H.ν H.U b i (fun _ u t => F i (message hk u,t)) (fun _ => c i)

include cf hs in
theorem scalar_socket :
    avg (tag hd l) (fun j => (2/((j.val:ℝ)+1)) *
      ∑ b : Fin (j.val+1), raw H.ν H.U (socketTest hk H F b)) =
      2 * avg (barePair H) (fun i => ∫ z, F i.2 z ∂scalarPair H i) := by
  have step (j : Z l) :
      2/((j.val:ℝ)+1) * (∑ b : Fin (j.val+1), raw H.ν H.U (socketTest hk H F b)) =
      2 * raw H.ν H.U (fun (_ : Fin j.val → H.J) u => otherTest H F (message hk u)) := by
    simp only [socket_test hk H F cf,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one]
    field_simp
  simp_rw [step]
  rw [Probe.scale,stationary_test hd hk H hs _ (other_cont H F cf),barePair,SATGraph.avg_joint]
  congr 1
  apply congrArg (avg _)
  funext a
  have int (i) : Integrable (F i) ((H.U a).toMeasure.prod (H.U i).toMeasure) :=
    (cf i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold otherTest avg
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    dsimp only [scalarPair]
    rw [integral_const_mul,integral_prod _ (int i)]
  exact fun i _ => (int i).integral_prod_left.const_mul _

#print axioms scalar_socket
end Response.ERLower.WordKernel
