module

public import ERReverseCavity
@[expose] public section

/-! Exact conditional tests on the finite history sampler. The original
ordered positions are retained throughout a change of the parent. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n : ℕ} {J : Type} (hk : 2 ≤ k)

abbrev PhysicalWord (J : Type) (k n : ℕ) := Fin (n+1) → Tag J k

def localTags (B : (Fin n → J) → J) (h : Fin (n+1) → J) (w : Word k (n+1)) :
    PhysicalWord J k n := fun i => (record h (buildOut B h) w i).tag

def replaceParent (B : (Fin n → J) → J) (b : Fin (n+1)) (v : Half J k)
    (h : Fin n → J) (w : Word k n) :=
  localTags B (b.insertNth (α:=fun _ => J) v.1 h) (put b v.2 w)

theorem restore {X : Type} (b : Fin (n+1)) (h : Fin (n+1) → X) :
    b.insertNth (α:=fun _ => X) (h b) (tail b h) = h := by
  funext j
  by_cases e : j = b
  · simp [e]
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq e
  simp [tail]

variable [Fintype J] (ν : Probe.Law J) (U : J → ER.Law)
    (B : (Fin n → J) → J) (b : Fin (n+1)) (a : Tag J k)
    (f : PhysicalWord J k n → ℝ)

def starRead :=
  avg (sample hk ν U B) (fun w => if (w b).tag = a then f (fun i => (w i).tag) else 0)

def branch (h : Fin n → J) (u : Inputs n) :=
  if B h = a.1.1 then ν.w a.2.1 * (compatible a.1.2 a.2.2 *
    rate hk (U a.2.1) a.2.2 (message hk u) *
    cavityTest hk u a.1.2 (fun w => f (replaceParent B b a.2 h w))) else 0

theorem branch_cont (h : Fin n → J) : Continuous (branch hk ν U B b a f h) := by
  unfold branch
  split
  · exact continuous_const.mul ((continuous_const.mul
      ((rate_cont hk _ _).comp (continuous_message hk n))).mul (cavityTest_cont hk _ _))
  exact continuous_const

omit [Fintype J] in
theorem local_probe (h : Fin (n+1) → J) (w : Word k (n+1)) :
    (if localTags B h w b = a then f (localTags B h w) else 0) =
      if h b = a.2.1 then
        if B (tail b h) = a.1.1 then
          if outgoing w b = a.1.2 ∧ w b = a.2.2 then
            f (replaceParent B b a.2 (tail b h) (tail b w)) else 0
        else 0
      else 0 := by
  rcases a with ⟨⟨p,x⟩,q,y⟩
  have eq : localTags B h w b = ((p,x),q,y) ↔
      (B (tail b h) = p ∧ outgoing w b = x) ∧ h b = q ∧ w b = y := by
    simp [localTags,record,buildOut]
  simp only [eq]
  split_ifs with h₁ h₂ h₃ h₄
  · simp only [replaceParent,put,← h₂,← h₄.2,restore]
  all_goals tauto

theorem branch_read : starRead hk ν U B b a f = raw ν U (branch hk ν U B b a f) := by
  let G (h : Fin n → J) (u : Inputs n) (t : UnitInterval) :=
    if B h = a.1.1 then compatible a.1.2 a.2.2 * tilted hk a.2.2 (message hk u) t *
      cavityTest hk u a.1.2 (fun w => f (replaceParent B b a.2 h w)) else 0
  have cg (h) : Continuous (fun z : Inputs n × UnitInterval => G h z.1 z.2) := by
    unfold G
    split
    · have hcont : Continuous (fun z : Inputs n × UnitInterval => (message hk z.1,z.2)) :=
        ((continuous_message hk n).comp continuous_fst).prodMk continuous_snd
      exact (continuous_const.mul ((tilted_cont hk _).comp hcont)).mul
        ((cavityTest_cont hk _ _).comp continuous_fst)
    exact continuous_const
  rw [starRead,sample_avg]
  simp only [marked,SATGraph.avg_push]
  refine Eq.trans ?_ ((raw_pick ν U b a.2.1 G cg).trans ?_)
  · apply congrArg (raw ν U)
    funext h u
    change avg (conditional hk u)
      (fun w => if localTags B h w b = a then f (localTags B h w) else 0) = _
    simp_rw [local_probe B b a f]
    by_cases h₁ : h b = a.2.1 <;> by_cases h₂ : B (tail b h) = a.1.1 <;>
      simp only [h₁,h₂,G,↓reduceIte,avg_const]
    exact cavity_read hk u b a.1.2 a.2.2 (fun w => f (replaceParent B b a.2 (tail b h) w))
  rw [← raw_scale]
  apply congrArg (raw ν U)
  funext h u
  by_cases he : B h = a.1.1 <;>
    simp [branch,G,he,integral_mul_const,integral_const_mul,rate]

#print axioms branch_read
end Response.ERLower.WordKernel
