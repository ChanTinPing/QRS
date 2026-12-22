module

public import CriticalQueryActualWidthFromDrift
public import CriticalQueryTrueJointChronology
@[expose] public section

/-! A width estimate from the *true* exploration, without using the
conclusion of a comparison theorem. A feedback proportional to the
maximal active width is absorbed if its coefficient is at most 1/4. -/
namespace JSP960.CriticalQuery.FixedSample.TrueChronology
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}

def finiteMaxWidth (C : TrueChronology G P S K) : ℕ :=
  (range (K+1)).sup (fun i=>(active (C.state i).queue).length)

theorem actual_queue_from_linear_feedback (C : TrueChronology G P S K) (hS : S⊆P)
    (μ : ℕ→ℝ) (A E α : ℝ) (_hA0 : 0≤A) (hα : 0≤α) (hα' : α≤1/4)
    (hNoise : ∀ n≤K,
      |∑ i∈range n,(C.netOffspring i-(if i∈C.popIndices then μ i-1 else 0))|≤E)
    (hDrift : (∑ i∈range K,if i∈C.popIndices then |μ i-1| else 0)
      ≤A+α*C.finiteMaxWidth) :
    (C.finiteMaxWidth:ℝ)≤2+4*(E+A) ∧
      ∀ n≤K, C.rootCount n≤2+4*(E+A) := by
  let M := C.finiteMaxWidth
  let e := E+A+α*(M:ℝ)
  have hSum (n : ℕ) (hn : n≤K) : |∑ i∈range n,C.netOffspring i|≤e := by
    let d := fun i=>if i∈C.popIndices then μ i-1 else 0
    have hD : |∑ i∈range n,d i|≤A+α*(M:ℝ) := by
      apply (abs_sum_le_sum_abs _ _).trans
      have hE : (∑ i∈range n,|d i|)≤∑ i∈range K,|d i| :=
        sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _=>abs_nonneg _)
      apply hE.trans
      simpa only [d,apply_ite abs,abs_zero,M] using hDrift
    have hEq : (∑ i∈range n,C.netOffspring i)=
        (∑ i∈range n,(C.netOffspring i-d i))+∑ i∈range n,d i := by
      rw [sum_sub_distrib]
      ring
    rw [hEq]
    exact (abs_add_le _ _).trans ((add_le_add (hNoise n hn) hD).trans_eq (by dsimp [e]; ring))
  have he : 0≤e := (abs_nonneg _).trans (hSum 0 (Nat.zero_le _))
  have hb (n : ℕ) (hn : n≤K) :
      C.rootCount n≤e+1 ∧ C.queueLen n≤2*e+1 :=
    C.actual_width_and_roots hS e he hSum n hn
  have hM : (M:ℝ)≤2*e+1 := by
    classical
    let f := fun i=>(active (C.state i).queue).length
    have hAt : ∃ i ∈ range (K+1), (range (K+1)).sup f=f i :=
      Finset.exists_mem_eq_sup (range (K+1)) (by simp : (range (K+1)).Nonempty) f
    obtain ⟨i,hi,heq⟩ := hAt
    change (((range (K+1)).sup f:ℕ):ℝ)≤_
    rw [heq]
    exact (hb i (Nat.le_of_lt_succ (mem_range.mp hi))).2
  have hM0 : 0≤(M:ℝ) := Nat.cast_nonneg _
  have hQ := mul_le_mul_of_nonneg_right hα' hM0
  have hs : (M:ℝ)≤2+4*(E+A) := by
    dsimp only [e] at hM
    linarith
  refine ⟨hs,fun n hn=>(hb n hn).1.trans ?_⟩
  have hA := mul_le_mul_of_nonneg_left hs hα
  have hC := mul_le_mul_of_nonneg_right hα' (show 0≤2+4*(E+A) from hM0.trans hs)
  have hE0 : 0≤E := (abs_nonneg _).trans (hNoise 0 (Nat.zero_le _))
  dsimp only [e]
  linarith

#print axioms actual_queue_from_linear_feedback
end
end JSP960.CriticalQuery.FixedSample.TrueChronology
