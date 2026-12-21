module

public import CriticalQueryActualHostBins
public import CriticalQueryFIFORegulator
@[expose] public section

/-!
# Truncated host Poisson equation for the *processed* signed codegree sum
This is separate from active-bin cohort mixing. Since only a fixed number
of powers is needed, use g=(I+K+...+K^{s-1})f, with an exact residual K^s f.
On an actual FIFO run the processing tally becomes a uniform martingale
bound, an explicit old-exposure bias, and only the live boundary and
root injections. No infinite resolvent is needed.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [Fintype V]

def finitePotential (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (f : V→ℝ) (s : ℕ) (x : V) : ℝ :=
  ∑ i ∈ range s, (hostStep G p)^[i] f x

theorem hostStep_batch_sum {I : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (F : Finset I) (u : I→V→ℝ) (x : V) :
    hostStep G p (fun z => ∑ i∈F,u i z) x = ∑ i∈F,hostStep G p (u i) x := by
  unfold hostStep
  rw [sum_comm,mul_sum]

/-- Literal finite Poisson equation. The residual may be bounded by the
true host spectral contraction without any iid or stationarity assumption
about the visited labels. -/
theorem finitePotential_equation (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (f : V→ℝ) (s : ℕ) (x : V) :
    finitePotential G p f s x-hostStep G p (finitePotential G p f s) x =
      f x-(hostStep G p)^[s] f x := by
  unfold finitePotential
  rw [hostStep_batch_sum]
  have he (j : ℕ) : hostStep G p ((hostStep G p)^[j] f) x =
      (hostStep G p)^[j+1] f x := by rw [Function.iterate_succ_apply']
  simp_rw [he]
  have hA := sum_range_succ (fun j => (hostStep G p)^[j] f x) s
  have hB := sum_range_succ' (fun j => (hostStep G p)^[j] f x) s
  simp only [Function.iterate_zero,id_eq] at hB
  linarith

theorem finitePotential_uniform (G : SimpleGraph V) [DecidableRel G.Adj] (p Δ : ℝ)
    (hp : 0≤p) (hΔ : 0≤Δ) (hfD : ∀ x, degreeReal G x≤Δ)
    (f : V→ℝ) (b : ℝ) (hb : 0≤b) (hf : ∀ x, |f x|≤b) (s : ℕ) (x : V) :
    |finitePotential G p f s x| ≤ b*(∑ i∈range s,(p*Δ)^i) := by
  have he (j : ℕ) : ∀ z, |(hostStep G p)^[j] f z|≤(p*Δ)^j*b := by
    induction j with
    | zero => simpa using hf
    | succ j ih =>
      intro z
      rw [Function.iterate_succ_apply']
      apply (hostStep_sup G p hp _ _ _ (by positivity) ih hfD z).trans_eq
      rw [pow_succ]
      ring
  unfold finitePotential
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum fun i _ => he i x).trans_eq (by rw [← sum_mul,mul_comm])

/-- Every processed parent contributes one signed-term to the sum.
Restart positions contribute only their actual injected potential;
those steps may be kept, rather than conditioning on an event with
a deterministic number of components. -/
theorem processed_tally_telescope (q move err injected residual : ℕ→ℝ) (n : ℕ)
    (hstep : ∀ i<n, q (i+1)-q i = err i-move i+residual i+injected i) :
    (∑ i∈range n,move i)=q 0-q n+(∑ i∈range n,err i)+
      (∑ i∈range n,residual i)+(∑ i∈range n,injected i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ]
    have hh := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    linarith [hstep n (Nat.lt_succ_self _)]

/-- Quantitative pathwise counterpart of the Poisson-equation trick.
Signs in the whole sum of martingale and predictable errors are retained
up to the final two absolute values. -/
theorem processed_tally_abs (q move err injected residual : ℕ→ℝ) (n : ℕ)
    (hstep : ∀ i<n, q (i+1)-q i = err i-move i+residual i+injected i)
    (E Q J R : ℝ) (hE : |∑ i∈range n,err i|≤E)
    (hQ : |q 0-q n|≤Q) (hJ : |∑ i∈range n,injected i|≤J)
    (hR : |∑ i∈range n,residual i|≤R) :
    |∑ i∈range n,move i|≤Q+E+R+J := by
  rw [processed_tally_telescope q move err injected residual n hstep]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hQ hE)) hR)) hJ)

/-- Real pop identity supplied to the processed tally. The test has no
required sign. At restart use the separately exact root injection. -/
theorem queueWeight_potential_pop [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (f : V→ℝ) (s : ℕ) (T : LiveState V) (x : V) (rest born : List V)
    (h : T.queue.current=x::rest) :
    let g := finitePotential G p f s
    queueWeight g (actualPop G T x born)-queueWeight g T =
      (FIFO.weight g born-hostStep G p g x)-f x+(hostStep G p)^[s] f x := by
  dsimp only
  rw [queueWeight_pop G _ T x rest born h]
  linarith [finitePotential_equation G p f s x]

#print axioms queueWeight_potential_pop
#print axioms finitePotential_equation
#print axioms finitePotential_uniform
#print axioms processed_tally_abs
end
end JSP960.CriticalQuery.FixedSample
