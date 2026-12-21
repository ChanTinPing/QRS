module

public import ZigzagProfileAdmissible
public import ZigzagHighSparsePlacementWindow
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Residue FibreRepair
variable {n b : ℕ → ℕ} {a ε : ℝ}

def Uniform (n b : ℕ) (ε : ℝ) :=
  ∀ x k : ℕ, admissible n b x k → Tests n x (b-1) k ((n:ℝ)^(0.18:ℝ)) ε

theorem uniform (h : Peak n b a) (ha : 1 ≤ a) (he : 0 < ε) :
    ∀ᶠ i in atTop, Uniform (n i) (b i) ε := by
  by_contra hf
  rw [Filter.not_eventually,frequently_atTop] at hf
  unfold Uniform at hf
  push Not at hf
  choose u hu x k hk hfail using hf
  have hit : Tendsto u atTop atTop := tendsto_atTop.2 (fun z =>
    (eventually_ge_atTop z).mono fun i hi => hi.trans (hu i))
  have h' := take_peak h hit
  have hB := down_one h'
  have hs : ∀ᶠ i in atTop, 9499*(n ∘ u) i ≤ 10000*x i ∧ x i ≤ (n ∘ u) i :=
    Eventually.of_forall fun i => (hk i).1
  have hK := number_order (K:=k) (X:=x) h' (Eventually.of_forall hk)
  have hx := (part_order hB hs).1
  obtain ⟨r,d,hr,hd,hd',g⟩ := subpeak hB hs
  have h0 := take_peak hB hr
  have h1 := take_order hx hr
  have h2 := new_base (x:=x ∘ r) (take_order hK hr) h0.large h1
  have h3 : Peak (x ∘ r) (fun i => b (u (r i))-1) (1+(d-1)) := by
    rw [show 1+(d-1)=d by ring];exact g
  have h4 := old_base (topTilt_order (k:=k ∘ r) h3 h2) g.large h1
  have h5 := new_base (x:=x ∘ r) ((OrderAt.base h0.large).power 0.18) h0.large h1
  have h6 := tests_window (k:=k ∘ r) h0 g h1 h2 h4 (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) he h5 (by norm_num) (by linarith)
  obtain ⟨i,hi⟩ := h6.exists
  exact hfail (r i) hi

#print axioms uniform
end Response.Zigzag.Replica.Profile
