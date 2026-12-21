module

public import Response.Regular.LowCentre
@[expose] public section

open Real Finset Filter Topology Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Low
variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {p η : ℝ} (g : FixedInput C n p)

def region (p η t : ℝ) (l : Probe.Law (TwoWords C n)) :=
  approximate p t l Prod.fst ∧ approximate p t l Prod.snd ∧
  (∀ a, (inducedLaw wordPorts l).w a.swap = (inducedLaw wordPorts l).w a) ∧
  (∀ i j : C, fiber centres l.w (some i,some j) ≤ η/((Fintype.card C:ℝ)-1))

def majorant (C : Type) [Fintype C] [DecidableEq C] (n m N : ℕ) (p η t A : ℝ) :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (φ : E × Bool ≃ V × Fin (n+1)) (h : 0 < Fintype.card V) (s : Finset (V → TwoWords C n)),
    Fintype.card V = N → Fintype.card E = m →
    (∀ x ∈ s, region p η t (sample x h)) →
      (∑ x ∈ s, matching Prod.swap (labels φ wordPorts x)) /
        exp (N*(2*rate (Fintype.card C) (n+1) p)) ≤ A

include g in
theorem tail (lo : LowOverlap C n p η) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, ∀ t : ℝ, 0 < t → t ≤ r →
      majorant C n m N p η t (central C n m N p ε /
        exp (N*(2*rate (Fintype.card C) (n+1) p)) + ε) := by
  obtain ⟨r,pos,bound⟩ := isolated g lo he
  let R := 2*rate (Fintype.card C) (n+1) p
  have gap : R-r < R-r/2 := by linarith
  have z : Tendsto (fun i : ℕ => (i:ℝ) * (r/2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  refine ⟨r,pos,?_⟩
  filter_upwards [count (wordPorts (C:=C) (d:=n)) Prod.swap_swap gap,
    z.eventually (eventually_ge_atTop (-log ε))] with N pay big
  intro m t ht hr V E _ _ _ _ φ h s e em ok
  let near := fun x : V → TwoWords C n => ∀ a, |(sample x h).w a - pairedLaw p a| ≤ ε
  have a := central_bound (p:=p) (ε:=ε) φ h (s.filter near)
    (fun x hx => ⟨(ok x (mem_filter.mp hx).1).2.2.1,(mem_filter.mp hx).2⟩)
  rw [e,em] at a
  have b := pay φ h (s.filter fun x => ¬ near x) e (fun x hx => by
    obtain ⟨ha,hb,sym,cap⟩ := ok x (mem_filter.mp hx).1
    exact ⟨sym,bound t ht hr _ ha hb (fun i j => sym (j,i)) cap (mem_filter.mp hx).2⟩)
  rw [← sum_filter_add_sum_filter_not s near,add_div]
  refine add_le_add (div_le_div_of_nonneg_right a (exp_pos _).le)
    ((div_le_div_of_nonneg_right b (exp_pos _).le).trans ?_)
  change exp (N * (R-r/2)) / exp (N * R) ≤ ε
  rw [← exp_sub,← Real.le_log_iff_exp_le he]
  linarith only [big]

end Response.Regular.Low
