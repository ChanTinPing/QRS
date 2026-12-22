module

public import TerminalDegreeAdaptiveCensoredJoint
public import CriticalQueryTrueNeighborArrival
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
noncomputable section
variable {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]

def degreeSite (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  hostHits G u univ

theorem terminal_seed_fraction_eq_degree_ratio
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (u : V) (hu : (degreeSite G u).Nonempty) (hs : H≤G) :
    terminalSeedDegreeFraction (uniformRootLaw (degreeSite G u) hu)
        (fun (_ : Unit) v => decide (H.Adj u v)) () =
      ((degreeSite H u).card:ℝ)/(degreeSite G u).card := by
  classical
  unfold terminalSeedDegreeFraction probability
  let N := degreeSite G u
  let M := degreeSite H u
  have hM : M ⊆ N := by
    intro v hv
    have hv' : H.Adj u v := by simpa [M,degreeSite,hostHits] using hv
    simpa [N,degreeSite,hostHits] using hs hv'
  calc
    _ = ∑ v : V, if v∈M then (1:ℝ)/N.card else 0 := by
      apply sum_congr rfl
      intro v _
      by_cases h : H.Adj u v
      · have hm : v∈M := by simp [M,degreeSite,hostHits,h]
        have hn := hM hm
        simp [h,uniformRootLaw,hm,show v∈degreeSite G u from hn,N]
      · have hm : v∉M := by simp [M,degreeSite,hostHits,h]
        simp [h,hm]
    _ = ((degreeSite H u).card:ℝ)/(degreeSite G u).card := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      simp [M,N,div_eq_mul_inv]

theorem degree_probability_exist_le {I : Type*} [Fintype I] (P : FiniteLaw Ω)
    (t : I→Ω→Prop) :
    probability P (fun x=>∃ u,t u x)≤∑ u,probability P (t u) := by
  classical
  unfold probability
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases he : ∃ u, t u x
  · rw [ite_eq_left he]
    obtain ⟨u,hu'⟩:=he
    exact (le_of_eq (ite_eq_left hu').symm).trans
      (single_le_sum (f:=fun v : I=>if t v x then P.mass x else 0)
        (fun _ _=>ite_nonneg (P.nonneg x) le_rfl) (mem_univ u))
  · rw [ite_eq_right he]
    exact sum_nonneg (fun _ _=>ite_nonneg (P.nonneg x) le_rfl)

/-- The two-sided bad degree event is a single all-anchor union bound.
The relative centre may depend on the anchor; (q) and the sample
size in the bound may be taken uniform. -/
theorem terminal_degree_uniform_ratio_gate
    (P : FiniteLaw Ω) (G : SimpleGraph V) (H : Ω→SimpleGraph V)
    [DecidableRel G.Adj] [∀ x, DecidableRel (H x).Adj]
    (hu : ∀ u, (degreeSite G u).Nonempty)
    (hs : ∀ x,0<P.mass x→H x≤G)
    (n : ℕ) (q δ : ℝ)
    (hTail : ∀ u,probability P (fun x=>
      terminalSeedDegreeFraction (uniformRootLaw (degreeSite G u) (hu u))
          (fun y v=>decide ((H y).Adj u v)) x≤(1-3*δ)*q ∨
      (1+3*δ)*q≤terminalSeedDegreeFraction (uniformRootLaw (degreeSite G u) (hu u))
          (fun y v=>decide ((H y).Adj u v)) x)≤4*Real.exp (-(n:ℝ)*q*δ^2/16)) :
    probability P (fun x=>∃ u,
      ((degreeSite (H x) u).card:ℝ)≤(1-3*δ)*q*(degreeSite G u).card ∨
      (1+3*δ)*q*(degreeSite G u).card≤(degreeSite (H x) u).card) ≤
      (Fintype.card V:ℝ)*4*Real.exp (-(n:ℝ)*q*δ^2/16) := by
  classical
  let f := fun (u : V) (x : Ω) =>
    terminalSeedDegreeFraction (uniformRootLaw (degreeSite G u) (hu u))
       (fun y v=>decide ((H y).Adj u v)) x
  let t := fun (u : V) (x : Ω) => f u x≤(1-3*δ)*q ∨ (1+3*δ)*q≤f u x
  have hPoint (x : Ω) (hx : 0<P.mass x) (u : V) :
      f u x = ((degreeSite (H x) u).card:ℝ)/(degreeSite G u).card := by
    exact terminal_seed_fraction_eq_degree_ratio G (H x) u (hu u) (hs x hx)
  let bad := fun (x : Ω) => ∃ u,
    ((degreeSite (H x) u).card:ℝ)≤(1-3*δ)*q*(degreeSite G u).card ∨
    (1+3*δ)*q*(degreeSite G u).card≤(degreeSite (H x) u).card
  have hMono := degree_probability_mono_on_support P bad (fun x=>∃ u,t u x) (by
    intro x hx he
    obtain ⟨u,hh⟩:=he
    use u
    change f u x≤_ ∨ _≤f u x
    rw [hPoint x hx u]
    have hn : 0<((degreeSite G u).card:ℝ) := by exact_mod_cast card_pos.mpr (hu u)
    exact hh.elim (fun h=>Or.inl ((div_le_iff₀ hn).mpr h))
      (fun h=>Or.inr ((le_div_iff₀ hn).mpr h)))
  refine hMono.trans ?_
  calc
    probability P (fun x=>∃ u,t u x)≤∑ u,probability P (t u) := degree_probability_exist_le P t
    _≤∑ _u : V, (4*Real.exp (-(n:ℝ)*q*δ^2/16)) := sum_le_sum (fun u _=>hTail u)
    _=_ := by simp [nsmul_eq_mul,mul_assoc]

#print axioms terminal_seed_fraction_eq_degree_ratio
#print axioms terminal_degree_uniform_ratio_gate
end
end JSP960.TerminalDegreeAdaptive
