module

public import CriticalQueryPerronSmoothing
public import CriticalQueryAdaptiveBinBudget
@[expose] public section

/-!
# Whole-bin error from actual terminal-host codegree columns and FIFO cohorts
Use the centered Perron residual for all deterministic host labels in the
signed history bounds. For a fixed old-endpoint bin the initial direction
is its current parent's physical label, which may be chosen adaptively.
On the good event valid for every label, nothing is conditioned on that
choice. The (small) coefficient distortion is charged by total slots.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
variable {V J : Type*} [Fintype V] [DecidableEq V]
noncomputable section

def codegreeResidual (G : SimpleGraph V) [DecidableRel G.Adj] (φ : V→ℝ) (y x : V) : ℝ :=
  codegreeOff G x y - coeff (fun z => codegreeOff G z y) φ * φ x

theorem codegreeResidual_orthogonal (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V→ℝ) (y : V) (hφ : 0<hostDot φ φ) :
    hostDot (codegreeResidual G φ y) φ=0 := by
  have he : hostDot φ φ = ∑ z, (φ z)^2 := by simp [hostDot,pow_two]
  rw [he] at hφ
  exact coefficient_center_exact (fun z => codegreeOff G z y) φ hφ.ne'

theorem codegree_perron_close_nominal [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V→ℝ) (y : V) (D ε η : ℝ) (hD : 0≤D) (hε : 0≤ε) (hε1 : ε≤1)
    (hη : 0≤η) (hη1 : η≤1/2)
    (hdeg : ∀ x, |degreeReal G x-D|≤ε*D) (hφ : ∀ x, |φ x-1|≤η)
    (x : V) :
    |coeff (fun z => codegreeOff G z y) φ*φ x-D^2/(Fintype.card V:ℝ)| ≤
      (24*η*(D^2+3*ε*D^2+2*D)+(3*ε*D^2+2*D))/(Fintype.card V:ℝ) := by
  let N : ℝ := Fintype.card V
  let C := fun z => codegreeOff G z y
  have hN : 0<N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hc (z : V) : 0≤C z := by
    unfold C codegreeOff
    split <;> positivity
  have he := coeff_perron_distortion C φ η hη hη1 hc hφ x
  have hcol := codegree_col_vs_degree G y D ε hD hε hε1 hdeg
  change |(∑ x,C x)-D^2| ≤ _ at hcol
  have hi : |(∑ x,C x)/N-D^2/N| ≤ (3*ε*D^2+2*D)/N := by
    rw [← sub_div,abs_div,abs_of_pos hN]
    exact (div_le_div_iff_of_pos_right hN).mpr hcol
  have hj : (∑ x,C x)/N ≤ (D^2+3*ε*D^2+2*D)/N := by
    apply (div_le_div_iff_of_pos_right hN).mpr
    have hh := (abs_le.mp hcol).2
    linarith
  change |coeff C φ*φ x-D^2/N| ≤ _
  apply (abs_sub_le _ ((∑ z,C z)/N) _).trans
  change |coeff C φ*φ x-(∑ z,C z)/N|+|(∑ z,C z)/N-D^2/N| ≤ _
  apply (add_le_add (he.trans (mul_le_mul_of_nonneg_left hj (by positivity))) hi).trans_eq
  ring

/-- Combine the previous batch martingale/partial-child ledger with the
actual host's Perron contraction. In all applications supposing an ancestor
cohort prefix length greater than the cohort size is harmless: 'take'
bounds it by the same W. -/
theorem codegree_residual_prefix (G : SimpleGraph V) [DecidableRel G.Adj]
    (p ξ ω : ℝ) (φ : V→ℝ) (y : V) (hφnorm : 0<hostDot φ φ) (hω : 0≤ω)
    (hφ : ∀ x, hostStep G p φ x=ξ*φ x)
    (hcontract : ∀ h, hostDot h φ=0 → euclid (hostStep G p h)≤ω*euclid h)
    (C : ℕ→List V) (W b E : ℝ) (hb : 0≤b)
    (hrows : ∀ x, |codegreeResidual G φ y x|≤b)
    (s : ℕ) (hwidth : ((C s).length:ℝ)≤W)
    (hdr : ∀ i<s, ∀ h, ∃ k,
      |weight ((hostStep G p)^[i] (codegreeResidual G φ y)) ((C i).take h) -
      weight ((hostStep G p)^[i+1] (codegreeResidual G φ y)) ((C (i+1)).take k)|≤E)
    (l : ℕ) :
    |weight (codegreeResidual G φ y) ((C 0).take l)| ≤
      s*E + W*(ω^s*(√(Fintype.card V:ℝ)*b)) := by
  let f := codegreeResidual G φ y
  let T := hostStep G p
  obtain ⟨k,hk⟩ := prefix_propagation C (fun j => T^[j] f) E s 0 l
    (fun i hi h => hdr i (by simpa only [zero_add] using hi) h)
  simp only [zero_add,Function.iterate_zero,id_eq] at hk
  have hLim (x : V) : |T^[s] f x|≤ω^s*(√(Fintype.card V:ℝ)*b) :=
    (centered_iterates_uniform G p ξ ω φ f hω hφ
      (codegreeResidual_orthogonal G φ y hφnorm) hcontract s x).trans
      (mul_le_mul_of_nonneg_left (euclid_le_sqrt_card f b hb hrows) (pow_nonneg hω _))
  have hwt := weight_abs_le (T^[s] f) ((C s).take k) _ (fun x _ => hLim x)
  have hlen' : ((C s).take k).length ≤ (C s).length := by simp
  have hlen : (((C s).take k).length:ℝ) ≤ W :=
    (show (((C s).take k).length:ℝ) ≤ (C s).length by exact_mod_cast hlen').trans hwidth
  have hLL : |weight (T^[s] f) ((C s).take k)|≤W*(ω^s*(√(Fintype.card V:ℝ)*b)) :=
    hwt.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
  have he := abs_sub_le (weight f ((C 0).take l)) (weight (T^[s] f) ((C s).take k)) 0
  simp only [sub_zero] at he
  exact he.trans (add_le_add hk hLL)

/-- Direct join of the two cohort score bounds and the actual host's
nominal codegree D²/N comparison; the coefficient error is paid once
per visible slot instead of by multiplying the number of bins. -/
theorem actual_host_all_bins [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V→ℝ) (y : V) (D ε η : ℝ) (hD : 0≤D) (hε : 0≤ε) (hε1 : ε≤1)
    (hη : 0≤η) (hη1 : η≤1/2)
    (hdeg : ∀ x, |degreeReal G x-D|≤ε*D) (hφ : ∀ x, |φ x-1|≤η)
    (curr next : List V) (B W : ℝ) (bins : Finset J) (off len : J→ℕ)
    (hcurr : ∀ k, |weight (codegreeResidual G φ y) (curr.take k)|≤B)
    (hnext : ∀ k, |weight (codegreeResidual G φ y) (next.take k)|≤B)
    (hW : ∑ j∈bins, ((segment (curr++next) (off j) (len j)).length:ℝ) ≤ W) :
    (∑ j∈bins, |weight (fun x => codegreeOff G x y) (segment (curr++next) (off j) (len j)) -
      (D^2/(Fintype.card V:ℝ))*(segment (curr++next) (off j) (len j)).length|) ≤
      4*B*bins.card+((24*η*(D^2+3*ε*D^2+2*D)+(3*ε*D^2+2*D))/(Fintype.card V:ℝ))*W := by
  apply all_deep_bins (codegreeResidual G φ y) _ curr next bins off len _ _ _ _
    hcurr hnext _ (by positivity) hW
  intro x
  unfold codegreeResidual
  rw [sub_sub_cancel]
  exact codegree_perron_close_nominal G φ y D ε η hD hε hε1 hη hη1 hdeg hφ x

#print axioms codegree_residual_prefix
#print axioms actual_host_all_bins
end
end JSP960.CriticalQuery.FixedSample
