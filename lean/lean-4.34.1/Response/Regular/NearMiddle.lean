module

public import Response.Regular.AlmostUnit
@[expose] public section

open Real Filter Topology Response.ER Response.ER.Profile
noncomputable section
namespace Response.Regular

theorem near_middle {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ d, MiddleBand k d →
      ∃ n : ℕ, ∀ p : Probe.Law (Fin k × Fin k),
        AlmostUnit (balancedMatrix k p) n → MiddleCase δ (balancedMatrix k p) →
        (∀ a, 0 < legalMass p a) ∧ colourExponent d p ≤ 0.61/k := by
  filter_upwards [middle_exponent hδ hu ht,eventually_ge_atTop (3:ℕ)] with k result hk
  intro d win
  have h : 2 < (k:ℝ) := by exact_mod_cast (show 2 < k by omega)
  have kp : 0 < (k:ℝ) := by linarith
  by_contra! bad
  choose p unit mid lose using bad
  obtain ⟨q,φ,u,z⟩ := law_subsequence p
  have b := almost_unit_limit (p:=p ∘ φ) z u kp.le (fun i => unit (φ i))
  have g := middle_case_limit (x:=fun i => balancedMatrix k (p (φ i)))
    (y:=balancedMatrix k q) (fun i j => (z (i,j)).const_mul (k:ℝ)) (fun i => mid (φ i))
  have n := legal_pos h b
  have l : colourExponent d q < 0.61/k := by
    unfold colourExponent
    rw [legal_rate kp _ b]
    exact (result d win _ b g.1 g.2).trans_lt
      ((div_lt_div_iff_of_pos_right kp).mpr (by norm_num))
  have pos : ∀ᶠ i in atTop, ∀ a, 0 < legalMass (p (φ i)) a :=
    eventually_all.mpr fun a =>
      (legal_limit (p:=p ∘ φ) z a).eventually (lt_mem_nhds (n a))
  obtain ⟨i,m,f⟩ := (pos.and ((pair_rate_limit (p:=p ∘ φ) z n d).eventually
    (gt_mem_nhds l))).exists
  exact f.not_ge (lose (φ i) m).le

end Response.Regular
