module

public import RegularNearSecond
@[expose] public section

open Finset Real Filter Topology Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

/-- The full positive side of the inner window, with only the bracket on the root. -/
def RateWindow (k d : ℕ) (p : ℝ) : Prop :=
  p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) ∧ 0 < warningRate k d p ∧
  1-1700*(log k/k) ≤ deficit k d ∧ deficit k d ≤ 4

private theorem overlap_window {k d : ℕ} {p : ℝ}
    (hk : 1000 ≤ (k:ℝ)) (hl : 1001 ≤ log k)
    (win : RateWindow k d p) (a : 0 ≤ deficit k d)
    (shift : k*(warningRate k d p - annealed k d) ∈ Set.Icc (-0.503:ℝ) (-0.498)) :
    Overlap.Window k d ∧ annealed k d ≤ warningRate k d p + 0.503/k := by
  have h : 0 < (k:ℝ) := by linarith
  have hp : 0 < (k:ℝ)-1 := by linarith
  have b := win.2.2.2
  have g : log k - 1 ≤ log ((k:ℝ)-1) := by
    have l := log_le_log (by positivity) (show (k:ℝ)/2 ≤ k-1 by linarith)
    rw [log_div h.ne' (by norm_num)] at l
    linarith only [l,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have u := log_le_log hp (show (k:ℝ)-1 ≤ k by linarith)
  have z : 0.498 ≤ (k:ℝ)*annealed k d := by
    linarith only [shift.2,mul_pos h win.2.1]
  refine ⟨⟨hk,by linarith,?_,?_,?_⟩,?_⟩
  · rw [le_div_iff₀ hp]
    unfold deficit at b
    linarith only [b,hl,mul_le_mul_of_nonneg_right u hp.le]
  · rw [div_le_iff₀ hp]
    unfold deficit at a
    linarith only [a,mul_le_mul_of_nonneg_right g hp.le,hk,hl,
      mul_le_mul_of_nonneg_left hl h.le,
      mul_le_mul_of_nonneg_right hk (show 0 ≤ log k by linarith)]
  · change 0.495/((k:ℝ)-1) ≤ annealed k d
    rw [div_le_iff₀ hp]
    apply le_of_mul_le_mul_right _ h
    linarith only [mul_le_mul_of_nonneg_right z hp.le,hk]
  · rw [← sub_le_iff_le_add',le_div_iff₀ h]
    linarith only [shift.1]

/-- The ordinary and warning exponents are compared before any intermediate-pair
bound is applied. This keeps the excess over the two warning exponents uniform. -/
theorem uniform_rate_window :
    ∀ᶠ k : ℕ in atTop, ∀ d p, RateWindow k d p →
      Overlap.Window k d ∧ annealed k d ≤ warningRate k d p + 0.503/k := by
  have u := window_transfer 2
    (fun k _ p => p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)))
    (fun k d p => k*(warningRate k d p - annealed k d) ∈ Set.Icc (-0.503:ℝ) (-0.498)) (by
      intro α f r j p hr hj h
      exact (rate_shift hr hj (band_of_interval hr h)).eventually
        (Icc_mem_nhds (by norm_num) (by norm_num)))
  have top : Tendsto (fun i : ℕ => i) atTop atTop := tendsto_id
  filter_upwards [u,eventually_ge_atTop (1000:ℕ),
    (log_grows top).eventually (eventually_ge_atTop 1001),
    (log_ratio top).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1700))] with k w hk l q
  intro d p m
  have a : 0 ≤ deficit k d := by linarith only [q,m.2.2.1]
  refine overlap_window (by exact_mod_cast hk) l m a (w d p ?_ m.1)
  have b := m.2.2.2
  unfold deficit at a b
  exact abs_le.mpr ⟨by linarith only [a,b,l],by linarith only [a,l]⟩

theorem near_middle_window {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ d r, RateWindow k d r →
      ∃ n : ℕ, ∀ p : Probe.Law (Fin k × Fin k),
        AlmostUnit (balancedMatrix k p) n → MiddleCase δ (balancedMatrix k p) →
        (∀ a, 0 < legalMass p a) ∧ colourExponent d p ≤ 2*warningRate k d r + 0.61/k := by
  have growing := (log_grows (show Tendsto (fun i : ℕ => i) atTop atTop
    from tendsto_id)).const_mul_atTop (sq_pos_of_pos hδ)
  filter_upwards [uniform_rate_window, growing.eventually (eventually_ge_atTop 512),
    eventually_ge_atTop (3:ℕ)] with k result hb hk
  intro d r win
  obtain ⟨window,upper⟩ := result d r win
  have h : 2 < (k:ℝ) := by exact_mod_cast (show 2 < k by omega)
  have kp : 0 < (k:ℝ) := by linarith
  by_contra! bad
  choose p unit mid lose using bad
  obtain ⟨q,φ,u,z⟩ := law_subsequence p
  have b := almost_unit_limit (p:=p ∘ φ) z u kp.le (fun i => unit (φ i))
  have g := middle_case_limit (x:=fun i => balancedMatrix k (p (φ i)))
    (y:=balancedMatrix k q) (fun i j => (z (i,j)).const_mul (k:ℝ)) (fun i => mid (φ i))
  have n := legal_pos h b
  have l : colourExponent d q < 2*warningRate k d r + 0.61/k := by
    unfold colourExponent
    rw [legal_rate kp _ b]
    have card : (k:ℝ) = Fintype.card (Fin k) := by rw [Fintype.card_fin]
    have gap := Overlap.gap window b card hδ hu ht hb g.1 g.2
    rw [matrix_exponent h d card b]
    change 2*annealed k d + _ < _
    have margin : (2:ℝ)*(0.503/k) + (-0.4)/k < 0.61/k := by
      rw [← mul_div_assoc,← add_div]
      exact (div_lt_div_iff_of_pos_right kp).mpr (by norm_num)
    linarith only [margin,gap,upper]
  have pos : ∀ᶠ i in atTop, ∀ a, 0 < legalMass (p (φ i)) a :=
    eventually_all.mpr fun a =>
      (legal_limit (p:=p ∘ φ) z a).eventually (lt_mem_nhds (n a))
  obtain ⟨i,m,f⟩ := (pos.and ((pair_rate_limit (p:=p ∘ φ) z n d).eventually
    (gt_mem_nhds l))).exists
  exact f.not_ge (lose (φ i) m).le

theorem ordinary_middle_window {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ d r, RateWindow k d r →
      ∃ n : ℕ, ∀ᶠ N : ℕ in atTop,
        ∀ {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
        (v : I × Bool → V) (s : Finset (V → Fin k × Fin k)), Fintype.card V = N →
        (∀ x, histogram v x = d) →
        (∀ a ∈ s, AlmostUnit (measuredOverlap k a) n ∧ MiddleCase δ (measuredOverlap k a)) →
        pairCount v s 0 ≤ exp (N * (2*warningRate k d r + 0.62/k)) := by
  filter_upwards [near_middle_window hδ hu ht,eventually_ge_atTop (1:ℕ)] with k result hk
  intro d r win
  obtain ⟨n,good⟩ := result d r win
  have h : 0 < (k:ℝ) := by exact_mod_cast hk
  have gap : 2*warningRate k d r + 0.61/k < 2*warningRate k d r + 0.62/k :=
    add_lt_add_right ((div_lt_div_iff_of_pos_right h).mpr (by norm_num)) _
  refine ⟨n,?_⟩
  filter_upwards [polynomial_payment gap (k*k) d,eventually_ge_atTop (1:ℕ)] with N u ln
  intro V I _ _ _ _ v s card reg typ
  subst N
  have pos : 0 < (Fintype.card V:ℝ) := by exact_mod_cast ln
  refine le_trans ?_ u
  rw [← show Fintype.card (Fin k × Fin k) = k*k by simp only [Fintype.card_prod,Fintype.card_fin]]
  refine all_pair_types v s 0 (by positivity) ?_
  intro a ha
  let w := fun b => (histogram a b:ℝ)/Fintype.card V
  have unit : ∑ b, w b = 1 := by
    unfold w
    rw [← sum_div,← Nat.cast_sum,Profile.total,div_self pos.ne']
  let p : Probe.Law (Fin k × Fin k) := ⟨w,fun i => by unfold w; positivity,unit⟩
  have hp : Typical V p (histogram a) := by
    intro x
    exact (mul_div_cancel₀ (histogram a x:ℝ) pos.ne').symm
  obtain ⟨legal,bound⟩ := good p (typ a ha).1 (typ a ha).2
  refine (ordinary_pair_bound v _ p reg ?_ legal).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))) (by positivity))
  intro c hc
  rw [(mem_filter.mp hc).2]
  exact hp

set_option maxHeartbeats 600000 in
theorem second_window {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ n p, RateWindow k (n+1) p →
      ∀ ε : ℝ, 0 < ε → ∃ (j : ℕ) (ρ : ℝ), 0 < ρ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (φ : E × Bool ≃ V × Fin (n+1)) (u : Perm (E × Bool) → Finset (Msg V k n)),
        Fintype.card V = N → (∀ σ, MixedCut (groupedNet φ σ) (u σ) j δ ρ) →
        permAvg (fun σ => ((u σ).card:ℝ)^2) ≤
          permAvg (fun σ => ((low (groupedNet φ σ) (u σ) δ).card:ℝ)) +
          permAvg (fun σ => ((u σ).card:ℝ)) * exp (ε*N) + exp (N*(2*warningRate k (n+1) p - 0.02/k)) := by
  filter_upwards [ordinary_middle_window hd hu ht, eventually_gt_atTop (0:ℕ)] with k result hk
  intro n p win ε he
  obtain ⟨j,mid⟩ := result (n+1) p win
  obtain ⟨ρ,hp,z⟩ := near_bound_mixed k he hu
  refine ⟨j,ρ,hp,?_⟩
  filter_upwards [mid,z] with N ordinary nb
  intro V E _ _ _ _ φ u card cut
  have w := ordinary (sites φ) (middleFamily V k j δ) card (regular φ)
    (fun _ h => (mem_filter.mp h).2)
  have m : permAvg (fun σ => ((middle (groupedNet φ σ) (u σ) δ).card:ℝ)) ≤
      exp (N*(2*warningRate k (n+1) p - 0.02/k)) := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left w
      (exp_pos (-(N*(0.64/k:ℝ)))).le).trans_eq (by rw [← exp_add]; congr 1; ring))
    unfold permAvg pairCount Profile.shuffled
    rw [← mul_div_assoc,Finset.mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)
    have h := cover_mixed hk hd φ σ _ (cut σ)
    rw [card] at h
    exact h
  have b (σ) := (split (groupedNet φ σ) (u σ) δ).trans
    (add_le_add (add_le_add le_rfl (nb _ _ j rfl card (cut σ))) le_rfl)
  refine le_trans ?_ (add_le_add le_rfl m)
  have t := Finset.sum_le_sum (s:=univ) (fun σ _ => b σ)
  unfold permAvg
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul] at t
  rw [div_mul_eq_mul_div,← add_div,← add_div]
  exact div_le_div_of_nonneg_right t (by positivity)

set_option maxHeartbeats 600000 in
theorem normalized_second_window {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ n p, RateWindow k (n+1) p →
      ∃ (j : ℕ) (ρ : ℝ), 0 < ρ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (φ : E × Bool ≃ V × Fin (n+1)) (u : Perm (E × Bool) → Finset (Msg V k n)),
        Fintype.card V = N → (∀ σ, MixedCut (groupedNet φ σ) (u σ) j δ ρ) →
        permAvg (fun σ => ((u σ).card:ℝ)^2) / exp (2*N*warningRate k (n+1) p) ≤
          permAvg (fun σ => ((low (groupedNet φ σ) (u σ) δ).card:ℝ)) /
            exp (2*N*warningRate k (n+1) p) +
          permAvg (fun σ => ((u σ).card:ℝ)) / exp (N*warningRate k (n+1) p) *
            exp (-(N*warningRate k (n+1) p/2)) + exp (-(N*(0.02/k))) := by
  filter_upwards [second_window hd hu ht] with k result
  intro n p win
  obtain ⟨j,ρ,pos,good⟩ := result n p win _ (half_pos win.2.1)
  refine ⟨j,ρ,pos,?_⟩
  filter_upwards [good] with N estimate
  intro V E _ _ _ _ φ u card cut
  refine (div_le_div_of_nonneg_right (estimate φ u card cut) (exp_pos _).le).trans_eq ?_
  rw [add_div,add_div,div_mul_eq_mul_div _ (exp _) (exp _),
    mul_div_assoc _ (exp _) (exp _),mul_div_assoc _ (exp _) (exp _),
    ← exp_sub,← exp_sub,← exp_sub]
  ring_nf

end Response.Regular.Twin
