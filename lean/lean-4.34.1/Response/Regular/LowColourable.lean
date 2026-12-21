module

public import Response.Regular.LowRate
public import Response.Regular.LowRatio
@[expose] public section

open Real Finset Filter Topology Equiv
open scoped Classical
noncomputable section
namespace Response.Regular.Low

set_option maxHeartbeats 500000 in
theorem colourable_of {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/1000000) (ht : 100*exp 2*δ ≤ 0.05) (small : 5*δ ≤ 1/10^22) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, MiddleBand k (n+1) →
      ∀ p : ℝ, p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      FixedInput (Fin k) n p → 0 ≤ rate k (n+1) p →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
          (φ : E × Bool ≃ V × Fin (n+1)), Fintype.card V = N →
          exp (-(N*ε)) ≤ permAvg (fun σ => if ∃ a : V → Fin k, ∀ e : E,
            a (φ (σ (e,false))).1 ≠ a (φ (σ (e,true))).1 then 1 else 0) := by
  filter_upwards [Twin.moments hd hu ht,
    uniform_low_overlap 2 (by positivity) small,
    (log_grows (show Tendsto (fun i : ℕ => i) atTop atTop from tendsto_id)).eventually
      (eventually_ge_atTop 4)] with k m low lg
  intro n win p input g hr ε he
  have eq := g.equation
  rw [Fintype.card_fin] at eq
  have lo := low n p (Twin.band lg win) input eq
  obtain ⟨r,hp,b⟩ := low_count g lo (show 0 < ε/6 by positivity)
  let α := min r (ε/6)
  have ha : 0 < α := by unfold α; positivity
  obtain ⟨j,ρ,S,t,c,pos,ts,hc,f⟩ := m n win p input g α ha
  have hs : α ≤ ε/6 := min_le_right _ _
  filter_upwards [b,f,ratio hc hr (show 0 < ε/6 by positivity)] with N pay mom z
  intro V E _ _ _ _ φ card
  obtain ⟨⟨P⟩,test⟩ := mom φ card
  let u := Twin.family S P φ
  obtain ⟨paint,first,second⟩ := test P
  let X := fun σ => ((u σ).card:ℝ)
  have a : c * exp (N*(rate k (n+1) p-ε/6)) ≤ permAvg X := by
    refine le_trans ?_ (single_rate g φ card first)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hs _) (Nat.cast_nonneg _))) hc.le
  have px := (mul_pos hc (exp_pos _)).trans_le a
  have pair := pay φ card pos (ts.trans (min_le_left _ _)) P u
    (fun _ => filter_subset _ _)
  have z1 : permAvg (fun σ => X σ ^ 2) ≤ exp (N*(6*(ε/6))) * permAvg X ^ 2 := by
    refine z a (second.trans (add_le_add (add_le_add pair ?_) ?_))
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hs (by positivity))) px.le
    · exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [show 6*(ε/6) = ε by ring] at z1
  refine survival X (fun σ => ∃ a : V → Fin k, ∀ e : E, a (φ (σ (e,false))).1 ≠ a (φ (σ (e,true))).1) ?_ px z1
  intro σ h
  exact paint σ (card_pos.mp (Nat.pos_of_ne_zero (fun e => h (by unfold X u; rw [e,Nat.cast_zero]))))

end Response.Regular.Low
