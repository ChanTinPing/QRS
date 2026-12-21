module

public import CriticalQueryTrueResidualForestIsolatedDecoration
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestUniformIsolationError (N s k B : ℕ) (d σ : ℝ) : ℝ :=
  let N₀ : ℝ := ((N-s:ℕ):ℝ)
  let m : ℝ := ((k-s:ℕ):ℝ)
  let b : ℝ := (s:ℝ)*(d+σ)
  let p := d/(N:ℝ)
  m*(2*(b/(N₀-m))^2+b*m/(N₀*(N₀-m)))+
  m/N₀*((s:ℝ)*σ+(s:ℝ)^2*(B:ℝ)+s)+m*s*d*s/((N:ℝ)*N₀)+2*m*s*p^2

theorem forest_isolation_uniform_log_ratio
    (G : SimpleGraph V) [DecidableRel G.Adj] (H T : Finset V)
    (k B : ℕ) (d σ : ℝ) (hd : 0≤d)
    (hT : T⊆H) (hTk : T.card≤k) (hk : k<H.card)
    (hRoom : 2*(T.card:ℝ)*(d+σ)≤(H.card:ℝ)-k)
    (hp : d/(H.card:ℝ)≤1/2)
    (hD : ∀ x∈T,|((H.filter (G.Adj x)).card:ℝ)-d|≤σ)
    (hB : ∀ x∈T,∀ y∈T,x≠y →
      (H.filter (fun z=>G.Adj x z∧G.Adj y z)).card≤B) :
    let M := ((residualClosedHole G H T).card.choose (k-T.card):ℝ)/
      ((H.card-T.card).choose (k-T.card):ℝ)
    0<M ∧ |Real.log (M/(1-d/(H.card:ℝ))^((k-T.card)*T.card))|≤
      forestUniformIsolationError H.card T.card k B d σ := by
  dsimp only
  let n := H.card-T.card
  let j := k-T.card
  let u := forestIsolationBlocked G H T
  let b := (T.card:ℝ)*(d+σ)
  have hnt : j<n := by unfold n j; omega
  have hsub : u≤(neighborUnion G H T).card := card_le_card sdiff_subset
  have hb : (u:ℝ)≤b := by
    have hU := hsub.trans (forest_neighbor_union_size_budget G H T B hB).1
    have hh : (u:ℝ)≤(∑ x∈T,((H.filter (G.Adj x)).card:ℝ)) := by exact_mod_cast hU
    refine hh.trans ?_
    unfold b
    rw [show (T.card:ℝ)*(d+σ)=∑ _x∈T,(d+σ) by rw [sum_const,nsmul_eq_mul]]
    exact sum_le_sum (fun x hx=>by linarith only [(abs_le.mp (hD x hx)).2])
  have hRoom' : 2*u≤H.card-k := by
    have hb' : (2:ℝ)*(u:ℝ)≤((H.card-k:ℕ):ℝ) := by
      rw [Nat.cast_sub hk.le]
      have hh : (2:ℝ)*b≤(H.card:ℝ)-k := by unfold b; linarith only [hRoom]
      exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans hh
    exact_mod_cast hb'
  have h := forest_isolation_external_log_ratio G H T k B d σ hd hT hTk hk hRoom' hp hD hB
  refine ⟨h.1,h.2.trans ?_⟩
  unfold forestUniformIsolationError
  have hD1 : 0<(n:ℝ)-(j:ℝ) := sub_pos.mpr (by exact_mod_cast hnt)
  have hN : 0<(n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hnt
  have he₁ : ((u:ℝ)/((n:ℝ)-(j:ℝ)))^2≤(b/((n:ℝ)-(j:ℝ)))^2 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hb hD1.le) 2
  have he₂ : (u:ℝ)*(j:ℝ)/((n:ℝ)*((n:ℝ)-(j:ℝ)))≤b*(j:ℝ)/((n:ℝ)*((n:ℝ)-(j:ℝ))) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg j))
      (mul_nonneg hN.le hD1.le)
  have he := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left he₁ (show (0:ℝ)≤2 by norm_num)) he₂)
    (Nat.cast_nonneg j)
  have h' := add_le_add_right (add_le_add_right (add_le_add_right he
      ((j:ℝ)/(n:ℝ)*((T.card:ℝ)*σ+(T.card:ℝ)^2*(B:ℝ)+T.card)))
      ((j:ℝ)*T.card*d*T.card/((H.card:ℝ)*(n:ℝ))))
      (2*(j:ℝ)*T.card*(d/(H.card:ℝ))^2)
  exact h'

end
end JSP960.CriticalQuery.FixedSample

