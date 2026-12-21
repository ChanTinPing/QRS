module

public import CriticalQueryTrueResidualForestActualSampledDegreeTail
public import CriticalQueryTrueResidualForestActualOriginalAnchorBudget
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter
open scoped Topology Classical
noncomputable section
universe u

/-- A positive but arbitrarily small power bound on sampled width
Costs an arbitrarily strong polynomial tail. -/
theorem native_forest_sampled_degree_tail_uniform_pow (a t : ℝ) (ha : 0<a) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Type u) [DecidableEq X], ∀ (G : SimpleGraph X) [DecidableRel G.Adj]
      (H : Finset X) (s Δ : ℕ), H.card≤n → s≤H.card →
      (Δ:ℝ)*((s:ℝ)/H.card)≤16 →
      (∀ x∈H,(hostHits G x H).card≤Δ) →
      let b := ⌈(n:ℝ)^a⌉₊
      sliceMean H s (fun S=>if ∃ x∈S,b≤(hostHits G x S).card then (1:ℝ) else 0)
        ≤ (n:ℝ)^(-t) := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((t+2)/a)
  have hjp : t+2<a*j := by simpa only [mul_comm (j:ℝ) a] using (div_lt_iff₀ ha).mp hj
  have hJ := JSP960.BookJointSurvival.Timeline.eventual_const_rpow_absorption
    (c:=2*(j:ℝ)+32) (a:=(0:ℝ)) (b:=a) ha
  have hK := JSP960.BookJointSurvival.Timeline.eventual_const_rpow_absorption
    (c:=(32:ℝ)^j) (a:=(1:ℝ)-a*j) (b:=-t) (by linarith only [hjp])
  filter_upwards [hJ,hK,eventually_ge_atTop (1:ℕ)] with n hJ hK hn
  intro X _ G _ H s Δ hH hs hRate hD
  dsimp only
  let b := ⌈(n:ℝ)^a⌉₊
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : (n:ℝ)^a≤(b:ℝ) := Nat.le_ceil _
  rw [Real.rpow_zero,mul_one] at hJ
  have hb' : j<b+1 := by
    have hh : (j:ℝ)<(b:ℝ)+1 := by linarith only [hJ,hb,(Nat.cast_nonneg j : (0:ℝ)≤(j:ℝ))]
    exact_mod_cast hh
  have hDen : (n:ℝ)^a/2≤((b+1-j:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    linarith only [hJ,hb]
  have hDen0 : 0<(n:ℝ)^a/2 := by positivity
  have h0 := forest_sampled_max_degree_exact_tail G H s b j Δ hs hb' hD
  refine h0.trans ?_
  have h1 : (Δ:ℝ)*((s:ℝ)/H.card)/((b+1-j:ℕ):ℝ)≤32/(n:ℝ)^a := by
    apply ((div_le_div_of_nonneg_right hRate (hDen0.trans_le hDen).le).trans
      (div_le_div_of_nonneg_left (by norm_num) hDen0 hDen)).trans_eq
    field_simp; norm_num
  have h2 := mul_le_mul (show (H.card:ℝ)≤n by exact_mod_cast hH)
    (pow_le_pow_left₀ (by positivity) h1 j) (by positivity) hn0.le
  refine h2.trans ?_
  rw [div_pow,←Real.rpow_mul_natCast hn0.le]
  calc
    _ = (32:ℝ)^j*((n:ℝ)/(n:ℝ)^(a*(j:ℝ))) := by ring
    _ = (32:ℝ)^j*(n:ℝ)^(1-a*(j:ℝ)) := by
      congr 1
      rw [Real.rpow_sub hn0,Real.rpow_one]
    _ ≤ _ := hK

#print axioms native_forest_sampled_degree_tail_uniform_pow
end
end JSP960.CriticalQuery.FixedSample

