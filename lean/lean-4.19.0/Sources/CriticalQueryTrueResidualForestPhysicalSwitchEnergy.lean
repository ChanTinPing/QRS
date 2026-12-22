module

public import CriticalQueryTrueResidualForestSwitchFootprint
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {Ω α β C : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype C]
variable [DecidableEq α] [DecidableEq β]

/-- Source-weighted physical switch bound. The density mismatch is paid once
per checked edit, whereas independent-chord and homomorphism shape
errors are paid only on the altered components. -/
theorem forest_physical_switch_energy
    (P : FiniteLaw Ω) (F : Ω→α) (X : α→α→Ω→β)
    (q : FiniteLaw α) (hq : ∀ x,0<q.mass x) (K : α→α→ℝ)
    (M U L H J : ℝ) (hM : 0≤M) (hH : 0≤H)
    (hK : ∀ x y,0≤K x y)
    (hRev : ∀ x y,q.mass x*K x y=q.mass y*K y x)
    (hPoincare : ∀ f : α→ℝ,finiteVariance q f≤(M/2)*∑ x,∑ y,q.mass x*K x y*(f x-f y)^2)
    (good : Ω→α→Prop) [DecidableRel good]
    (density : Ω→ℝ) (foot : Ω→α→ℝ) (hit : Ω→α→C→ℝ) (sz : Ω→C→ℝ)
    (hRate : ∀ ω,∑ y,K (F ω) y≤U)
    (hHit : ∀ ω y c,0≤hit ω y c)
    (hF : ∀ ω y,0≤foot ω y)
    (hNum : ∀ ω y,∑ c,hit ω y c≤H)
    (hFoot : ∀ ω y,foot ω y≤∑ c,hit ω y c*sz ω c)
    (hLoad : ∀ ω c,∑ y,K (F ω) y*hit ω y c≤J*sz ω c)
    (hGood : ∀ ω y,good ω y →
      forestExteriorClippedLog P F X q (F ω) y (X (F ω) y ω)≤(density ω+L*foot ω y)^2) :
    EventTVBound (mapLaw P F).mass q.mass
      (√(2*M*(2*U*mean P (fun ω=>(density ω)^2)+
        2*L^2*H*J*mean P (fun ω=>∑ c,(sz ω c)^3)+
        mean P (fun ω=>∑ y,K (F ω) y*(if good ω y then 0 else 1))))) := by
  have hTV := forest_latent_guarded_energyTV P F X q hq K M hK hM hRev hPoincare
    good (fun ω y=>density ω+L*foot ω y) hGood
  refine fun A=>(hTV A).trans ?_
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hM)
  let bad := fun ω=>∑ y,K (F ω) y*(if good ω y then (0:ℝ) else 1)
  have hBound (ω : Ω) :
      (∑ y,K (F ω) y*(if good ω y then (density ω+L*foot ω y)^2 else 1)) ≤
      2*U*(density ω)^2+2*L^2*H*J*(∑ c,(sz ω c)^3)+bad ω := by
    have hb := forest_switch_squared_footprint (K (F ω)) (hit ω) (sz ω) (foot ω) H J hH
      (hK (F ω)) (hHit ω) (hF ω) (hNum ω) (hFoot ω) (hLoad ω)
    calc
      _ ≤ ∑ y,K (F ω) y*(2*(density ω)^2+2*L^2*(foot ω y)^2+
          (if good ω y then 0 else 1)) := by
        apply sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (hK _ _)
        by_cases hy : good ω y
        · rw [ite_eq_left hy,ite_eq_left hy]
          nlinarith only [sq_nonneg (density ω-L*foot ω y)]
        · rw [ite_eq_right hy,ite_eq_right hy]
          have he : 0≤2*L^2*(foot ω y)^2 := by positivity
          nlinarith only [he,sq_nonneg (density ω)]
      _ = 2*(∑ y,K (F ω) y)*(density ω)^2+
          2*L^2*(∑ y,K (F ω) y*(foot ω y)^2)+bad ω := by
        unfold bad
        simp only [mul_add,sum_add_distrib,mul_sum,sum_mul]
        have hX :
            (∑ y,K (F ω) y*(2*(density ω)^2)) =
              ∑ y,2*K (F ω) y*(density ω)^2 :=
          sum_congr rfl (fun y _=>by ring)
        have hY :
            (∑ y,K (F ω) y*(2*L^2*(foot ω y)^2)) =
              ∑ y,2*L^2*(K (F ω) y*(foot ω y)^2) :=
          sum_congr rfl (fun y _=>by ring)
        rw [hX,hY]
      _ ≤ _ := by
        have hR := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hRate ω) (show (0:ℝ)≤2 by norm_num))
          (sq_nonneg (density ω))
        have hB := mul_le_mul_of_nonneg_left hb (show (0:ℝ)≤2*L^2 by positivity)
        refine (add_le_add_left (add_le_add hR hB) (bad ω)).trans_eq ?_
        ring
  calc
    _ ≤ mean P (fun ω=>2*U*(density ω)^2+2*L^2*H*J*(∑ c,(sz ω c)^3)+bad ω) :=
      sum_le_sum (fun ω _=>mul_le_mul_of_nonneg_left (hBound ω) (P.nonneg ω))
    _ = _ := by
      unfold mean
      simp only [mul_add,sum_add_distrib,mul_sum]
      congr 2
      · exact sum_congr rfl (fun ω _=>by ring)
      · exact sum_congr rfl (fun ω _=>by ring)
      · funext ω
        unfold bad
        rw [mul_sum]

end
end JSP960.CriticalQuery.Predictable

