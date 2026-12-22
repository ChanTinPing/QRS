module

public import TrueFourCycleNonincidentRimAggregate
public import TrueFourCycleNonincidentFullDepthBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.WitnessMass
open Filter
open scoped Topology BigOperators
noncomputable section

/-- Quantitative bound on the complete finite native list of nonincident
events. This includes the fixed-OFF rank penalty exactly once in the raw
and overflow bounds; the principal term is not multiplied by it. -/
theorem nonincident_native_weighted_sum_bound
    {X : Type*} (T : Finset X) (n L J k : ℕ) (hn : 1≤n) (hL : L≤4)
    (hT : T.card≤J*n^4)
    (q p c D β : ℝ) (hq : 0≤q) (hp : 0≤p) (hp₁ : p≤1) (hc : 0≤c)
    (hQ : q≤3*(n:ℝ)^(-(1:ℝ)/2+1/10000000000))
    (hP : p≤c*(n:ℝ)^(-(1:ℝ)/2))
    (hD : 0<D) (hPool : (n:ℝ)*q^2≤(11/10:ℝ)*D) (hβ : β≤16)
    (hK : ((k+4:ℕ):ℝ)≤(n:ℝ)^(1/8000:ℝ))
    (hC : 1+2*D≤(n:ℝ)^(1/8000:ℝ))
    (P : X→ℝ)
    (hU : ∀ x∈T, P x ≤
      4*(n:ℝ)^(-20:ℝ)+2*(n:ℝ)^(-16:ℝ)+
      81*((1521*(k+1)^1520:ℕ):ℝ)*((k+4:ℕ):ℝ)^160*
        q^(L+2)*(1+2*D)^1520*Real.exp (3*((n:ℝ)*q^2)*(β*timeBudget D))) :
    (∑ x∈T,p^(4-L)*P x) ≤
      (J:ℝ)*((81*1521*3^(L+2)*c^(4-L))*(n:ℝ)^(71/50:ℝ)+6*(n:ℝ)^(-12:ℝ)) := by
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
  have hn₀ : (0:ℝ)<n := by linarith
  let W := (81:ℝ)*1521*((k+4:ℕ):ℝ)^160*((k+1:ℕ):ℝ)^1520*
      (1+2*D)^1520*Real.exp (3*((n:ℝ)*q^2)*(β*timeBudget D))
  have hW : 0≤W := by dsimp [W]; positivity
  have hWP := nonincident_full_depth_joint_poly n q D β k hn₁ hD hPool hβ hK hC
  have hPut x (hx : x∈T) : P x≤q^(L+2)*W+
      4*(n:ℝ)^(-20:ℝ)+2*(n:ℝ)^(-16:ℝ) := by
    convert hU x hx using 1
    dsimp [W]
    push_cast
    generalize ((k:ℝ)+1)^1520 = u
    generalize ((k:ℝ)+4)^160 = v
    generalize (1+2*D)^1520 = w
    ring
  have hSum := nonincident_annealed_rim_sum T n L J hL hT q p W _ _ hq hp hp₁
    hW (by positivity : 0≤4*(n:ℝ)^(-20:ℝ)) (by positivity : 0≤2*(n:ℝ)^(-16:ℝ)) P hPut
  apply hSum.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg J)
  apply add_le_add
  · calc
      _ ≤ (n:ℝ)^4*q^(L+2)*p^(4-L)*((81*1521:ℝ)*(n:ℝ)^(3227/8000:ℝ)) :=
        mul_le_mul_of_nonneg_left hWP (by positivity)
      _ ≤ _ := nonincident_four_root_mass_power n q p 3 c (81*1521) L hn₁ hL
        hq hp (by norm_num) hc (by norm_num) hQ hP
  · have hM : (n:ℝ)^(-20:ℝ)≤(n:ℝ)^(-16:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
    calc
      _ ≤ (n:ℝ)^4*(6*(n:ℝ)^(-16:ℝ)) := mul_le_mul_of_nonneg_left
        (by linarith only [hM]) (by positivity)
      _ = _ := by
        ring_nf
        rw [←Real.rpow_natCast (n:ℝ) 4,←Real.rpow_add hn₀]
        norm_num

end
end JSP960.TrueFourCycle
