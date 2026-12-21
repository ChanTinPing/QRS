module

public import BookPrivateCavityBFLForwardSidePhysicalScale
public import BookPrivateCavityBFLForwardSideDecay
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess

set_option maxHeartbeats 1600000 in
theorem side_real_pin_uniform_numeric {j N : ℕ} (F : ForwardSideFan j)
    (I : Finset ℕ) (hI : F.RootCompatible I) (root : ℕ→Fin N)
    (r K M : ℕ) (hK : 1+r*(j+4)≤K) (hM : 3≤M) (hSz : j+1=M-1)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (n : ℕ) (g : Graph)
    (m₀ eps κ : ℝ) (hN : (1:ℝ)≤N) (hm : 1≤m₀-3*(n:ℝ))
    (hD : 1≤κ*(m₀-3*(n:ℝ))^2) (hE : 0≤eps) (hκ : 0<κ)
    (hlog : eps*(Real.log m₀-Real.log (m₀-3*(n:ℝ)))≤1)
    (hp : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤(m₀-3*(n:ℝ))/m₀)
    (hg : ∀ i G,good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧ (∀ e∈G,e.1<e.2) ∧
      (∀ e∈G,(1-eps)*(κ*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
        ((trackingWedges T G e).card:ℝ)≤(1+eps)*(κ*(m₀-3*(i:ℝ))^2))) :
    let C := Real.exp (((r*F.edges.card:ℕ):ℝ)*(5+((r*F.edges.card:ℕ):ℝ))) *
      (((2*(K:ℝ))^(j+1))^r);
    let xi := (N:ℝ)^(-1/(M:ℝ));
    ∀ i≤n, ∀ (pin : Fin (j+1)) (tip : Fin N),
      guardedHostMean T good (fun G => if xi*sidePhysicalScale N j F.edges.card m₀ n i <
        rootedExtCount (sidePinnedRoster F root pin tip) (sideImageTests F root) G then 1 else 0)
        i 0 g ≤ C*xi^r := by
  dsimp only
  intro i hi pin tip
  have hNc : (0:ℝ)<N := by linarith
  have hi' : (i:ℝ)≤n := by exact_mod_cast hi
  have hmi : 1≤m₀-3*(i:ℝ) := by linarith only [hm,hi']
  have hm0 : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hpi : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤(m₀-3*(i:ℝ))/m₀ :=
    hp.trans (div_le_div_of_nonneg_right (by linarith only [hi']) hm0.le)
  have hDi : 1≤κ*(m₀-3*(i:ℝ))^2 :=
    hD.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hm])
      (by linarith only [hi']) 2) hκ.le)
  have hlogi : eps*(Real.log m₀-Real.log (m₀-3*(i:ℝ)))≤1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hE) hlog
    exact Real.log_le_log (by linarith only [hm]) (by linarith only [hi'])
  have hh := pinned_side_actual_cutoff_tail F I hI root pin tip r K hK M hM hSz T good i g
    m₀ eps κ hN (by linarith only [hmi]) hE hκ hpi hg
  dsimp only at hh
  have heq : (N:ℝ)^(-1/(M:ℝ))*sidePhysicalScale N j F.edges.card m₀ n i =
      (N:ℝ)^(j+1)*((m₀-3*(i:ℝ))/m₀)^F.edges.card/(N:ℝ)^(1/(M:ℝ)) := by
    unfold sidePhysicalScale
    rw [min_eq_left hi,show (-1:ℝ)/(M:ℝ) = -(1/(M:ℝ)) by ring,
      Real.rpow_neg hNc.le,div_eq_mul_inv]
    ring
  rw [heq]
  refine (guardedHostMean_mono T good _ _ ?_ i 0 g).trans (hh.trans ?_)
  · intro H
    split
    · rename_i hhit
      rw [ite_eq_left hhit.le]
    · split <;> norm_num
  · rw [div_eq_mul_inv ((2*(K:ℝ))^(j+1)),
      show ((N:ℝ)^(1/(M:ℝ)))⁻¹=(N:ℝ)^(-1/(M:ℝ)) by
        rw [show (-1:ℝ)/(M:ℝ) = -(1/(M:ℝ)) by ring,Real.rpow_neg hNc.le],
      mul_pow,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Real.rpow_nonneg hNc.le _) _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : ((r*F.edges.card:ℕ):ℝ)/(κ*(m₀-3*(i:ℝ))^2)≤((r*F.edges.card:ℕ):ℝ) := by
      simpa using (div_le_div_of_nonneg_left (show (0:ℝ)≤((r*F.edges.card:ℕ):ℝ) by positivity)
        (show (0:ℝ)<1 by norm_num) hDi)
    have h2 : (3:ℝ)/(m₀-3*(i:ℝ))≤3 := by
      simpa using (div_le_div_of_nonneg_left (show (0:ℝ)≤3 by norm_num)
        (show (0:ℝ)<1 by norm_num) hmi)
    nlinarith only [hlogi,h1,h2]

end JSP960.BookPrivateCavity

