module

public import RemovalTerminalLawEarlyTrackingBFLRoleOuterActual
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess

theorem bflRole_outer_pool_fraction {N : ℕ}
    (a b : Fin N) (g : Graph) (hg : g.Nodup)
    (p : ℝ) (hp : 0<p) (hN : 32≤N)
    (hMass : (N:ℝ)^2*p/4≤(g.toFinset.card:ℝ))
    (ha : (degree g a.val:ℝ)≤2*(N:ℝ)*p)
    (hb : (degree g b.val:ℝ)≤2*(N:ℝ)*p) :
    degree g a.val+degree g b.val<g.toFinset.card ∧
      ((degree g a.val+degree g b.val:ℕ):ℝ)/(bflOuterRoleEdges a b g).card≤32/(N:ℝ) := by
  let G := g.toFinset
  let E := bflOuterRoleEdges a b g
  let D := ((degree g a.val+degree g b.val:ℕ):ℝ)
  have hN' : (32:ℝ)≤N := by exact_mod_cast hN
  have hN0 : 0<(N:ℝ) := by linarith only [hN']
  have hD : D≤4*(N:ℝ)*p := by unfold D; push_cast; linarith only [ha,hb]
  have hDhalf : D≤(G.card:ℝ)/2 := by
    have H : 4*(N:ℝ)*p≤(N:ℝ)^2*p/8 := by
      nlinarith only [mul_le_mul_of_nonneg_right hN' (show 0≤(N:ℝ)*p by positivity)]
    linarith only [hD,H,hMass]
  have hM : (0:ℝ)<G.card := by
    have H : 0<(N:ℝ)^2*p/4 := by positivity
    exact H.trans_le hMass
  have hSub : E⊆G := by unfold E bflOuterRoleEdges G; exact Finset.filter_subset _ _
  have hEq : ((G\E).card:ℝ)+(E.card:ℝ)=(G.card:ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hSub
  have hx : ((G\E).card:ℝ)≤D := by
    unfold G E D
    exact_mod_cast bflOuterRole_edges_excluded_by_degree a b g hg
  have hE : (G.card:ℝ)/2≤(E.card:ℝ) := by linarith only [hEq,hDhalf,hx]
  have hE0 : (0:ℝ)<E.card := by linarith only [hM,hE]
  refine ⟨?_,?_⟩
  · have H : D<(G.card:ℝ) := by linarith only [hM,hDhalf]
    unfold D G at H
    exact_mod_cast H
  · change D/(E.card:ℝ)≤32/(N:ℝ)
    apply (div_le_div_iff₀ hE0 hN0).mpr
    have H₁ := mul_le_mul_of_nonneg_right hD hN0.le
    have H₂ := mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ)≤32)
    nlinarith only [H₁,H₂,hMass]

end JSP960.RemovalTerminalLaw
