module

public import CriticalQueryTrueResidualForestChordRelative
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
noncomputable section

/-- Common absent-chord factor. Since the compared local forests occupy the
same number of labels, the entire common `(1−p)^{choose(k,2)}` cancels.
The changed count of required edges converts density to odds. -/
theorem forest_common_nonedge_odds_ratio (N D q C p s₁ s₂ : ℝ)
    (k e₁ e₂ : ℕ) (hN : 0<N) (hD : 0<D) (hq : 0<q) (hC : 0<C) (hp : p<1)
    (h₁ : 0<s₁) (h₂ : 0<s₂) (he₁ : e₁≤k) (he₂ : e₂≤k)
    (hQ₁ : e₁≤k.choose 2) (hQ₂ : e₂≤k.choose 2) :
    let W := fun e s=> C*N^(k-e)*D^e*(1-p)^(k.choose 2-e)*s/q^e
    Real.log (W e₂ s₂/W e₁ s₁) =
      ((e₂:ℝ)-e₁)*Real.log ((D/N)/(1-p)/q)+(Real.log s₂-Real.log s₁) := by
  dsimp only
  let l := 1-p
  have hl : 0<l := by unfold l; linarith
  have hp0 : 0<C*l^(k.choose 2) := mul_pos hC (pow_pos hl _)
  have hq0 : 0<q*l := mul_pos hq hl
  have he : ∀ e s, e≤k.choose 2 →
      C*N^(k-e)*D^e*l^(k.choose 2-e)*s/q^e =
       (C*l^(k.choose 2))*N^(k-e)*D^e*s/(q*l)^e := by
    intro e s he
    have hh : l^(k.choose 2)=l^(k.choose 2-e)*l^e := by
      rw [←pow_add,Nat.sub_add_cancel he]
    rw [mul_pow,hh]
    field_simp [hq.ne',hl.ne']; ring
  change Real.log ((C*N^(k-e₂)*D^e₂*l^(k.choose 2-e₂)*s₂/q^e₂) /
    (C*N^(k-e₁)*D^e₁*l^(k.choose 2-e₁)*s₁/q^e₁))=_
  rw [he e₂ s₂ hQ₂,he e₁ s₁ hQ₁]
  have H := forest_shared_ratio_log_exact N D (q*l) (C*l^(k.choose 2)) s₁ s₂ k e₁ e₂
    hN hD hq0 hp0 h₁ h₂ he₁ he₂
  dsimp only at H
  rw [H]
  have hs : D/(N*(q*l))=(D/N)/l/q := by rw [div_div,div_div]; congr 1; ring
  rw [hs]

theorem forest_refined_induced_log (ind hom scale p : ℝ) (q : ℕ) (E_hom E_chord : ℝ)
    (hh : 0<hom) (hs : 0<scale) (hp : p<1) (hsmall : E_chord≤1/2)
    (hHom : |Real.log (hom/scale)|≤E_hom)
    (hChord : |ind/hom/(1-p)^q-1|≤E_chord) :
    0 < ind ∧ |Real.log (ind/(scale*(1-p)^q))|≤E_hom+2*E_chord := by
  let B := (1-p)^q
  let Z := ind/hom/B
  have hB : 0<B := pow_pos (sub_pos.mpr hp) _
  have hZ := (abs_le.mp hChord).1
  change -E_chord≤Z-1 at hZ
  have hZlo : 1/2≤Z := by linarith only [hZ,hsmall]
  have hZ0 : 0<Z := by linarith only [hZlo]
  have hind : 0 < ind := by
    have he : ind=Z*hom*B := by unfold Z; field_simp [hh.ne',hB.ne']; ring
    rw [he]
    positivity
  have hfact : ind/(scale*B)=(hom/scale)*Z := by unfold Z; field_simp [hh.ne',hs.ne',hB.ne']; ring
  change 0 < ind ∧ |Real.log (ind/(scale*B))|≤_
  refine ⟨hind,?_⟩
  rw [hfact,Real.log_mul (div_pos hh hs).ne' hZ0.ne']
  exact (abs_add_le _ _).trans (add_le_add hHom
    ((forest_log_near_one Z hZlo).trans (mul_le_mul_of_nonneg_left hChord (by norm_num))))

end
end JSP960.CriticalQuery.FixedSample
