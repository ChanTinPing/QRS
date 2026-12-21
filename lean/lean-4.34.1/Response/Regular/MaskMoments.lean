module

public import Response.Regular.ProfileMoments
public import Response.Regular.MaskSize
@[expose] public section

noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] [DecidableEq C] {k U : ℝ}

omit [Fintype C] [DecidableEq C] in
theorem mask_dominates (hk : 1 ≤ k) {V : Labels C → ℝ} (nv : ∀ i, 0 ≤ V i)
    (a : Labels C) :
    let W := maskSize (reciprocalRoot k) V a
    (V (none,a.2))^2 ≤ W^2 ∧ (V (a.1,none))^2 ≤ W^2 ∧
    ∀ i : Bool × Bool, 1/k*(V (mask a i))^2 ≤ W^2 := by
  intro W
  obtain ⟨zp,zl,zk⟩ := root_scale hk
  have u := mul_nonneg zp.le (nv (none,none))
  have p : 0 < k := by linarith
  have eq : 1/k = reciprocalRoot k ^ 2 := (div_eq_iff p.ne').mpr zk.symm
  refine ⟨pow_le_pow_left₀ (nv _) ?_ 2,pow_le_pow_left₀ (nv _) ?_ 2,?_⟩
  · unfold W maskSize
    linarith only [nv a,nv (a.1,none),u]
  · unfold W maskSize
    linarith only [nv a,nv (none,a.2),u]
  · rintro ⟨s,t⟩
    rw [eq,← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg zp.le (nv _)) ?_ _
    have l (b) := mul_le_of_le_one_left (nv b) zl
    cases s <;> cases t <;> simp [W,maskSize,mask] <;>
      linarith only [l a,l (none,a.2),l (a.1,none),nv a,nv (none,a.2),nv (a.1,none),u]

theorem mask_moments (hk : 1 ≤ k) (hu : 0 ≤ U) (q : ℕ)
    {V : Labels C → ℝ} (nv : ∀ i, 0 ≤ V i)
    (v : Labels C → Labels C → ℝ)
    (s : ∀ i, squareProfile (v i) (150000*U*(V i)^2) (150000*(V i)^2)) (a : Labels C) :
    mixedMomentBound q (1/k) v a ≤
      (32+4608*(q:ℝ))*normFactor C q k U*(maskSize (reciprocalRoot k) V a)^2 := by
  have p : 0 < k := by linarith
  have n := normFactor_pos C q p hu
  obtain ⟨l,r,c⟩ := mask_dominates hk nv a
  have L := (profile_moments p q (s (none,a.2))).1.trans (mul_le_mul_of_nonneg_left l n)
  have R := (profile_moments p q (s (a.1,none))).2.1.trans (mul_le_mul_of_nonneg_left r n)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (profile_moments p q (s (mask a i))).2.2.trans
      (mul_le_mul_of_nonneg_left (c i) (by positivity))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card (Bool × Bool) = 4 by decide] at h
  unfold mixedMomentBound
  linarith only [L,R,h]

end Response.Regular
