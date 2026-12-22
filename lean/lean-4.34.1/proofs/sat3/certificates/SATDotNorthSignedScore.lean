module

public import SATDotNorthSignedCone
public import SATDotNorthFinalWitness
@[expose] public section

/-! Pay a raywise fee on the initial box. In particular a positive gradient at
the upper face can offset a curvature deficit along a negative displacement.
The scalar test may be subdivided without splitting the matrix witness. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite
open Set Finset Real

def rayFee (g E D : ℝ) : ℝ :=
  max 0 g * D + max 0 (E * D^2 + min 0 g * D)

theorem rayFee_bound {g G E d D : ℝ} (hg : g ≤ G) (hd : 0 ≤ d) (hu : d ≤ D) :
    g*d + E*d^2 ≤ rayFee G E D := by
  have hD := hd.trans hu
  have hg' : G = max 0 G + min 0 G := (max_add_min 0 G).trans (zero_add _ ) |>.symm
  have h₁ := mul_le_mul_of_nonneg_left hu (le_max_left (0:ℝ) G)
  have h₂ : (E*d + min 0 G)*d ≤ max 0 (E*D^2 + min 0 G*D) := by
    rcases le_or_gt (E*d + min 0 G) 0 with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg h hd).trans (le_max_left _ _)
    have hE : 0 ≤ E := by
      by_contra! hn
      linarith only [h,mul_nonpos_of_nonpos_of_nonneg hn.le hd,min_le_left (0:ℝ) G]
    apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ (E*D + min 0 G)*D := mul_le_mul
        (add_le_add_left (mul_le_mul_of_nonneg_left hu hE) _) hu hd
        (h.le.trans (add_le_add_left (mul_le_mul_of_nonneg_left hu hE) _))
      _ = _ := by ring
  unfold rayFee
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hg hd,congrArg (fun a : ℝ => a*d) hg']

/-- A row test at a trial point. The existential endpoints can be chosen from
any preverified interval containing the point, including the entire ray. -/
def RayTest (r n w q c y hp hm fee : ℝ) : Prop :=
  ∃ a b k D G : ℝ,
    0 ≤ k ∧ a ≤ √(n^2+y) ∧ √(n^2+y) ≤ b ∧
    k*(a+√(n^2+c))^2 ≤ (r-1/3)*(a+√(n^2+c)/2)-(1-r)*n^2/(2*√(n^2+c)) ∧
    k*(b+√(n^2+c))^2 ≤ (r-1/3)*(b+√(n^2+c)/2)-(1-r)*n^2/(2*√(n^2+c)) ∧
    |y-c| ≤ D ∧
    rayPick (y-c) (q-w*lossSlope r (√(n^2+c)) n)
      (-(q-w*lossSlope r (√(n^2+c)) n)) ≤ G ∧
    rayFee G (rayPick (y-c) hp hm - w*k) D ≤ fee

theorem ray_local {r n w q c y hp hm fee : ℝ}
    (hc : 0 < n^2+c) (hy : 0 ≤ n^2+y) (hw : 0 ≤ w) (hf : 0 ≤ fee)
    (ht : y ≠ c → RayTest r n w q c y hp hm fee) :
    q*(y-c) + rayPick (y-c) hp hm*(y-c)^2 -
      w*(yLoss r n y - yLoss r n c) ≤ fee := by
  by_cases he : y = c
  · simpa only [he,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using hf
  obtain ⟨a,b,k,D,G,hk,ha,hb,hka,hkb,hd,hg,hf'⟩ := ht he
  have hl := mul_le_mul_of_nonneg_left (yLoss_endpoint_remainder hc hy hk ha hb hka hkb) hw
  have hp' := (rayFee_bound (E := rayPick (y-c) hp hm - w*k) hg (abs_nonneg _) hd).trans hf'
  let g := q - w*lossSlope r (√(n^2+c)) n
  have hsign : rayPick (y-c) g (-g)*|y-c| = g*(y-c) := by
    by_cases h : 0 ≤ y-c
    · simp [rayPick,h,abs_of_nonneg h]
    simp [rayPick,h,abs_of_neg (not_le.mp h)]
    ring
  rw [hsign,sq_abs] at hp'
  unfold g at hp'
  linarith only [hl,hp']

variable {I : Type} [Fintype I]

/-- Matrix weights need only be positive on directions realized in the box.
Neither finite precision nor a global Hessian concavity assumption is needed. -/
theorem score_signed_upper (A : I → I → ℝ) (p w n : I → ℝ) (r K : ℝ)
    (c L U rp rm hp hm fee : I → ℝ) (hA : ∀ i j, A i j = A j i)
    (np : ∀ i, 0 ≤ rp i) (nm : ∀ i, 0 ≤ rm i)
    (zp : ∀ i, c i < U i → 0 < rp i) (zm : ∀ i, L i < c i → 0 < rm i)
    (dp : ∀ i, 0 < rp i → rayRow A rp rm i ≤ hp i * rp i)
    (dm : ∀ i, 0 < rm i → rayRow A rm rp i ≤ hm i * rm i)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ fee i)
    (hc : ∀ i, 0 < (n i)^2+c i) (hl : ∀ i, 0 ≤ (n i)^2+L i)
    (ht : ∀ i y, y ∈ Icc (L i) (U i) → y ≠ c i →
        RayTest r (n i) (w i) (grad A p c i) (c i) y (hp i) (hm i) (fee i))
    (x : I → ℝ) (hx : ∀ i, x i ∈ Icc (L i) (U i)) :
    score A p w n r K x ≤ score A p w n r K c + ∑ i, fee i := by
  let z i := x i - c i
  have h₁ := signed_cone_form A rp rm hp hm z hA np nm
    (fun i h => zp i ((sub_pos.mp h).trans_le (hx i).2))
    (fun i h => zm i ((hx i).1.trans_lt (sub_neg.mp h))) dp dm
  have h₂ := sum_le_sum (s := univ) fun i _ =>
    ray_local (hc i) ((hl i).trans (add_le_add_right (hx i).1 _)) (hw i) (hf i)
      (ht i (x i) (hx i))
  simp only [sum_sub_distrib,sum_add_distrib] at h₂
  have he : c+z = x := by ext i; simp [z]
  have h₃ := score_translate A p w n r K hA c z
  rw [he] at h₃
  have he' (i : I) : c i + z i = x i := by simp [z]
  simp only [he'] at h₃
  unfold z at h₁ h₃
  linarith only [h₁,h₂,h₃]

#print axioms score_signed_upper
end Response.SATSign.Middle.NorthFinite
