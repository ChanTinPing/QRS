module

public import Response.Regular.RegularTransfer
public import Response.Regular.BareLaw
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p z k b h : ℝ}

theorem regular_segment (a : Labels C) (T : Labels C → Labels C → ℝ)
    (base : RegularInput a (letterBase p a) b h)
    (test : RegularInput a (fun x => letterBase p a x*T a x) b h)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    RegularInput a (bareInput p T a z) b h := by
  let f := letterBase p a
  let g := fun x => letterBase p a x*T a x
  have u (x) : bareInput p T a z x = (1-z)*f x + z*g x := by
    change letterBase p a x + z*(letterBase p a x * (T a x-1)) = _
    unfold f g; ring
  obtain ⟨nf,sf,lf,rf,cf⟩ := regular_rows_iff.mp base
  obtain ⟨ng,sg,lg,rg,cg⟩ := regular_rows_iff.mp test
  have lo := hz.1
  have hi := sub_nonneg.mpr hz.2
  have l {x y : ℝ} (r : b ≤ x) (s : b ≤ y) : b ≤ (1-z)*x+z*y := by
    linarith only [mul_le_mul_of_nonneg_left r hi,mul_le_mul_of_nonneg_left s lo]
  refine regular_rows_iff.mpr ⟨?_,?_,?_,?_,?_⟩
  · intro x; rw [u]
    exact add_nonneg (mul_nonneg hi (nf _)) (mul_nonneg lo (ng _))
  · simp only [u,Finset.sum_add_distrib,← Finset.mul_sum,f,g,sf,sg]
    ring
  · intro i r
    simp only [u,Finset.sum_add_distrib,← Finset.mul_sum]
    exact l (lf i r) (lg i r)
  · intro j r
    simp only [u,Finset.sum_add_distrib,← Finset.mul_sum]
    exact l (rf j r) (rg j r)
  · intro i r j t
    rw [u]
    exact (add_le_add (mul_le_mul_of_nonneg_left (cf i r j t) hi)
      (mul_le_mul_of_nonneg_left (cg i r j t) lo)).trans_eq (by ring)

theorem regular_weaken (a : Labels C) (f : Labels C → ℝ) (hk : 0 < k)
    (r : RegularInput a f ((1-1/10000000)/k) ((1/10^10)/k)) :
    RegularInput a f ((1-1/1000000)/k) ((1/10^9)/k) :=
  regular_transfer hk r.1 r.2.1 r (show (0:ℝ) ≤ (1/10^20)/k by positivity)
    (by simp [distSq])

end Response.Regular
