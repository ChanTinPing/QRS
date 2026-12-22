module

public import CriticalQueryPhysicalCountLift
@[expose] public section

/-! Positive domination of sparse causal stencils. The multiplier is a
product of the actually selected reveal costs; arbitrary unused fine
reads retain their exact original dynamics. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

def pathRelativeMultiplier (c : ℕ→ℝ) : ℕ→ℕ→ℝ
  | 0,_ => 1
  | n+1,i => c i*pathRelativeMultiplier c n (i+1)

theorem pathRelativeMultiplier_nonneg (c : ℕ→ℝ) (hc : ∀ i,0≤c i) (n i : ℕ) :
    0≤pathRelativeMultiplier c n i := by
  induction n generalizing i with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (hc i) (ih (i+1))

theorem actual_sparse_projection_relative_upper
    (K : List X→FiniteLaw X) (L : List Y→FiniteLaw Y) (f : X→Y) (c : ℕ→ℝ)
    (hc : ∀ t,0≤c t)
    (hStep : ∀ h a, (mapLaw (K h) f).mass a≤c h.length*(L (h.map f)).mass a)
    (h : List X) (n : ℕ) (w : Path Y n) :
    pushMass (mapPath f n) (pathLaw K h n).mass w≤
      pathRelativeMultiplier c n h.length*(pathLaw L (h.map f) n).mass w := by
  classical
  induction n generalizing h with
  | zero =>
    have he (x : Path X 0) : mapPath f 0 x=w := by cases w; rfl
    change (∑ x : Path X 0,if mapPath f 0 x=w then (pathLaw K h 0).mass x else 0)≤(1:ℝ)*1
    simp only [he,ite_true,(pathLaw K h 0).total,mul_one,le_refl]
  | succ n ih =>
    let mult := pathRelativeMultiplier c n (h.length+1)
    let tail := (pathLaw L (w.1::h.map f) n).mass w.2
    change (∑ z : X×Path X n,if mapPath f (n+1) z=w then
      (join (K h) (fun i=>pathLaw K (i::h) n)).mass z else 0)≤
      (c h.length*mult)*((L (h.map f)).mass w.1*tail)
    rw [Fintype.sum_prod_type]
    have hEq x z : mapPath f (n+1) (x,z)=w ↔ f x=w.1 ∧ mapPath f n z=w.2 :=
      ⟨fun e=>⟨congrArg Prod.fst e,congrArg Prod.snd e⟩,fun e=>Prod.ext e.1 e.2⟩
    have hTail (x : X) :
        (∑ z : Path X n,if mapPath f (n+1) (x,z)=w then
          (join (K h) (fun i=>pathLaw K (i::h) n)).mass (x,z) else 0)≤
          (if f x=w.1 then (K h).mass x else 0)*(mult*tail) := by
      by_cases hf : f x=w.1
      · rw [ite_eq_left hf]
        have hI := ih (x::h) w.2
        have hHx : (x::h).map f=w.1::h.map f := by simp [hf]
        rw [hHx,List.length_cons] at hI
        have hEq' : (∑ z : Path X n,if mapPath f (n+1) (x,z)=w then
            (join (K h) (fun i=>pathLaw K (i::h) n)).mass (x,z) else 0)=
            (K h).mass x*pushMass (mapPath f n) (pathLaw K (x::h) n).mass w.2 := by
          rw [pushMass,mul_sum]
          exact sum_congr rfl (fun z _=>by by_cases hz : mapPath f n z=w.2 <;> simp [join,hEq,hf,hz])
        exact hEq' ▸ mul_le_mul_of_nonneg_left hI ((K h).nonneg x)
      · simp only [hEq,hf,false_and,ite_false,sum_const_zero,zero_mul,le_refl]
    apply (sum_le_sum (fun x _=>hTail x)).trans
    rw [←sum_mul]
    have hK : (∑ x,if f x=w.1 then (K h).mass x else 0)≤c h.length*(L (h.map f)).mass w.1 :=
      hStep h w.1
    have hn : 0≤mult*tail := mul_nonneg (pathRelativeMultiplier_nonneg c hc n (h.length+1))
      ((pathLaw L _ n).nonneg w.2)
    exact (mul_le_mul_of_nonneg_right hK hn).trans_eq (by ring)

theorem actual_sparse_projection_positive_test
    (K : List X→FiniteLaw X) (L : List Y→FiniteLaw Y) (f : X→Y) (c : ℕ→ℝ)
    (hc : ∀ t,0≤c t)
    (hStep : ∀ h a, (mapLaw (K h) f).mass a≤c h.length*(L (h.map f)).mass a)
    (h : List X) (n : ℕ) (g : Path Y n→ℝ) (hg : ∀ w,0≤g w) :
    pathMean (pathLaw K h n) (g ∘ mapPath f n)≤
      pathRelativeMultiplier c n h.length*pathMean (pathLaw L (h.map f) n) g := by
  rw [←pathMean_mapLaw]
  unfold pathMean
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (actual_sparse_projection_relative_upper K L f c hc hStep h n w) (hg w)

#print axioms actual_sparse_projection_positive_test
end
end JSP960.CriticalQuery.Predictable
