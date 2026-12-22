module

public import CriticalQueryTrueResidualForestCyclicExtension
public import CriticalQueryTrueResidualForestWalkTrace
public import CriticalQueryTrueResidualForestHostStationary
public import CriticalQueryTrueResidualForestLabelings
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestOrientedCycle (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (l : ℕ) : Finset (Σ _ : V,List V) :=
  H.sigma (fun x=>(forestWalkTail G H x l).filter
    (fun w=>(x::w).Nodup ∧ G.Adj (w.getLastD x) x))

theorem forest_walk_tail_endpoint_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (x : V) (f : V→ℝ) (l : ℕ) :
    (∑ w∈forestWalkTail G H x l,f (w.getLastD x)) =
      forestKernelIterate H (forestAdjMatrix G) f l x := by
  induction l generalizing x with
  | zero => simp [forestWalkTail,forestKernelIterate]
  | succ l ih =>
      rw [forestWalkTail,sum_biUnion]
      · have hE (y : V) :
            (∑ w∈(forestWalkTail G H y l).image (List.cons y), f (w.getLastD x)) =
              forestKernelIterate H (forestAdjMatrix G) f l y := by
          rw [sum_image]
          · rw [←ih]
            apply sum_congr rfl
            intro w _
            cases w <;> rfl
          · intro a _ b _ h
            exact (List.cons.inj h).2
        simp_rw [hE]
        rw [sum_filter,forestKernelIterate,forestKernelApply]
        apply sum_congr rfl
        intro y _
        unfold forestAdjMatrix
        split <;> simp_all
      · intro a _ b _ hne
        apply disjoint_left.mpr
        intro w ha hb
        obtain ⟨u,_,heu⟩ := mem_image.mp ha
        obtain ⟨v,_,hev⟩ := mem_image.mp hb
        exact hne ((List.cons.inj (heu.trans hev.symm)).1)

theorem forest_oriented_cycle_trace (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (l : ℕ) :
    ((forestOrientedCycle G H l).card:ℝ)≤forestWalkTrace H (forestAdjMatrix G) (l+1) := by
  unfold forestOrientedCycle forestWalkTrace
  rw [card_sigma,Nat.cast_sum]
  apply sum_le_sum
  intro x hx
  calc
    _ ≤ ∑ w∈forestWalkTail G H x l,forestAdjMatrix G (w.getLastD x) x := by
      rw [card_filter]
      push_cast
      apply sum_le_sum
      intro w _
      by_cases ha : G.Adj (w.getLastD x) x
      · unfold forestAdjMatrix
        rw [ite_eq_left ha]
        split <;> norm_num
      · unfold forestAdjMatrix
        rw [ite_eq_right ha,ite_eq_right (fun h=>ha h.2)]
    _ = _ := by
      rw [forest_walk_tail_endpoint_sum G H x (fun y=>forestAdjMatrix G y x) l]
      have hEnd (z : V) : forestKernelApply H (forestAdjMatrix G) (forestPointAtom x) z =
          forestAdjMatrix G z x := by
        unfold forestKernelApply forestPointAtom
        simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',ite_eq_left hx]
      have hIter (f : V→ℝ) (m : ℕ) :
          forestKernelIterate H (forestAdjMatrix G) (forestKernelApply H (forestAdjMatrix G) f) m =
            forestKernelIterate H (forestAdjMatrix G) f (m+1) := by
        induction m with
        | zero => rfl
        | succ m ih => simp only [forestKernelIterate]; rw [ih]; rfl
      rw [show (fun z=>forestAdjMatrix G z x)=forestKernelApply H (forestAdjMatrix G) (forestPointAtom x)
        from funext (fun z=>(hEnd z).symm),hIter]

omit [DecidableEq V] in
theorem forest_kernel_iterate_majorant (H : Finset V) (A P : V→V→ℝ)
    (D : ℝ) (hD : 0≤D) (hA : ∀ x∈H,∀ y∈H,0≤A x y)
    (hP : ∀ x∈H,∀ y∈H,0≤P x y)
    (hAP : ∀ x∈H,∀ y∈H,A x y≤D*P x y)
    (f : V→ℝ) (hf : ∀ x∈H,0≤f x) (l : ℕ) (x : V) (hx : x∈H) :
    (0≤forestKernelIterate H A f l x) ∧ (0≤forestKernelIterate H P f l x) ∧
      forestKernelIterate H A f l x≤D^l*forestKernelIterate H P f l x := by
  induction l generalizing x with
  | zero => simpa only [forestKernelIterate,pow_zero,one_mul] using ⟨hf x hx,hf x hx,le_rfl⟩
  | succ l ih =>
      simp only [forestKernelIterate,forestKernelApply]
      refine ⟨sum_nonneg (fun y hy=>mul_nonneg (hA x hx y hy) (ih y hy).1),
        sum_nonneg (fun y hy=>mul_nonneg (hP x hx y hy) (ih y hy).2.1),?_⟩
      rw [mul_sum]
      apply sum_le_sum
      intro y hy
      calc
        _ ≤ (D*P x y)*(forestKernelIterate H A f l y) :=
          mul_le_mul_of_nonneg_right (hAP x hx y hy) (ih y hy).1
        _ ≤ (D*P x y)*(D^l*forestKernelIterate H P f l y) :=
          mul_le_mul_of_nonneg_left (ih y hy).2.2 (mul_nonneg hD (hP x hx y hy))
        _ = _ := by rw [pow_succ]; ring

/-- A physical long-ring bound with the residual kernel's signed contraction.
The factor (1+Nsqrt{\delta^l}) handles all long ring lengths at once once
the contraction is polynomial. Small fixed lengths retain their own moments. -/
theorem forest_oriented_cycle_reference_envelope
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (P : V→V→ℝ) (w : V→ℝ) (D δ : ℝ) (hD : 0≤D) (hδ : 0≤δ)
    (hP : ∀ x∈H,∀ y∈H,0≤P x y)
    (hAP : ∀ x∈H,∀ y∈H,forestAdjMatrix G x y≤D*P x y)
    (hRow : ∀ x∈H,∑ y∈H,P x y=1)
    (hStat : ∀ y∈H,∑ x∈H,w x*P x y=w y)
    (hw : ∀ x∈H,0<w x) (hwt : ∑ x∈H,w x=1)
    (hL2 : ∀ f : V→ℝ,(∑ x∈H,w x*(forestKernelApply H (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x∈H,w x*(f x)^2)) (l : ℕ) :
    ((forestOrientedCycle G H l).card:ℝ)≤D^(l+1)*(1+(H.card:ℝ)*Real.sqrt (δ^(l+1))) := by
  refine (forest_oriented_cycle_trace G H l).trans ?_
  have h := forest_walk_trace_mixing H P w δ hδ hRow hStat hw hwt hL2 (l+1)
  have ht : forestWalkTrace H P (l+1)≤1+(H.card:ℝ)*Real.sqrt (δ^(l+1)) := by
    linarith only [(abs_le.mp h).2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (pow_nonneg hD _))
  unfold forestWalkTrace
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  exact (forest_kernel_iterate_majorant H (forestAdjMatrix G) P D hD
    (fun x _ y _=>by unfold forestAdjMatrix; split <;> norm_num) hP hAP (forestPointAtom x)
    (fun z _=>by unfold forestPointAtom; split <;> norm_num) (l+1) x hx).2.2

end
end JSP960.CriticalQuery.FixedSample

