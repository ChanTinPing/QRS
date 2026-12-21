module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualBareFullCharge
public import TrueFourCycleEffectiveSignedResourceProxyPathFixedShortPhysicalWheel
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

/-- Pay short words by genuine simple occupied wheels, not by the trace
of the unrestricted short walk; the latter is useful only after mixing.
The two arguments deliberately have different word carriers. -/
theorem effective_proxy_mixed_short_long_fold
    {g : Graph} {D : ℝ} (hD : 0<D) (N k s : ℕ)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<N)
    (F : ∀ u : GraphVertex g,(Fin (k+3)→effectivePhysicalSpoke g u)→ℝ)
    (Z C B R Q : ℝ) (hC : 0≤C) (hB : 0≤B)
    (hF : ∀ u w,|F u w|≤B*(D⁻¹)^(k+2))
    (hZero : ∀ u (w : Fin (k+3)→effectivePhysicalSpoke g u),(∃ j : Fin (k+2),
      effectivePhysicalLink g u D (w j.castSucc) (w j.succ)=0)→F u w=0)
    (hShort : k+2<s→effectiveCountOccupiedWheels N k g≤Q*D^(k+2))
    (hLong : s≤k+2→∀ u : GraphVertex g,
      (∑ x : effectivePhysicalSpoke g u,∑ z : Fin (k+2)→effectivePhysicalSpoke g u,
        (D*effectivePhysicalLink g u D ((Fin.cons (α:=fun _ : Fin (k+3)=>effectivePhysicalSpoke g u) x z) (Fin.last (k+2))) x)*
          effectiveProxyStaticWordWeight (effectivePhysicalLink g u D) x z)≤R)
    (hVertex : (Fintype.card (GraphVertex g):ℝ)≤N)
    (hR : 0≤R)
    (hi : Z≤C*(∑ u : GraphVertex g,∑ x : effectivePhysicalSpoke g u,
      ∑ y : effectivePhysicalSpoke g u,(D*effectivePhysicalLink g u D y x)*
        (∑ w : EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort,F u w.val)))
    (hf : Z≤C*(∑ u : GraphVertex g,∑ x : effectivePhysicalSpoke g u,
      ∑ z : Fin (k+2)→effectivePhysicalSpoke g u,
      (D*effectivePhysicalLink g u D ((Fin.cons (α:=fun _ : Fin (k+3)=>effectivePhysicalSpoke g u) x z) (Fin.last (k+2))) x)*F u (Fin.cons (α:=fun _ : Fin (k+3)=>effectivePhysicalSpoke g u) x z))) :
    Z≤C*(B*(if k+2<s then Q else N*R)) := by
  classical
  have hBi : 0≤B*(D⁻¹)^(k+2) := mul_nonneg hB (by positivity)
  have hMask (u : GraphVertex g) (x y : effectivePhysicalSpoke g u) :
      0≤D*effectivePhysicalLink g u D x y ∧ D*effectivePhysicalLink g u D x y≤1 := by
    unfold effectivePhysicalLink
    split
    · rw [mul_inv_cancel₀ hD.ne']
      exact ⟨zero_le_one,le_rfl⟩
    · simp
  split_ifs with hs
  · refine hi.trans (mul_le_mul_of_nonneg_left ?_ hC)
    calc
      _ ≤ ∑ u : GraphVertex g,∑ x : effectivePhysicalSpoke g u,
          ∑ y : effectivePhysicalSpoke g u,
            ∑ w : EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort,|F u w.val| := by
        refine sum_le_sum fun u _=>sum_le_sum fun x _=>sum_le_sum fun y _=>?_
        rw [mul_sum]
        refine sum_le_sum fun w _=>?_
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hMask u y x).1).trans
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hMask u y x).2 (abs_nonneg (F u w.val)))
      _ ≤ effectiveCountOccupiedWheels N k g*(B*(D⁻¹)^(k+2)) :=
        effective_proxy_fixed_short_physical_wheel_fold (D:=D) N k hSort hBound
          (fun u _ _ w=>F u w.val) hBi (fun u _ _ w=>hF u w.val)
      _ ≤ (Q*D^(k+2))*(B*(D⁻¹)^(k+2)) :=
        mul_le_mul_of_nonneg_right (hShort hs) hBi
      _ = B*Q := by
        rw [inv_pow]
        have hDn : D^(k+2)≠0 := pow_ne_zero _ hD.ne'
        field_simp [hDn]
        ring
  · refine hf.trans (mul_le_mul_of_nonneg_left ?_ hC)
    calc
      _ ≤ ∑ u : GraphVertex g,B*R := by
        refine sum_le_sum fun u _=> le_trans ?_
          (effective_proxy_actual_bare_full_term_charge u hD (k+2) (F u) B R hB
            (hF u) (hZero u) (hLong (Nat.le_of_not_gt hs) u))
        exact sum_le_sum fun x _=>sum_le_sum fun z _=>
          mul_le_mul_of_nonneg_left (le_abs_self _) (hMask u _ _).1
      _ = (Fintype.card (GraphVertex g):ℝ)*(B*R) := by
        simp only [sum_const,card_univ,nsmul_eq_mul]
      _ ≤ (N:ℝ)*(B*R) := mul_le_mul_of_nonneg_right hVertex (mul_nonneg hB hR)
      _ = B*((N:ℝ)*R) := by ring

#print axioms effective_proxy_mixed_short_long_fold
end
end JSP960.TrueFourCycle
