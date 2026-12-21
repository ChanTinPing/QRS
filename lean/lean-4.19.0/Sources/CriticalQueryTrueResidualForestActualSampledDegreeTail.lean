module

public import CriticalQueryTrueFactorialMoments
public import CriticalQueryTrueResidualForestActualNativeComponentScalars
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

theorem forest_sampled_max_degree_exact_tail
    (G : SimpleGraph X) [DecidableRel G.Adj] (H : Finset X) (s b j Δ : ℕ) (hs : s≤H.card)
    (hb : j<b+1) (hD : ∀ x∈H,(hostHits G x H).card≤Δ) :
    sliceMean H s (fun S=>if ∃ x∈S,b≤(hostHits G x S).card then (1:ℝ) else 0)≤
      (H.card:ℝ)*(((Δ:ℝ)*((s:ℝ)/H.card))/((b+1-j:ℕ):ℝ))^j := by
  let q := (s:ℝ)/H.card
  let E := fun x S=>if b≤(S∩hostHits G x H).card then (1:ℝ) else 0
  have hS : sliceMean H s (fun S=>if ∃ x∈S,b≤(hostHits G x S).card then (1:ℝ) else 0)≤
      ∑ x∈H,sliceMean H s (E x) := by
    rw [←sliceMean_sum]
    unfold sliceMean
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro S hS
    have hsub := (mem_powersetCard.mp hS).1
    split
    · rename_i h
      obtain ⟨x,hx,hxB⟩ := h
      have he : hostHits G x S=S∩hostHits G x H := by ext y; simp [hostHits]; tauto
      have hh := single_le_sum (f:=fun y=>E y S)
        (fun y _=>by unfold E; dsimp only; split <;> norm_num) (hsub hx)
      rw [he] at hxB
      simpa only [E,if_pos hxB] using hh
    · exact sum_nonneg (fun y _=>by unfold E; split <;> norm_num)
  have hM (x : X) (hx : x∈H) : sliceMean H s (E x)≤(((Δ:ℝ)*q)/((b+1-j:ℕ):ℝ))^j := by
    let F := hostHits G x H
    let c := ((b+1-j:ℕ):ℝ)^j/(j.factorial:ℝ)
    have hc : 0<c := by
      have h : 0<((b+1-j:ℕ):ℝ) := by exact_mod_cast (show 0<b+1-j by omega)
      have hf : 0<(j.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      unfold c
      positivity
    have hh : c*sliceMean H s (E x)≤sliceMean H s (fun S=>((S∩F).card.choose j:ℝ)) := by
      rw [←sliceMean_smul]
      apply sliceMean_mono
      intro S
      unfold E
      by_cases hb' : b≤(S∩F).card
      · rw [if_pos hb',mul_one]
        have hc' : c≤(b.choose j:ℝ) := by
          unfold c
          exact Nat.pow_le_choose (α:=ℝ) j b
        exact hc'.trans (by exact_mod_cast Nat.choose_le_choose j hb')
      · rw [if_neg hb',mul_zero]
        positivity
    have hF := true_hypergeom_factorial_cap H F s j (filter_subset _ _) hs
    have hq : 0≤q := by unfold q; positivity
    have hQ : ((F.card:ℝ)*q)^j≤((Δ:ℝ)*q)^j :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast hD x hx) hq) j
    have hF' := hF.trans (div_le_div_of_nonneg_right hQ (by positivity))
    apply (le_of_mul_le_mul_left _ hc)
    have hEq : c*(((Δ:ℝ)*q)/((b+1-j:ℕ):ℝ))^j=((Δ:ℝ)*q)^j/(j.factorial:ℝ) := by
      unfold c
      rw [div_pow]
      have hD' : (0:ℝ)<((b+1-j:ℕ):ℝ) := by exact_mod_cast (show 0<b+1-j by omega)
      have hD0 : (((b+1-j:ℕ):ℝ)^j)≠0 := ne_of_gt (pow_pos hD' _)
      field_simp [hD0]
      ring
    rw [hEq]
    exact hh.trans hF'
  apply hS.trans
  exact (sum_le_sum hM).trans_eq (by simp [q,nsmul_eq_mul])

#print axioms forest_sampled_max_degree_exact_tail
end
end JSP960.CriticalQuery.FixedSample
