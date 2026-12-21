module

public import TrueFourCycleNativeMarkedSuffixAnneal
public import TrueFourCycleNativeDoubleFactorial
@[expose] public section

/-! Close the two-index numerical sum once decoded charts have the
physical spread and retained-clock cover. The pivot may be determined
only by the completed abstract suffix. The estimate sums over it
without paying the size of the ambient priority catalogue. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.CodegreeMomentAssembly
open MeasureTheory
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 2600000 in
theorem decoded_marked_stopped_continuation_anneal
    {H I A : Type*} [Fintype I] [DecidableEq A]
    {X : H→Type*} [∀ h,MeasurableSpace (X h)]
    (L M : ℕ) (Q : Fin L→Fin M→Type*) [∀ b c,Fintype (Q b c)]
    (P : OutcomeLaw H) (clock : (h : H)→Measure (X h)) (hFinite : ∀ h,IsFiniteMeasure (clock h))
    (event : I→(h : H)→Set (X h))
    (ok : (Σ b : Fin L,Σ c : Fin M,Q b c)→H→Bool)
    (rost : (Σ b : Fin L,Σ c : Fin M,Q b c)→List (Option A))
    (pre : (Σ b : Fin L,Σ c : Fin M,Q b c)→List A)
    (rows : (Σ b : Fin L,Σ c : Fin M,Q b c)→H→List A→Finset A)
    (B : ℕ) (hRows : ∀ j h p,(rows j h p).card≤B)
    (covers : (Σ b : Fin L,Σ c : Fin M,Q b c)→(h : H)→List A→Set (X h))
    (mark : (Σ b : Fin L,Σ c : Fin M,Q b c)→H→List A→Option I)
    (r E : ℕ) {R U V C p α β π : ℝ}
    (hR : 1≤R) (hU : 0≤U) (hV : 0≤V) (hC : 0≤C) (hp : 0≤p) (hα : 0≤α)
    (hβ : 0≤β) (hπ : 0≤π)
    (hLen : ∀ j,abstractSlotCount (rost j)=j.2.1.val)
    (hEnt : ∀ (b : Fin L) (c : Fin M),
      (Fintype.card (Q b c):ℝ)≤C*(R+(b.val:ℝ)+(c.val:ℝ))^E*U^b.val*V^c.val)
    (hSpread : ∀ j,prob P (ok j)≤π*p^(r+2*j.1.val))
    (hCover : ∀ i h,h∈P.outcomes → ∀ x∈event i h,∃ j,∃ w,
      w∈suffixWords (rows j h) (pre j) (rost j) ∧ mark j h w=some i ∧ x∈covers j h w)
    (hSup : ∀ j h w,∀ x∈covers j h w,ok j h=true)
    (hMass : ∀ j h,h∈P.outcomes → ok j h=true →
      ∀ w∈suffixWords (rows j h) (pre j) (rost j),
        (clock h (covers j h w)).toReal≤β*α^(j.1.val+j.2.1.val)/((j.1.val+j.2.1.val).factorial:ℝ)) :
    (∑ i,mixedClockMass P clock (event i))≤
      (π*β*C*p^r)*(R^E*(E.factorial:ℝ)*Real.exp 1)^2 *
        Real.exp (Real.exp 1*(U*p^2*α+V*(B:ℝ)*α)) := by
  classical
  let price (j : Σ b : Fin L,Σ c : Fin M,Q b c) :=
    β*α^(j.1.val+j.2.1.val)/((j.1.val+j.2.1.val).factorial:ℝ)
  have hR0 : 0≤R := by linarith
  have h₁ := mixed_marked_prefix_and_abstract_suffix_mass P clock hFinite event ok rost pre rows B hRows
    covers mark price (fun _=>by unfold price; positivity) hCover hSup hMass
  refine h₁.trans ?_
  rw [Fintype.sum_sigma]
  have hTwo : (∑ b : Fin L,∑ c : Fin M,∑ q : Q b c,
      prob P (ok ⟨b,c,q⟩) * ((B:ℝ)^abstractSlotCount (rost ⟨b,c,q⟩) * price ⟨b,c,q⟩))≤
      ∑ b : Fin L,∑ c : Fin M,(π*β*C*p^r)*
        ((R+(b.val:ℝ)+(c.val:ℝ))^E*(U*p^2*α)^b.val*(V*(B:ℝ)*α)^c.val/
          ((b.val+c.val).factorial:ℝ)) := by
    apply Finset.sum_le_sum
    intro b _
    apply Finset.sum_le_sum
    intro c _
    simp only [hLen]
    calc
      _ ≤ ∑ _q : Q b c,(π*p^(r+2*b.val))*((B:ℝ)^c.val*(β*α^(b.val+c.val)/((b.val+c.val).factorial:ℝ))) := by
        apply Finset.sum_le_sum
        intro q _
        exact mul_le_mul_of_nonneg_right (hSpread ⟨b,c,q⟩) (by unfold price; positivity)
      _ = (Fintype.card (Q b c):ℝ)*((π*p^(r+2*b.val))*
          ((B:ℝ)^c.val*(β*α^(b.val+c.val)/((b.val+c.val).factorial:ℝ)))) := by simp
      _ ≤ (C*(R+(b.val:ℝ)+(c.val:ℝ))^E*U^b.val*V^c.val)*
          ((π*p^(r+2*b.val))*((B:ℝ)^c.val*(β*α^(b.val+c.val)/((b.val+c.val).factorial:ℝ)))) :=
        mul_le_mul_of_nonneg_right (hEnt b c) (by positivity)
      _ = _ := by
        rw [pow_add p r (2*b.val),pow_mul p 2 b.val,pow_add α,mul_pow,mul_pow,mul_pow,mul_pow]
        ring
  simp only [Fintype.sum_sigma] at *
  refine hTwo.trans ?_
  let num := fun (b c : ℕ)=>
    (R+(b:ℝ)+(c:ℝ))^E*(U*p^2*α)^b*(V*(B:ℝ)*α)^c/((b+c).factorial:ℝ)
  have hNum : (∑ b : Fin L,∑ c : Fin M,num b.val c.val) ≤
      (R^E*(E.factorial:ℝ)*Real.exp 1)^2 *
        Real.exp (Real.exp 1*(U*p^2*α+V*(B:ℝ)*α)) := by
    have hEq : (∑ b : Fin L,∑ c : Fin M,num b.val c.val)=∑ b∈Finset.range L,∑ c∈Finset.range M,num b c := by
      rw [Fin.sum_univ_eq_sum_range (fun b : ℕ=>∑ c : Fin M,num b c.val)]
      exact Finset.sum_congr rfl (fun b _=>Fin.sum_univ_eq_sum_range (num b) M)
    rw [hEq]
    exact split_physical_abstract_factorial_sum (x:=U*p^2*α) (y:=V*(B:ℝ)*α)
      hR (by positivity) (by positivity) E L M
  change (∑ b : Fin L,∑ c : Fin M,(π*β*C*p^r)*num b.val c.val) ≤ _
  simp only [←Finset.mul_sum]
  calc
    _ ≤ (π*β*C*p^r)*((R^E*(E.factorial:ℝ)*Real.exp 1)^2 *
        Real.exp (Real.exp 1*(U*p^2*α+V*(B:ℝ)*α))) :=
      mul_le_mul_of_nonneg_left hNum (by positivity)
    _ = _ := by ring

end
end JSP960.TrueFourCycle

