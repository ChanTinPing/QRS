module

public import TrueFourCycleNonincidentRimScale
public import TrueFourCycleActualClipEnvelope
public import TrueFourCycleNonincidentSweepBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

/-- Sum over the four-root placements, finitely many changed masks and
live-rim patterns, allowing every placement to depend on the real prefix.
The individual prices in this sum are already averaged over that same
prefix law, including hosts on which the corresponding event is empty. -/
theorem nonincident_annealed_rim_sum
    {X : Type*} (T : Finset X) (n L J : ℕ) (_hL : L≤4)
    (hT : T.card≤J*n^4)
    (q p W raw high : ℝ) (hq : 0≤q) (hp : 0≤p) (hp₁ : p≤1)
    (hW : 0≤W) (hRaw : 0≤raw) (hHigh : 0≤high)
    (P : X→ℝ) (hP : ∀ x∈T,P x≤q^(L+2)*W+raw+high) :
    ∑ x∈T,p^(4-L)*P x≤
      (J:ℝ)*((n:ℝ)^4*q^(L+2)*p^(4-L)*W+(n:ℝ)^4*(raw+high)) := by
  have hP' (x : X) (hx : x∈T) :
      p^(4-L)*P x≤p^(4-L)*q^(L+2)*W+(raw+high) := by
    have hB : p^(4-L)≤1 := pow_le_one₀ hp hp₁
    have hF := mul_le_mul_of_nonneg_left (hP x hx) (pow_nonneg hp (4-L))
    have hR := mul_le_mul_of_nonneg_right hB (add_nonneg hRaw hHigh)
    nlinarith only [hF,hR]
  have hBody : 0≤p^(4-L)*q^(L+2)*W+(raw+high) := by positivity
  calc
    _ ≤ ∑ _x∈T,(p^(4-L)*q^(L+2)*W+(raw+high)) := Finset.sum_le_sum hP'
    _ = (T.card:ℝ)*(p^(4-L)*q^(L+2)*W+(raw+high)) := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((J*n^4:ℕ):ℝ)*(p^(4-L)*q^(L+2)*W+(raw+high)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hBody
    _ = _ := by push_cast; ring

/-- The clipping operation does not introduce a new sector: the
nonincident clock comparison pays exactly the part of the clip not
already paid by the all-off singleton's dirty event. -/
theorem nonincident_both_clips_annealed
    {Ω : Type*} (S : Finset Ω) (w : Ω→ℝ)
    (on off beforeOn beforeOff base clean dirty nonOn nonOff U : Ω→Fin 4→ℝ)
    (live : Ω→Fin 4→Bool) (p : ℝ)
    (hw : ∀ x∈S,0≤w x) (hp : 0≤p) (hp₁ : p≤1)
    (hOn : ∀ x∈S,∀ j,0≤on x j ∧ on x j≤1)
    (hOff : ∀ x∈S,∀ j,0≤off x j ∧ off x j≤1)
    (hU : ∀ x∈S,∀ j,0≤U x j)
    (hZero : ∀ x∈S,∀ j,live x j=false → on x j=0 ∧ off x j=0)
    (hIncident : ∀ x∈S,∀ j,on x j≤beforeOn x j ∧ off x j≤beforeOff x j)
    (hCompare : ∀ x∈S,∀ j,beforeOn x j≤base x j+nonOn x j ∧
      beforeOff x j≤base x j+nonOff x j)
    (hBase : ∀ x∈S,∀ j,base x j≤clean x j+dirty x j ∧ clean x j≤U x j)
    (hNonneg : ∀ x∈S,∀ j,0≤dirty x j ∧ 0≤nonOn x j ∧ 0≤nonOff x j)
    (M : Ω→ℝ)
    (hMiddle : ∀ x∈S,
      |(∏ j,(min (on x j) (U x j)-p))-(∏ j,(min (off x j) (U x j)-p))|≤M x) :
    let clipDebt (err : Ω→Fin 4→ℝ) (x : Ω) :=
      let L : Fin 4→ℝ := fun j=>if live x j then 1 else p
      let E : Fin 4→ℝ := fun j=>if live x j then dirty x j+err x j else 0
      E 0*L 1*L 2*L 3+L 0*E 1*L 2*L 3+L 0*L 1*E 2*L 3+L 0*L 1*L 2*E 3
    (∑ x∈S,w x*|(∏ j,(on x j-p))-(∏ j,(off x j-p))|)≤
      (∑ x∈S,w x*clipDebt nonOn x)+(∑ x∈S,w x*M x)+(∑ x∈S,w x*clipDebt nonOff x) := by
  intro clipDebt
  apply recover_unclipped_independent_product S w
    (fun x=>∏ j,(on x j-p)) (fun x=>∏ j,(off x j-p))
    (fun x=>∏ j,(min (on x j) (U x j)-p))
    (fun x=>∏ j,(min (off x j) (U x j)-p)) (clipDebt nonOn) M (clipDebt nonOff) hw ?_ hMiddle ?_
  · intro x hx
    apply live_rim_clipping_product (on x) (U x) (live x) p
      (fun j=>dirty x j+nonOn x j) hp hp₁ (hOn x hx) (hU x hx)
      (fun j hz=>(hZero x hx j hz).1)
    intro j _
    exact incident_last_actual_clip_cost _ _ _ _ _ _ _ (hIncident x hx j).1
      (hCompare x hx j).1 (hBase x hx j).1 (hBase x hx j).2
      (hNonneg x hx j).1 (hNonneg x hx j).2.1
  · intro x hx
    rw [abs_sub_comm]
    apply live_rim_clipping_product (off x) (U x) (live x) p
      (fun j=>dirty x j+nonOff x j) hp hp₁ (hOff x hx) (hU x hx)
      (fun j hz=>(hZero x hx j hz).2)
    intro j _
    exact incident_last_actual_clip_cost _ _ _ _ _ _ _ (hIncident x hx j).2
      (hCompare x hx j).2 (hBase x hx j).1 (hBase x hx j).2
      (hNonneg x hx j).1 (hNonneg x hx j).2.2

end
end JSP960.TrueFourCycle
