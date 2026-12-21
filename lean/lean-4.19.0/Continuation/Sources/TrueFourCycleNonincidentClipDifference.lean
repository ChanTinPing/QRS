module

public import TrueFourCycleIndependentDebtEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

theorem min_fixed_abs_difference (a b u : ℝ) :
    |min a u-min b u|≤|a-b| := by
  rcases le_total a b with h|h
  · have hM : min a u≤min b u := min_le_min_right u h
    rw [abs_of_nonpos (sub_nonpos.mpr hM),abs_of_nonpos (sub_nonpos.mpr h)]
    rcases le_total u a with ha|ha
    · rw [min_eq_right ha,min_eq_right (ha.trans h)]
      linarith
    · rw [min_eq_left ha]
      linarith [min_le_left b u]
  · have hM : min b u≤min a u := min_le_min_right u h
    rw [abs_of_nonneg (sub_nonneg.mpr hM),abs_of_nonneg (sub_nonneg.mpr h)]
    rcases le_total u b with hb|hb
    · rw [min_eq_right hb,min_eq_right (hb.trans h)]
      linarith
    · rw [min_eq_left hb]
      linarith [min_le_left a u]

def fourRimClipDefect (a U : Fin 4→ℝ) (p : ℝ) : ℝ :=
  (∏ j,(a j-p))-(∏ j,(min (a j) (U j)-p))

/-- Nonincident masks are compared as a **difference of defects**, not by
bounding two absolute defects. Any common all-off dirty mass therefore
does not enter. The same weighted marginal coupling pays both paths. -/
theorem nonincident_clip_defect_difference
    (a b U d : Fin 4→ℝ) (live : Fin 4→Bool) (p : ℝ)
    (hp : 0≤p) (hp₁ : p≤1)
    (ha : ∀ j,0≤a j ∧ a j≤1) (hb : ∀ j,0≤b j ∧ b j≤1)
    (hU : ∀ j,0≤U j)
    (hAbs : ∀ j,live j=false → a j=0 ∧ b j=0)
    (hd : ∀ j,|a j-b j|≤d j) :
    let L : Fin 4→ℝ := fun j=>if live j then 1 else p
    let E : Fin 4→ℝ := fun j=>if live j then d j else 0
    |fourRimClipDefect a U p-fourRimClipDefect b U p|≤
      2*(E 0*L 1*L 2*L 3+L 0*E 1*L 2*L 3+L 0*L 1*E 2*L 3+L 0*L 1*L 2*E 3) := by
  intro L E
  let W := E 0*L 1*L 2*L 3+L 0*E 1*L 2*L 3+L 0*L 1*E 2*L 3+L 0*L 1*L 2*E 3
  have hEnv (x : Fin 4→ℝ) (hx : ∀ j,0≤x j ∧ x j≤1)
      (hz : ∀ j,live j=false → x j=0) :
      ∀ j,|x j-p|≤L j := by
    intro j
    cases h : live j
    · simp [L,h,hz j h,abs_of_nonneg hp]
    · have he : |x j-p|≤1 := abs_le.mpr ⟨by linarith [(hx j).1],by linarith [(hx j).2]⟩
      simpa [L,h] using he
  have hRaw : |(∏ j,(a j-p))-(∏ j,(b j-p))|≤W := by
    apply independent_rim_fin_four_telescope _ _ L E
      (hEnv a ha fun j h=>(hAbs j h).1) (hEnv b hb fun j h=>(hAbs j h).2)
    intro j
    rw [sub_sub_sub_cancel_right]
    cases h : live j
    · simp [E,h,(hAbs j h).1,(hAbs j h).2]
    · simpa [E,h] using hd j
  have hClipped : |(∏ j,(min (a j) (U j)-p))-(∏ j,(min (b j) (U j)-p))|≤W := by
    have hRange (x : Fin 4→ℝ) (hx : ∀ j,0≤x j ∧ x j≤1) :
        ∀ j,0≤min (x j) (U j) ∧ min (x j) (U j)≤1 :=
      fun j=>⟨le_min (hx j).1 (hU j),(min_le_left _ _).trans (hx j).2⟩
    apply independent_rim_fin_four_telescope _ _ L E
      (hEnv (fun j=>min (a j) (U j)) (hRange a ha) (by
        intro j h
        simp [(hAbs j h).1,min_eq_left (hU j)]))
      (hEnv (fun j=>min (b j) (U j)) (hRange b hb) (by
        intro j h
        simp [(hAbs j h).2,min_eq_left (hU j)]))
    intro j
    rw [sub_sub_sub_cancel_right]
    cases h : live j
    · simp [E,h,(hAbs j h).1,(hAbs j h).2]
    · simpa [E,h] using (min_fixed_abs_difference (a j) (b j) (U j)).trans (hd j)
  unfold fourRimClipDefect
  have hEq : (∏ j,(a j-p))-(∏ j,(min (a j) (U j)-p))-
      ((∏ j,(b j-p))-(∏ j,(min (b j) (U j)-p))) =
      ((∏ j,(a j-p))-(∏ j,(b j-p)))-
      ((∏ j,(min (a j) (U j)-p))-(∏ j,(min (b j) (U j)-p))) := by ring
  rw [hEq]
  exact (abs_sub _ _).trans (by change _≤2*W; linarith)


/-- All changed coordinates are physically live. Each of the four terms
therefore pays exactly the same absent-rim factor p^(4−L). -/
theorem nonincident_live_envelope_exact
    (d : Fin 4→ℝ) (live : Fin 4→Bool) (p : ℝ) :
    let L : Fin 4→ℝ := fun j=>if live j then 1 else p
    let E : Fin 4→ℝ := fun j=>if live j then d j else 0
    let A : Finset (Fin 4) := Finset.univ.filter fun j=>live j=false
    E 0*L 1*L 2*L 3+L 0*E 1*L 2*L 3+L 0*L 1*E 2*L 3+L 0*L 1*L 2*E 3 =
      p^A.card*∑ j,E j := by
  classical
  intro L E A
  have hProd : (∏ j,L j)=p^A.card := by
    calc
      _ = ∏ j : Fin 4,if live j=false then p else 1 := by
        apply Finset.prod_congr rfl
        intro j _
        cases h : live j <;> simp [L,h]
      _ = ∏ j∈A,p := by rw [Finset.prod_filter]
      _ = _ := by simp
  rw [←hProd,Fin.prod_univ_four,Fin.sum_univ_four]
  have hAdd j : L j*E j=E j := by
    cases h : live j <;> simp [L,E,h]
  calc
    _ = L 0*E 0*L 1*L 2*L 3+L 0*(L 1*E 1)*L 2*L 3+
        L 0*L 1*(L 2*E 2)*L 3+L 0*L 1*L 2*(L 3*E 3) := by
      rw [hAdd,hAdd,hAdd,hAdd]
    _ = _ := by ring

end
end JSP960.TrueFourCycle
