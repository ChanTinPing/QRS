module

public import Response.SATSign.OrbitUpdate
public import Response.SATSign.AffineExp
@[expose] public section

namespace Response.SATSign

/-- Endpoint bound in units F²; the sign of the affine slope chooses
which exp(t) enclosure endpoint is safe. -/
theorem tangent_endpoint {F l t g gt eHi : ℝ} (hF : 0 < F)
    (hL : g ≤ F*Real.exp (t/F)) (hU : F*Real.exp (t/F) ≤ gt)
    (he : F*Real.exp (l/F) ≤ eHi) :
    F^2*expResid (t/F) (l/F) ≤
      F*eHi - (F+l-t)*(if 0≤F+l-t then g else gt) := by
  have he' := mul_le_mul_of_nonneg_left he hF.le
  have hn : F^2*expResid (t/F) (l/F) =
      F*(F*Real.exp (l/F)) - (F+l-t)*(F*Real.exp (t/F)) := by
    unfold expResid
    field_simp [hF.ne']
  rw [hn]
  by_cases hs : 0≤F+l-t
  · rw [if_pos hs]
    exact sub_le_sub he' (mul_le_mul_of_nonneg_left hL hs)
  · rw [if_neg hs]
    exact sub_le_sub he' (mul_le_mul_of_nonpos_left hU (le_of_not_ge hs))

/-- Real meaning of one row's stored tangent. Keep `shared` outside the
interval so that all rows carrying a given prior moment can cancel it
before radius is charged. -/
theorem tangent_row_semantics {F l u t g gt lHi uHi x cent shared rad : ℝ}
    (hF : 0<F) (hl : -26≤l/F) (hu : u/F≤0)
    (ht : t ∈ Set.Icc l u) (hx : x ∈ Set.Icc (l/F) (u/F))
    (hg : 0≤g) (hL : g≤F*Real.exp (t/F)) (hU : F*Real.exp (t/F)≤gt)
    (hel : F*Real.exp (l/F)≤lHi) (heu : F*Real.exp (u/F)≤uHi)
    (hr : |F^2*x-cent-shared|≤rad) :
    let q := g*(cent+F*(F-t))
    let r := g*rad + 27*(gt-g)*F^2
    let face := fun z w : ℝ => F*w - (F+z-t)*(if 0≤F+z-t then g else gt)
    let e := max 0 (max (face l lHi) (face u uHi))
    q-r ≤ F^3*Real.exp x-g*shared ∧ F^3*Real.exp x-g*shared ≤ q+r+e*F := by
  let rL := F*lHi-(F+l-t)*(if 0≤F+l-t then g else gt)
  let rU := F*uHi-(F+u-t)*(if 0≤F+u-t then g else gt)
  let e := max 0 (max rL rU)
  let Q := Real.exp (t/F)
  let L := 1+x-t/F
  have hLR : (l/F) ≤ t/F := div_le_div_of_nonneg_right ht.1 hF.le
  have hRL : t/F ≤ u/F := div_le_div_of_nonneg_right ht.2 hF.le
  have hL27 : |L| ≤ 27 := by
    unfold L
    exact abs_le.mpr ⟨by linarith only [hx.1,hl,hRL,hu],by linarith only [hx.2,hu,hLR,hl]⟩
  have hQ : 0≤F*Q-g := sub_nonneg.mpr hL
  have hQ' : F*Q-g≤gt-g := sub_le_sub_right hU _
  have hE : 0≤expResid (t/F) x := expResid_nonneg _ _
  have hE' : F^2*expResid (t/F) x ≤ e := by
    refine (mul_le_mul_of_nonneg_left (expResid_le_faces (t:=t/F) hx) (sq_nonneg _)).trans ?_
    rw [mul_max_of_nonneg _ _ (sq_nonneg _)]
    have hle := tangent_endpoint hF hL hU hel
    have hue := tangent_endpoint hF hL hU heu
    exact (max_le_max hle hue).trans (le_max_right _ _)
  have hP : |(F*Q-g)*L| ≤ 27*(gt-g) := by
    rw [abs_mul,abs_of_nonneg hQ,mul_comm 27]
    exact mul_le_mul hQ' hL27 (abs_nonneg _) (hQ.trans hQ')
  let d := F^2*x-cent-shared
  have hD : |g*d|≤g*rad := by
    rw [abs_mul,abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left hr hg
  have hPF : |F^2*((F*Q-g)*L)| ≤ 27*(gt-g)*F^2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg F), mul_comm (F^2)]
    exact mul_le_mul_of_nonneg_right hP (sq_nonneg F)
  have hRF : 0≤F^3*expResid (t/F) x ∧ F^3*expResid (t/F) x ≤ e*F := by
    refine ⟨mul_nonneg (pow_nonneg hF.le _) hE,?_⟩
    have ha := mul_le_mul_of_nonneg_right hE' hF.le
    convert ha using 1
    ring
  have heq :
      F^3*Real.exp x-g*shared =
      g*(cent+F*(F-t))+g*d+F^2*((F*Q-g)*L)+F^3*expResid (t/F) x := by
    unfold d Q L expResid
    field_simp [hF.ne']
    ring
  change g*(cent+F*(F-t))-(g*rad+27*(gt-g)*F^2) ≤ F^3*Real.exp x-g*shared ∧
    F^3*Real.exp x-g*shared ≤ g*(cent+F*(F-t))+(g*rad+27*(gt-g)*F^2)+e*F
  rw [heq]
  obtain ⟨hlD,huD⟩ := abs_le.mp hD
  obtain ⟨hlP,huP⟩ := abs_le.mp hPF
  exact ⟨by linarith only [hlD,hlP,hRF.1],by linarith only [huD,huP,hRF.2]⟩

theorem exp_intersect_sound {F cent d : ℤ} (hF : 0<F) {x : ℝ}
    (hx : x ∈ Set.Icc (-26:ℝ) 0) (hd : |(F:ℝ)^2*x-(cent:ℝ)| ≤ (d:ℝ)) :
    x ∈ Set.Icc
      (((max (-26*F) ((cent-d)/F):ℤ):ℝ)/(F:ℝ))
      (((min 0 (ceilDiv (cent+d) F):ℤ):ℝ)/(F:ℝ)) := by
  have hFp : (0:ℝ)<F := by exact_mod_cast hF
  have hA := floor_le_div (cent-d) hF
  have hB := div_le_ceil (cent+d) hF
  push_cast at hA hB
  obtain ⟨hD,hE⟩ := abs_le.mp hd
  constructor
  · apply (div_le_iff₀ hFp).mpr
    push_cast
    apply max_le
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_right hx.1 hFp.le
    · refine hA.trans ((div_le_iff₀ hFp).2 ?_)
      linarith only [hD]
  · apply (le_div_iff₀ hFp).mpr
    push_cast
    apply le_min
    · exact mul_nonpos_of_nonpos_of_nonneg hx.2 hFp.le
    · refine ((le_div_iff₀ hFp).2 ?_).trans hB
      linarith only [hE]

/-- Soundness for the exact stored tangents, including the common units. -/
theorem orbitTangentOn_sound {cent rad l h : ℤ} (hl : -26*orbitScale≤l) (hh : h≤0)
    (hlh : l≤h) {x u : ℝ}
    (hx : x ∈ Set.Icc ((l:ℝ)/(orbitScale:ℝ)) ((h:ℝ)/(orbitScale:ℝ)))
    (hd : |((orbitScale:ℝ)^2)*x-(cent:ℝ)-u| ≤ (rad:ℝ)) :
    ∃ e, orbitTangentOn cent rad l h = .ok e ∧
      (e.lo:ℝ) ≤ (orbitScale:ℝ)^3*Real.exp x-(e.expLo:ℝ)*u ∧
      (orbitScale:ℝ)^3*Real.exp x-(e.expLo:ℝ)*u ≤ (e.hi:ℝ) := by
  let F := orbitScale
  let T := (l+h)/2
  have hF : 0<F := by decide +kernel
  have hF' : (0:ℝ)<F := by exact_mod_cast hF
  have hT : l≤T ∧ T≤h := by unfold T; omega
  have habs {z : ℤ} (hL : l≤z) (hH : z≤h) : |z|≤32*orbitScale := by
    rw [abs_le]
    omega
  have hTl := hT.1
  have hTh := hT.2
  have ht' := expEnclosure_sound T (habs hTl hTh)
  have hl' := expEnclosure_sound l (habs le_rfl hlh)
  have hh' := expEnclosure_sound h (habs hlh le_rfl)
  let g := (expEnclosure T).lo
  let gt := (expEnclosure T).hi
  let lHi := (expEnclosure l).hi
  let uHi := (expEnclosure h).hi
  have hg : 0≤g := by
    unfold g expEnclosure
    split_ifs with h0
    · exact hF.le.trans (expPositive_sound T h0 ((abs_le.mp (habs hTl hTh)).2)).1
    · have H := expPositive_sound (-T) (by omega) (by have := (abs_le.mp (habs hTl hTh)).1; omega)
      have hd : (0:ℝ)<(expPositive (-T)).hi :=
        (mul_pos hF' (Real.exp_pos _)).trans_le H.2.2
      exact Int.ediv_nonneg (mul_nonneg hF.le hF.le) (by exact_mod_cast hd.le)
  let face (z w : ℤ) := F*w-(F+z-T)*(if 0≤F+z-T then g else gt)
  let res := max 0 (max (face l lHi) (face h uHi))
  let c := g*(cent+F*(F-T))
  let r := g*rad+27*(gt-g)*F^2
  refine ⟨⟨c-r,c+r+res*F,g⟩,?_,?_⟩
  · unfold orbitTangentOn
    simp only [not_lt_of_ge hlh,ite_false,T,checkedExp,habs hTl hTh,habs le_rfl hlh,habs hlh le_rfl,
      ite_true,Bind.bind,Except.bind,Pure.pure,Except.pure,expEnclosureFast_eq]
    change Except.ok _ = Except.ok _
    simp only [Except.ok.injEq]
    dsimp only [F,T,face,g,gt,lHi,uHi,c,r,res]
    congr 1 <;> ring
  · have hlR : (-26:ℝ)≤(l:ℝ)/(F:ℝ) := (le_div_iff₀ hF').mpr (by exact_mod_cast hl)
    have hhR : (h:ℝ)/(F:ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hh) hF'.le
    have hTR : (T:ℝ)∈Set.Icc (l:ℝ) (h:ℝ) :=
      ⟨by exact_mod_cast hTl,by exact_mod_cast hTh⟩
    have hh0 := tangent_row_semantics hF' hlR hhR hTR hx (Int.cast_nonneg hg)
      (by simpa only [mul_comm] using ht'.1) (by simpa only [mul_comm] using ht'.2)
      (by simpa only [mul_comm] using hl'.2) (by simpa only [mul_comm] using hh'.2) hd
    dsimp only [c,r,res,face]
    push_cast
    have hcl : (0:ℝ) ≤ (F:ℝ)+(l:ℝ)-(T:ℝ) ↔ (0:ℤ)≤F+l-T := by exact_mod_cast Iff.rfl
    have hch : (0:ℝ) ≤ (F:ℝ)+(h:ℝ)-(T:ℝ) ↔ (0:ℤ)≤F+h-T := by exact_mod_cast Iff.rfl
    simpa only [F,gt,lHi,uHi,hcl,hch] using hh0

end Response.SATSign
