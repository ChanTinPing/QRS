module

public import TerminalDegreeActualOldRoster
public import TerminalDegreeShortForkWordCount
@[expose] public section

/-! The probability of touching one prescribed old label, averaged
over the real root neighbor. A beginning already inside the old
label roster is charged separately in the abort union. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset MeasureTheory Set JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival
open Catalog Visits PriorCompetition RareCover PathLayout LayoutDegrees SeedAndAncestors
open PreparedWitness PreparedCalibration LongBin WitnessMass OffPathEnvelope ScaffoldClosure
open scoped List ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {L : ℕ}

def degreeActualOldMarkEvent (c : Call Unit g os L)
    (U : Finset ℕ) (fuel J w : ℕ) : Set (Address Unit g os L→ℝ) :=
  {z | (∀ o,z o∈Icc (0:ℝ) 1) ∧
    ∃ d≤J, ∃ p∈degreeActualOldWordRoster c U fuel w d,pathConditions z fuel c 1 p}

set_option maxHeartbeats 1100000 in
theorem degree_actual_one_old_mark_budget
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (N K ell M fuel J : ℕ) {σ D : ℝ}
    (hC : ¬t4RootedBoundedSizeBad K σ N g) (hN : 0<(N:ℝ)) (hp : 0<t4CutP N)
    (hp1 : t4CutP N≤1) (hD : D=(N:ℝ)*(t4CutP N)^2) (hD1 : 1≤D)
    (hSmall : D^ell≤(N:ℝ)*t4CutP N) (hK : 4+ell≤K) (hEll : 1<ell)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (hM' : (M:ℝ)≤2*D) (hF : fuel≤L+1) (hJ : J≤L+1)
    (hg : ∀ e∈g.toFinset,e.1<N ∧ e.2<N)
    (hRange : ∀ T∈os,∀ x∈faceVerts T,x<N)
    (u w : Fin N) (S : Finset (Fin N)) (hS : S.Nonempty)
    (focus : Fin N→Unit→Finset (HostEdge g))
    (hSeed : ∀ x∈S,x≠u ∧ edge u.val x.val∈g.toFinset ∧
      (physicalCall (rootCall (os:=os) (L:=L) () (focus x ()))).focus={edge u.val x.val})
    (hCal : ∀ x∈S,∀ (p : List (OfferType os)) (hp : p.length≤L+1),p.length≤J →
      ∀ z : Address Unit g os L→ℝ, pathConditions z fuel (rootCall () (focus x ())) 1 p →
      SiteCalibrated (singleLayout () p hp) (focus x) D fuel) :
    let μ := Measure.pi (fun _ : Address Unit g os L=>clockMeasure)
    (∑ x∈S,(μ (degreeActualOldMarkEvent (rootCall () (focus x ()))
      {u.val,x.val} fuel J w.val)).toReal)/(S.card:ℝ) ≤
      (4+ell:ℝ)^(3*ell)*(N:ℝ)^σ*((S.card:ℝ)⁻¹+(D^ell)⁻¹)*(scale D)^7 := by
  classical
  dsimp only
  let μ := Measure.pi (fun _ : Address Unit g os L=>clockMeasure)
  let cr (x : Fin N) := rootCall (os:=os) (L:=L) () (focus x ())
  let U (x : Fin N) : Finset ℕ := {u.val,x.val}
  let W (x : Fin N) (d : ℕ) := degreeActualOldWordRoster (cr x) (U x) fuel w.val d
  let A := range (J+1)
  let Z : ℝ := (4+ell:ℝ)^(3*ell)*(N:ℝ)^σ
  let q (d : ℕ) := (scale D)^3*coeff (2*timeBudget D) d
  let δ : ℝ := S.card
  have hD0 : 0<D := by linarith
  have hδ : 0<δ := by dsimp only [δ]; exact_mod_cast card_pos.mpr hS
  have hReg (x) (hx : x∈S) : Regular (physicalCall (cr x)) := Or.inl ⟨rfl,by simp [cr,(hSeed x hx).2.2]⟩
  have hU (x) (hx : x∈S) : focusInside (cr x) (U x) := by
    intro e he
    change e∈(physicalCall (rootCall (os:=os) (L:=L) () (focus x ()))).focus at he
    rw [(hSeed x hx).2.2] at he
    obtain rfl:=mem_singleton.mp he
    rcases le_total u.val x.val with h|h
    · simp [U,edge_of_le h]
    · simp [U,edge_comm u.val x.val,edge_of_le h]
  have hQL (d : ℕ) : 0≤q d := by
    have hT := JSP960.BookSingleSurvival.AnnealedBudget.timeBudget_nonneg hD0
    exact mul_nonneg (pow_nonneg (scale_pos hD0.le).le _) (coeff_nonneg (by positivity) _)
  have hEvent (x : Fin N) (hx : x∈S) :
      (μ (degreeActualOldMarkEvent (cr x) (U x) fuel J w.val)).toReal≤
        ∑ d∈A,((W x d).card:ℝ)*q d := by
    let T := A.sigma (W x)
    have hLen (p : T) : p.val.2.length=p.val.1 :=
      route_length _ _ _ ((degree_old_word_roster_spec ..).mp (mem_sigma.mp p.2).2).1
    have hDep (p : T) : p.val.2.length≤J := by
      rw [hLen p]
      exact Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp p.2).1)
    let E (p : T) := degreePreparedPathEvent () (focus x) fuel hF p.val.2 ((hDep p).trans hJ)
    have hh := degree_measure_cover_real μ (univ : Finset T)
      (degreeActualOldMarkEvent (cr x) (U x) fuel J w.val) E (by
        intro z hz
        obtain ⟨hu,d,hd,p,hP,hCond⟩:=hz
        let j : T := ⟨⟨d,p⟩,mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hd),hP⟩⟩
        exact mem_iUnion.mpr ⟨⟨j,mem_univ j⟩,degree_path_in_prepared_event () (focus x) fuel hF p _ 1 z hu hCond⟩)
    apply hh.trans
    have hOne (p : T) : (μ (E p)).toReal≤q p.val.1 := by
      obtain ⟨hRoute,z,_,hCond,_,_,_⟩:=(degree_old_word_roster_spec ..).mp (mem_sigma.mp p.2).2
      have hr : p.val.2∈routes (cr x) p.val.2.length := hLen p ▸ hRoute
      have hh' := degree_prepared_path_mass () (focus x) fuel hF p.val.2 ((hDep p).trans hJ) hr
        hD0 (hCal x hx _ _ (hDep p) z hCond)
      simpa only [hLen p] using hh'
    refine (sum_le_sum fun i _=>hOne i).trans ?_
    exact le_of_eq (calc
      _=∑ i∈T,q i.1 := Finset.sum_attach T (fun i=>q i.1)
      _=∑ d∈A,∑ _∈W x d,q d := Finset.sum_sigma A (W x) (fun i=>q i.1)
      _=_ := by simp only [sum_const,nsmul_eq_mul])
  have hShort (d : ℕ) (hd : d<ell) : (∑ x∈S,((W x d).card:ℝ))≤Z*D^d := by
    by_cases h0 : d=0
    · have hW (x) : W x d=∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro p hp'
        obtain ⟨hr,z,born,hp',hb,hf,hl⟩:=(degree_old_word_roster_spec ..).mp hp'
        have hp0 : p=[] := List.length_eq_zero_iff.mp ((route_length _ _ _ hr).trans h0)
        simp [hp0,ancestryAddresses] at hl
      simp only [hW,Finset.card_empty,Nat.cast_zero,sum_const_zero]
      positivity
    let m := d-1
    have hm : d=m+1 := by omega
    let E := S.sigma (fun x=>W x d)
    let f (j : (x : Fin N)×List (OfferType os)) : Fin N×List (OfferType os) := (j.1,j.2)
    have hh := degree_actual_short_words_at_cut hC (by omega : m+3≤K) hN hp hp1 hD hD1
      (fun T h=>hw T (List.mem_toFinset.mpr h)) u w cr hRange (E.image f) (by
        intro v hv
        obtain ⟨j,hj,rfl⟩:=mem_image.mp hv
        obtain ⟨hs,hw'⟩:=mem_sigma.mp hj
        obtain ⟨hr,z,born,hpath,hBorn,hFresh,hLast⟩:=(degree_old_word_roster_spec ..).mp hw'
        exact ⟨(hSeed j.1 hs).1,(hSeed j.1 hs).2.1,hReg j.1 hs,hU j.1 hs,(route_length _ _ _ hr).trans hm,
          z,fuel,1,born,hpath,hBorn,hFresh,hLast⟩)
    have hf : Function.Injective f := by
      intro j k h
      cases j; cases k
      simpa [f] using h
    rw [Finset.card_image_of_injective E hf,degree_role_plan_card,Nat.cast_pow,←hm] at hh
    have hE : (E.card:ℝ)=∑ x∈S,((W x d).card:ℝ) := by simp [E,card_sigma,Nat.cast_sum]
    rw [hE] at hh
    apply hh.trans
    have hM₀ : (m+3:ℝ)≤4+ell := by exact_mod_cast (show m+3≤4+ell by omega)
    have hPow := (pow_le_pow_left₀ (by positivity) hM₀ (3*d)).trans
      (pow_le_pow_right₀ (by linarith [show 0≤(ell:ℝ) by positivity] : (1:ℝ)≤4+ell) (by omega : 3*d≤3*ell))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hPow)
      (by positivity)) (by positivity)
  have hLong (d : ℕ) (hd : ell≤d) :
      ((∑ x∈S,((W x d).card:ℝ))/δ)≤Z*(4*D)^(d-ell) := by
    apply (div_le_iff₀ hδ).mpr
    have hB (x) (hx : x∈S) : ((W x d).card:ℝ)≤Z*(4*D)^(d-ell) := by
      have h := degree_actual_old_long_depth_count hw N K ell fuel d M hEll hd hK hN hp hp1 hD hD1 hSmall
        hC hM (cr x) (U x) (hReg x hx) (hU x hx) hg hRange w
      have hE : (2*(M:ℝ))^(d-ell)≤(4*D)^(d-ell) := pow_le_pow_left₀ (by positivity) (by linarith) _
      refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE (by positivity)) (by positivity)).trans_eq ?_)
      dsimp only [Z]
      ring
    simpa only [sum_const,nsmul_eq_mul,←show δ=(S.card:ℝ) from rfl,mul_comm δ] using sum_le_sum hB
  let F (d : ℕ) := (∑ x∈S,((W x d).card:ℝ))/δ*q d
  have hP : ∀ k∈A,F k≤Z*(δ⁻¹+(D^ell)⁻¹)*(scale D)^3*coeff (4*(2*D)*timeBudget D) k := by
    intro k hk
    have hCoeff : (4*D)^k*q k=(scale D)^3*coeff (4*(2*D)*timeBudget D) k := by
      unfold q coeff
      have hEq : 4*(2*D)*timeBudget D=(4*D)*(2*timeBudget D) := by ring
      simp only [hEq,mul_pow]
      ring
    have hA : 0≤Z := by positivity
    have hQ := hQL k
    have hN := mul_nonneg (pow_nonneg (by positivity : 0≤4*D) k) hQ
    have hh : F k≤Z*(δ⁻¹+(D^ell)⁻¹)*((4*D)^k*q k) := by
      by_cases hk : k<ell
      · have hc : D^k≤(4*D)^k := pow_le_pow_left₀ hD0.le (by linarith) _
        unfold F
        rw [div_eq_mul_inv]
        have h := (hShort k hk).trans (mul_le_mul_of_nonneg_left hc hA)
        calc
          _≤Z*(4*D)^k*δ⁻¹*q k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) hQ
          _=Z*δ⁻¹*((4*D)^k*q k) := by ring
          _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (by positivity)) hA) hN
      · have hkl := Nat.le_of_not_gt hk
        have hWide : (4*D)^(k-ell)≤(4*D)^k*(D^ell)⁻¹ := by
          rw [←div_eq_mul_inv]
          apply (le_div_iff₀ (by positivity : 0<D^ell)).mpr
          calc
            _≤(4*D)^(k-ell)*(4*D)^ell := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hD0.le (by linarith) _) (by positivity)
            _=_ := by rw [←pow_add,Nat.sub_add_cancel hkl]
        calc
          _≤Z*(4*D)^(k-ell)*q k := mul_le_mul_of_nonneg_right (hLong k hkl) hQ
          _≤Z*((4*D)^k*(D^ell)⁻¹)*q k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWide hA) hQ
          _=Z*(D^ell)⁻¹*((4*D)^k*q k) := by ring
          _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (by positivity)) hA) hN
    rw [hCoeff] at hh
    simpa only [mul_assoc] using hh
  have hFsum := degree_one_path_factorial_sum A hD0 (by positivity : 0≤2*D) (le_refl _)
    (show 0≤Z*(δ⁻¹+(D^ell)⁻¹) by positivity) F hP
  refine (div_le_div_of_nonneg_right (sum_le_sum hEvent) hδ.le).trans ?_
  refine le_trans ?_ hFsum
  rw [sum_comm,Finset.sum_div]
  apply sum_le_sum
  intro k hk
  unfold F
  rw [←sum_mul]
  apply le_of_eq
  ring

#print axioms degree_actual_one_old_mark_budget
end
end JSP960.TerminalDegreeAdaptive
