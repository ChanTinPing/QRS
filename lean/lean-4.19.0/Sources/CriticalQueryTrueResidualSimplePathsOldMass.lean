module

public import CriticalQueryTrueResidualSimplePathsOldShortCount
@[expose] public section

/-! The probability of touching one prescribed old label, averaged
over the real root neighbor. A beginning already inside the old
label roster is charged separately in the abort union. -/
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset MeasureTheory Set JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival
open Catalog Visits PriorCompetition RareCover PathLayout LayoutDegrees SeedAndAncestors
open PreparedWitness PreparedCalibration LongBin WitnessMass OffPathEnvelope ScaffoldClosure
open scoped List ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer} {L : ℕ}

def p3ActualOldMarkEvent (c : Call Root g os L)
    (U : Finset ℕ) (fuel J w : ℕ) : Set (Address Root g os L→ℝ) :=
  {z | (∀ o,z o∈Icc (0:ℝ) 1) ∧
    ∃ d≤J, ∃ p∈degreeActualOldWordRoster c U fuel w d,pathConditions z fuel c 1 p}

set_option maxHeartbeats 1100000 in
theorem p3_actual_one_old_mark_budget
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (r : Root) (N K ell M fuel J : ℕ) {σ D : ℝ}
    (hC : ¬t4RootedBoundedSizeBad K σ N g) (hN : 0<(N:ℝ)) (hp : 0<t4CutP N)
    (hp1 : t4CutP N≤1) (hD : D=(N:ℝ)*(t4CutP N)^2) (hD1 : 1≤D)
    (hSmall : D^ell≤(N:ℝ)*t4CutP N) (hK : 4+ell≤K) (hEll : 1<ell)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (hM' : (M:ℝ)≤2*D) (hF : fuel≤L+1) (hJ : J≤L+1)
    (hg : ∀ e∈g.toFinset,e.1<N ∧ e.2<N)
    (hRange : ∀ T∈os,∀ x∈faceVerts T,x<N)
    (z x w : Fin N) (S : Finset (Fin N×Fin N)) (hS : (N:ℝ)^2*(t4CutP N)^3/2≤(S.card:ℝ))
    (focus : (Fin N×Fin N)→Root→Finset (HostEdge g))
    (hSeed : ∀ q∈S,edge z.val q.1.val∈g.toFinset ∧ edge q.1.val q.2.val∈g.toFinset ∧ edge x.val q.2.val∈g.toFinset)
    (hLabels : ∀ q∈S,([z.val,x.val,q.1.val,q.2.val] : List ℕ).Nodup)
    (hReg : ∀ q∈S,Regular (physicalCall (rootCall (os:=os) (L:=L) r (focus q r))))
    (hInside : ∀ q∈S,focusInside (rootCall (os:=os) (L:=L) r (focus q r))
      ({z.val,x.val,q.1.val,q.2.val}:Finset ℕ))
    (hAvoid : ∀ q∈S,∀ e∈(physicalCall (rootCall (os:=os) (L:=L) r (focus q r))).focus,
      ¬(e.1∈({z.val,x.val}:Finset ℕ) ∧ e.2∈({z.val,x.val}:Finset ℕ)))
    (hCal : ∀ x∈S,∀ (p : List (OfferType os)) (hp : p.length≤L+1),p.length≤J →
      ∀ z : Address Root g os L→ℝ, pathConditions z fuel (rootCall r (focus x r)) 1 p →
      SiteCalibrated (singleLayout r p hp) (focus x) D fuel) :
    let μ := Measure.pi (fun _ : Address Root g os L=>clockMeasure)
    (∑ q∈S,(μ (p3ActualOldMarkEvent (rootCall r (focus q r))
      {z.val,x.val,q.1.val,q.2.val} fuel J w.val)).toReal)/(S.card:ℝ) ≤
      (4+ell:ℝ)^(3*ell)*(N:ℝ)^σ*(2/((N:ℝ)*t4CutP N)+(D^ell)⁻¹)*(scale D)^7 := by
  classical
  dsimp only
  let μ := Measure.pi (fun _ : Address Root g os L=>clockMeasure)
  let cr (q : Fin N×Fin N) := rootCall (os:=os) (L:=L) r (focus q r)
  let U (q : Fin N×Fin N) : Finset ℕ := {z.val,x.val,q.1.val,q.2.val}
  let W (q : Fin N×Fin N) (d : ℕ) := degreeActualOldWordRoster (cr q) (U q) fuel w.val d
  let A := range (J+1)
  let Z : ℝ := (4+ell:ℝ)^(3*ell)*(N:ℝ)^σ
  let qT (d : ℕ) := (scale D)^3*coeff (2*timeBudget D) d
  let δ : ℝ := S.card
  have hD0 : 0<D := by linarith
  have hδ : 0<δ := (show 0<(N:ℝ)^2*(t4CutP N)^3/2 by positivity).trans_le hS
  have hReg' (q : Fin N×Fin N) (hq : q∈S) : Regular (physicalCall (cr q)) := hReg q hq
  have hU (q : Fin N×Fin N) (hq : q∈S) : focusInside (cr q) (U q) := hInside q hq
  have hDp : D/δ ≤ 2/((N:ℝ)*t4CutP N) := by
    have hnp : 0<(N:ℝ)*t4CutP N := mul_pos hN hp
    apply (div_le_div_iff₀ hδ hnp).mpr
    rw [hD]
    dsimp only [δ]
    have hh := mul_le_mul_of_nonneg_left hS (by norm_num : 0≤(2:ℝ))
    nlinarith only [hh]
  have hQL (d : ℕ) : 0≤qT d := by
    have hT := JSP960.BookSingleSurvival.AnnealedBudget.timeBudget_nonneg hD0
    exact mul_nonneg (pow_nonneg (scale_pos hD0.le).le _) (coeff_nonneg (by positivity) _)
  have hEvent (q : Fin N×Fin N) (hx : q∈S) :
      (μ (p3ActualOldMarkEvent (cr q) (U q) fuel J w.val)).toReal≤
        ∑ d∈A,((W q d).card:ℝ)*qT d := by
    let T := A.sigma (W q)
    have hLen (p : T) : p.val.2.length=p.val.1 :=
      route_length _ _ _ ((degree_old_word_roster_spec ..).mp (mem_sigma.mp p.2).2).1
    have hDep (p : T) : p.val.2.length≤J := by
      rw [hLen p]
      exact Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp p.2).1)
    let E (p : T) := degreePreparedPathEvent r (focus q) fuel hF p.val.2 ((hDep p).trans hJ)
    have hh := degree_measure_cover_real μ (univ : Finset T)
      (p3ActualOldMarkEvent (cr q) (U q) fuel J w.val) E (by
        intro z hz
        obtain ⟨hu,d,hd,p,hP,hCond⟩:=hz
        let j : T := ⟨⟨d,p⟩,mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hd),hP⟩⟩
        exact mem_iUnion.mpr ⟨⟨j,mem_univ j⟩,degree_path_in_prepared_event r (focus q) fuel hF p _ 1 z hu hCond⟩)
    apply hh.trans
    have hOne (p : T) : (μ (E p)).toReal≤qT p.val.1 := by
      obtain ⟨hRoute,z,_,hCond,_,_,_⟩:=(degree_old_word_roster_spec ..).mp (mem_sigma.mp p.2).2
      have hr : p.val.2∈routes (cr q) p.val.2.length := hLen p ▸ hRoute
      have hh' := degree_prepared_path_mass r (focus q) fuel hF p.val.2 ((hDep p).trans hJ) hr
        hD0 (hCal q hx _ _ (hDep p) z hCond)
      simpa only [hLen p] using hh'
    refine (sum_le_sum fun i _=>hOne i).trans ?_
    exact le_of_eq (calc
      _=∑ i∈T,qT i.1 := Finset.sum_attach T (fun i=>qT i.1)
      _=∑ d∈A,∑ _∈W q d,qT d := Finset.sum_sigma A (W q) (fun i=>qT i.1)
      _=_ := by simp only [sum_const,nsmul_eq_mul])
  have hShort (d : ℕ) (hd : d<ell) : (∑ q∈S,((W q d).card:ℝ))≤Z*D^(d+1) := by
    let T := S.sigma (fun q=>W q d)
    let f (j : (q : Fin N×Fin N)×List (OfferType os)) :=
      (j.1.1.val,j.1.2.val,j.2.map Subtype.val)
    have hf : Function.Injective f := by
      intro a b e
      obtain ⟨a,p⟩ := a
      obtain ⟨b,q⟩ := b
      have h1 : a.1.val=b.1.val := congrArg (fun t : ℕ×ℕ×List Offer=>t.1) e
      have h2 : a.2.val=b.2.val := congrArg (fun t : ℕ×ℕ×List Offer=>t.2.1) e
      have h3 : p=q := (List.map_injective_iff.mpr Subtype.val_injective) (congrArg (fun t : ℕ×ℕ×List Offer=>t.2.2) e)
      have h : a=b := Prod.ext (Fin.ext h1) (Fin.ext h2)
      subst b
      subst q
      rfl
    have hh := p3_old_short_labelled_word_count z x w hD0.le (T.image f) (g:=g) (s:=d) (σ:=σ) (by
      intro k hk
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hk
      obtain ⟨hq,hMem⟩:=mem_sigma.mp hj
      obtain ⟨hRoute,hP⟩:=(degree_old_word_roster_spec ..).mp hMem
      have hL := route_length _ _ _ hRoute
      exact hL ▸ p3_actual_old_short_word_chart hC hN hp hp1 hD hD1 (cr j.1) (hReg' j.1 hq)
        z x j.1.1 j.1.2 w (hLabels _ hq) (hSeed _ hq) (hU _ hq) (hAvoid _ hq)
        (fun T h=>hw T (List.mem_toFinset.mpr h)) hRange fuel _ (by omega) hP)
    rw [Finset.card_image_of_injective T hf] at hh
    have hT : (T.card:ℝ)=∑ q∈S,((W q d).card:ℝ) := by simp [T,card_sigma,Nat.cast_sum]
    rw [hT] at hh
    have hP : ((d+4:ℕ):ℝ)^(2*d)≤(4+ell:ℝ)^(3*ell) := by
      have hR : ((d+4:ℕ):ℝ)≤4+ell := by exact_mod_cast (by omega : d+4≤4+ell)
      have hr : (1:ℝ)≤4+ell := by
        have he : 0≤(ell:ℝ) := by positivity
        linarith
      exact (pow_le_pow_left₀ (by positivity) hR _).trans (pow_le_pow_right₀ hr (by omega))
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (by positivity)) (by positivity))
  have hLong (d : ℕ) (hd : ell≤d) :
      ((∑ q∈S,((W q d).card:ℝ))/δ)≤Z*(4*D)^(d-ell) := by
    apply (div_le_iff₀ hδ).mpr
    have hB (q) (hx : q∈S) : ((W q d).card:ℝ)≤Z*(4*D)^(d-ell) := by
      have h := degree_actual_old_long_depth_count hw N K ell fuel d M hEll hd hK hN hp hp1 hD hD1 hSmall
        hC hM (cr q) (U q) (hReg' q hx) (hU q hx) hg hRange w
      have hE : (2*(M:ℝ))^(d-ell)≤(4*D)^(d-ell) := pow_le_pow_left₀ (by positivity) (by linarith) _
      refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE (by positivity)) (by positivity)).trans_eq ?_)
      dsimp only [Z]
      ring
    simpa only [sum_const,nsmul_eq_mul,←show δ=(S.card:ℝ) from rfl,mul_comm δ] using sum_le_sum hB
  let F (d : ℕ) := (∑ x∈S,((W x d).card:ℝ))/δ*qT d
  have hP : ∀ k∈A,F k≤Z*(2/((N:ℝ)*t4CutP N)+(D^ell)⁻¹)*(scale D)^3*coeff (4*(2*D)*timeBudget D) k := by
    intro k hk
    have hCoeff : (4*D)^k*qT k=(scale D)^3*coeff (4*(2*D)*timeBudget D) k := by
      unfold qT coeff
      have hEq : 4*(2*D)*timeBudget D=(4*D)*(2*timeBudget D) := by ring
      simp only [hEq,mul_pow]
      ring
    have hA : 0≤Z := by positivity
    have hQ := hQL k
    have hN := mul_nonneg (pow_nonneg (by positivity : 0≤4*D) k) hQ
    have hh : F k≤Z*(2/((N:ℝ)*t4CutP N)+(D^ell)⁻¹)*((4*D)^k*qT k) := by
      by_cases hk : k<ell
      · have hc : D^k≤(4*D)^k := pow_le_pow_left₀ hD0.le (by linarith) _
        unfold F
        calc
          _≤(Z*D^(k+1)/δ)*qT k :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hShort k hk) hδ.le) hQ
          _=Z*D^k*(D/δ)*qT k := by rw [pow_succ]; ring
          _≤Z*(4*D)^k*(2/((N:ℝ)*t4CutP N))*qT k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hc hA) hDp (by positivity) (by positivity)) hQ
          _=Z*(2/((N:ℝ)*t4CutP N))*((4*D)^k*qT k) := by ring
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
          _≤Z*(4*D)^(k-ell)*qT k := mul_le_mul_of_nonneg_right (hLong k hkl) hQ
          _≤Z*((4*D)^k*(D^ell)⁻¹)*qT k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWide hA) hQ
          _=Z*(D^ell)⁻¹*((4*D)^k*qT k) := by ring
          _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (by positivity)) hA) hN
    rw [hCoeff] at hh
    simpa only [mul_assoc] using hh
  have hFsum := degree_one_path_factorial_sum A hD0 (by positivity : 0≤2*D) (le_refl _)
    (show 0≤Z*(2/((N:ℝ)*t4CutP N)+(D^ell)⁻¹) by positivity) F hP
  refine (div_le_div_of_nonneg_right (sum_le_sum hEvent) hδ.le).trans ?_
  refine le_trans ?_ hFsum
  rw [sum_comm,Finset.sum_div]
  apply sum_le_sum
  intro k hk
  unfold F
  rw [←sum_mul]
  apply le_of_eq
  ring

#print axioms p3_actual_one_old_mark_budget
end
end JSP960.TerminalDegreeAdaptive.ManySpines

