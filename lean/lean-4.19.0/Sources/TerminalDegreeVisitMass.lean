module

public import TerminalDegreeActualInternalRoster
public import TerminalDegreeSingleWordEnvelope
public import TerminalDegreeContinuousCount
@[expose] public section

/-! Probability of exceeding the real visit counter. In the private
tape we pay one path per distinct selected entry. All paid paths
are shallow enough for the same cavity calibration, although their
off-path checks still use the full fuel. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset MeasureTheory Set JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival Catalog Visits PriorCompetition
open VisitUnique SeedAndAncestors PathLayout LayoutDegrees PreparedCalibration LongBin WitnessMass OffPathEnvelope
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} [Fintype R] {g : Graph} {os : List Offer} {L : ℕ}

set_option maxHeartbeats 1050000 in
theorem degree_actual_visit_budget
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (r : R) (focus : R→Finset (HostEdge g)) (fuel J H : ℕ) (hF : fuel≤L+1)
    (hJ : J+1≤L+1)
    (hReg : Regular (physicalCall (rootCall (os:=os) (L:=L) r (focus r))))
    {D : ℝ} (hD : 0<D) (hD' : (H:ℝ)≤2*D)
    (hBound : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤H)
    (hCal : ∀ (p : List (OfferType os)) (hp : p.length≤L+1), p.length≤J+1 →
      ∀ x : Address R g os L→ℝ, pathConditions x fuel (rootCall r (focus r)) 1 p →
      SiteCalibrated (singleLayout r p hp) focus D fuel) :
    let μ := Measure.pi (fun _ : Address R g os L=>clockMeasure)
    let c := rootCall r (focus r)
    (μ {z | (∀ o,z o∈Icc (0:ℝ) 1) ∧
      J<(canonicalVisits c fuel 1 z).1.countP degreeEntryBit}).toReal≤(scale D)^7/(J+1:ℝ) := by
  classical
  dsimp only
  let μ := Measure.pi (fun _ : Address R g os L=>clockMeasure)
  let c := rootCall (os:=os) (L:=L) r (focus r)
  let A := range (J+2)
  let P (d : ℕ) := (routes c d).filter (fun p=>∃ z : Address R g os L→ℝ,pathConditions z fuel c 1 p)
  let T := A.sigma P
  let B : Set (Address R g os L→ℝ) :=
    {z | (∀ o,z o∈Icc (0:ℝ) 1) ∧ J<(canonicalVisits c fuel 1 z).1.countP degreeEntryBit}
  have hP (i : T) : i.val.2.length=i.val.1 :=
    route_length _ _ _ (mem_filter.mp (mem_sigma.mp i.2).2).1
  have hDep (i : T) : i.val.2.length≤J+1 := by
    have hi := mem_range.mp (mem_sigma.mp i.2).1
    rw [hP i]
    omega
  let E (i : T) := degreePreparedPathEvent r focus fuel hF i.val.2 ((hDep i).trans hJ)
  have hHit (z : Address R g os L→ℝ) (hz : z∈B) :
      J+1≤(univ.filter (fun i : T=>z∈E i)).card := by
    have hN := canonicalVisits_nodup c fuel 1 z (by
      change fuel ≤ L + 1
      exact hF)
    obtain ⟨a,b,_,ha,hPaths⟩:=degree_many_entries_have_bounded_depth_routes c fuel J 1 z hN hz.2
    let f (i : T) := (ancestryAddresses c i.val.2).getLast?
    have hA : degreeTraceEntries a⊆(univ.filter (fun i : T=>z∈E i)).image f := by
      intro o ho
      let keep : Event (Address R g os L)→Option (Option (Address R g os L))
        | .enter a=>some (some a)
        | .read _=>none
      have ho' : o∈(a.filterMap keep).toFinset := by
        convert ho using 1
        unfold degreeTraceEntries
        congr 2
        exact Subsingleton.elim _ _
      obtain ⟨e,he,heq⟩:=List.mem_filterMap.mp (List.mem_toFinset.mp ho')
      cases e with
      | read x => cases heq
      | enter x =>
        have h0 : o=some x := (Option.some.inj heq).symm
        subst o
        obtain ⟨p,_,hp,hLast,hP'⟩:=hPaths x he
        have hMem : (⟨p.length,p⟩:(d : ℕ)×List (OfferType os))∈T :=
          mem_sigma.mpr ⟨mem_range.mpr (show p.length<J+2 by omega),
            mem_filter.mpr ⟨actual_route z fuel c 1 p hP',z,hP'⟩⟩
        let i : T := ⟨⟨p.length,p⟩,hMem⟩
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,
          degree_path_in_prepared_event r focus fuel hF p _ 1 z hz.1 hP'⟩,hLast⟩
    rw [←ha]
    exact (Finset.card_le_card hA).trans card_image_le
  have hMark := degree_continuous_count_markov μ (univ : Finset T) E
    (fun i _=>degree_prepared_path_event_measurable r focus fuel hF _ _) B (J+1) (by omega) hHit
  have hOne (i : T) : (μ (E i)).toReal≤(scale D)^3*coeff (2*timeBudget D) i.val.1 := by
    obtain ⟨hL,⟨z,hPath⟩⟩:=mem_filter.mp (mem_sigma.mp i.2).2
    have hL' : i.val.2∈routes c i.val.2.length := hP i ▸ hL
    have h := degree_prepared_path_mass r focus fuel hF i.val.2 ((hDep i).trans hJ) hL'
      hD (hCal _ _ (hDep i) z hPath)
    simpa only [hP i] using h
  have hUp : ∑ i : T,(μ (E i)).toReal≤(scale D)^7 := by
    apply (sum_le_sum (fun i _=>hOne i)).trans
    have hA : (∑ i : T,(scale D)^3*coeff (2*timeBudget D) i.val.1)=
        ∑ i∈T,(scale D)^3*coeff (2*timeBudget D) i.1 := by
      exact Finset.sum_attach T (fun i=>(scale D)^3*coeff (2*timeBudget D) i.1)
    have hh : (∑ i∈T,(scale D)^3*coeff (2*timeBudget D) i.1)=
        ∑ k∈A,∑ _∈P k,(scale D)^3*coeff (2*timeBudget D) k :=
      Finset.sum_sigma A P (fun i=>(scale D)^3*coeff (2*timeBudget D) i.1)
    exact le_of_eq (hA.trans hh) |>.trans (by
      rw [←one_mul ((scale D)^7)]
      apply degree_one_path_factorial_sum A hD (by positivity : 0≤(H:ℝ)) hD' (by norm_num : (0:ℝ)≤1)
      intro k hk
      have hh := (card_filter_le (routes c k) (fun p=>∃ z : Address R g os L→ℝ,pathConditions z fuel c 1 p)).trans
        (route_count hw c hReg H hBound k)
      have hReal : ((P k).card:ℝ)≤(2*(H:ℝ))^k := by exact_mod_cast hh
      have hN := coeff_nonneg (show 0≤2*timeBudget D by
        have hh := AnnealedBudget.timeBudget_nonneg hD
        positivity) k
      calc
        _=((P k).card:ℝ)*((scale D)^3*coeff (2*timeBudget D) k) := by simp [nsmul_eq_mul]
        _≤(2*(H:ℝ))^k*((scale D)^3*coeff (2*timeBudget D) k) :=
          mul_le_mul_of_nonneg_right hReal (mul_nonneg (pow_nonneg (scale_pos hD.le).le _) hN)
        _=1*(scale D)^3*coeff (4*(H:ℝ)*timeBudget D) k := by
          unfold coeff
          have hE : (4*(H:ℝ)*timeBudget D)=(2*(H:ℝ))*(2*timeBudget D) := by ring
          simp only [hE,mul_pow]
          ring
    )
  exact hMark.trans (by
    rw [Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_right hUp (by positivity))

#print axioms degree_actual_visit_budget
end
end JSP960.TerminalDegreeAdaptive
