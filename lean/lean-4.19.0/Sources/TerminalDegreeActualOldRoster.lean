module

public import TerminalDegreeCleanOldWitness
public import TerminalDegreeActualInternalRoster
public import TerminalDegreeSingleWordEnvelope
@[expose] public section

/-! The genuine old-label event uses a deterministic roster of clean,
actually feasible ancestral words. Its long bound freezes the actual
start focus for the last ell letters and does not pay for its entire
previous neighborhood. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset MeasureTheory Set JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival
open Catalog Visits PriorCompetition RareCover PathLayout LayoutDegrees SeedAndAncestors
open PreparedWitness PreparedCalibration LongBin WitnessMass OffPathEnvelope ScaffoldClosure
open scoped List ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}

def DegreeRingOldPath (c : Call R g os L) (U : Finset ℕ) (fuel w : ℕ)
    (p : List (OfferType os)) : Prop :=
  ∃ (get : Address R g os L→ℝ) (born : Address R g os L→ℕ),
    pathConditions get fuel c 1 p ∧ (∀ o∈ancestryAddresses c p,BornOver o (born o)) ∧
    degreeFreshAlong U ((ancestryAddresses c p).map born) ∧
    ((ancestryAddresses c p).map born).getLast?=some w

def degreeActualOldWordRoster (c : Call R g os L) (U : Finset ℕ) (fuel w d : ℕ) :
    Finset (List (OfferType os)) := by
  classical
  exact (routes c d).filter (DegreeRingOldPath c U fuel w)

theorem degree_old_word_roster_spec (c : Call R g os L) (U : Finset ℕ) (fuel w d : ℕ)
    (p : List (OfferType os)) : p∈degreeActualOldWordRoster c U fuel w d ↔
      p∈routes c d ∧ DegreeRingOldPath c U fuel w p := by
  classical
  exact mem_filter

theorem degree_role_plan_card (k m : ℕ) : Fintype.card (DegreeRolePlan k m)=k^(3*m) := by
  unfold DegreeRolePlan
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
  rw [pow_mul]
  congr 1
  ring

theorem degree_actual_old_long_depth_count
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (n K ell fuel d H : ℕ) {σ D : ℝ} (hL : 1<ell) (hdl : ell≤d) (hk : 4+ell≤K)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D) (hSmall : D^ell≤(n:ℝ)*t4CutP n)
    (hCut : ¬t4RootedBoundedSizeBad K σ n g)
    (hCap : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤H)
    (c : Call R g os L) (U : Finset ℕ) (hR : Regular (physicalCall c)) (hU : focusInside c U)
    (hg : ∀ e∈g.toFinset,e.1<n ∧ e.2<n)
    (hRange : ∀ T∈os,∀ x∈faceVerts T,x<n)
    (w : Fin n) :
    ((degreeActualOldWordRoster c U fuel w.val d).card:ℝ)≤
      (2*(H:ℝ))^(d-ell)*(4+ell:ℝ)^(3*ell)*(n:ℝ)^σ := by
  classical
  let a := d-ell
  let s := ell-1
  have hse : s+1=ell := by omega
  let hi := fun T h=>hw T (List.mem_toFinset.mpr h)
  let W := degreeActualOldWordRoster c U fuel w.val d
  let S (q : List (OfferType os)) := (routes (follow c q) ell).filter
    (fun b=>DegreeRingOldPath c U fuel w.val (q++b))
  have hCover : W⊆(routes c a).biUnion (fun q=>(S q).image (fun b=>q++b)) := by
    intro z hz
    obtain ⟨hzR,hPath⟩:=(degree_old_word_roster_spec ..).mp hz
    have hLen := route_length _ _ _ hzR
    have hA : (z.take a).length=a := by
      rw [List.length_take,hLen,min_eq_left (by omega)]
    have hB : (z.drop a).length=ell := by
      rw [List.length_drop,hLen]
      dsimp [a]
      omega
    have hh := (degree_append_route_iff c (z.take a) (z.drop a)).mp
      (by simpa only [List.take_append_drop,hA,hB,show a+ell=d by omega] using hzR)
    refine Finset.mem_biUnion.mpr ⟨z.take a,(by simpa only [hA] using hh.1),mem_image.mpr
      ⟨z.drop a,mem_filter.mpr ⟨(by simpa only [hB] using hh.2),?_⟩,List.take_append_drop ..⟩⟩
    simpa only [List.take_append_drop] using hPath
  have hCount (q : List (OfferType os)) (hq : q∈routes c a) :
      ((S q).card:ℝ)≤(4+ell:ℝ)^(3*ell)*(n:ℝ)^σ := by
    let F := degreeFocusVertices (follow c q)
    have hQ := degree_regular_on_route hi c hR a q hq
    have hFC : F.card≤4 := degree_focus_vertices_at_most_four _ hQ
    have hB : F.card+s+1≤K := by omega
    have h' := degree_actual_frozen_suffix_at_cut (L:=s) hCut hn hp hp1 hD hD1
      (by rwa [hse]) (by omega) hi c q U hU hR w (S q) hB
      (degree_focus_vertices_live_bounded _ n hg) hRange (by
        intro b hb
        obtain ⟨hbR,z,born,hPath,hBorn,hFresh,hLast⟩:=mem_filter.mp hb
        have hbL : b.length=s+1 := (route_length _ _ _ hbR).trans hse.symm
        have hBN : ((ancestryAddresses (follow c q) b).map born).getLast?≠none := by
          intro he
          have h0 := congrArg List.length (List.getLast?_eq_none_iff.mp he)
          simp only [List.length_map,ancestry_length,hbL,List.length_nil] at h0
          omega
        rw [degree_ancestry_append,List.map_append,List.getLast?_append] at hLast
        cases hh : ((ancestryAddresses (follow c q) b).map born).getLast? with
        | none => exact (hBN hh).elim
        | some v => exact ⟨hbL,z,fuel,1,born,hPath,hBorn,hFresh,by simpa [hh] using hLast⟩)
    rw [degree_role_plan_card,Nat.cast_pow,show F.card+s+1=F.card+ell by omega,hse] at h'
    apply h'.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.add_le_add_right hFC ell
  have hRoutes := route_count hw c hR H hCap a
  calc
    _≤(((routes c a).biUnion (fun q=>(S q).image (fun b=>q++b))).card:ℝ) := by
      exact_mod_cast Finset.card_le_card hCover
    _≤∑ q∈routes c a,(((S q).image (fun b=>q++b)).card:ℝ) := by
      rw [←Nat.cast_sum]
      exact_mod_cast card_biUnion_le
    _≤∑ _∈routes c a,(4+ell:ℝ)^(3*ell)*(n:ℝ)^σ := sum_le_sum fun q hq=>
      (by exact_mod_cast card_image_le : (((S q).image (fun b=>q++b)).card:ℝ)≤(S q).card).trans (hCount q hq)
    _≤_ := by
      rw [sum_const,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hRoutes) (by positivity)

#print axioms degree_actual_old_long_depth_count
end
end JSP960.TerminalDegreeAdaptive
