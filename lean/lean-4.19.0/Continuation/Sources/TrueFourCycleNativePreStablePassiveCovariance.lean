module

public import TrueFourCycleNativePreStablePassiveProduct
@[expose] public section

/-! The physical long-cone active/passive covariance, before common-depth
private lifetime stabilization. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

set_option maxHeartbeats 13000000 in
theorem actual_pre_stable_passive_cone_covariance_le_factorial [Fintype Root]
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hBan : ∀ U∈os,U∈ban↔∃ j,(τ j).val=U)
    (hL : 2≤L)
    (clos : HostEdge g) (hClos : clos.val=conePathClosure xs)
    (l r a : Call Root g os B) (hF : (physicalCall l).focus={coneSpoke v xs 0})
    (hG : (physicalCall r).focus={coneSpoke v xs (Fin.last L)})
    (hP : l.parent=none) (hQ : r.parent=none)
    (hl : supportedFocus l) (hr : supportedFocus r)
    (hA : (physicalCall a).focus={clos.val}) (hAP : a.parent=none) (ha : supportedFocus a)
    (q d : ℕ) (hd : 2*d≤L) (hDQ : d≤q) (t s u : ℝ) :
    let I := EffectiveScopedBase g os B ban
    let ν : Measure (I→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let f := nativeEffectivePathRead ban q l t
    let g := nativeEffectivePathRead ban q r s
    let h := nativeEffectivePathRead ban q a u
    |(∫ x,f x*(g x*h x) ∂ν)-(∫ x,f x ∂ν)*(∫ x,g x*h x ∂ν)|≤4/(d.factorial:ℝ) := by
  classical
  intro I ν f g h
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  let ys := reverseConeLabels xs
  let σ (j : Fin L) := τ j.rev
  let A := nativeLeftConePrefixKeys ban l τ d
  let C := nativeLeftConePrefixKeys ban r σ d
  let f' (x : I→ℝ) := f (clippedNativePrefixTape A x)
  let g' (x : I→ℝ) := g (clippedNativePrefixTape C x)
  have hSep : Disjoint A C := true_routed_opposite_prefix_sets_disjoint hinit ban v xs hV τ hτ l r
    hF hG hP hQ hl hr d hd
  let D : Set I := nativeClosureBankKeys (os:=os) (B:=B) ban clos
  have hSepD : Disjoint A D := native_left_prefix_keys_disjoint_closure hinit ban v xs hV hL τ hτ
    l hF hP hl clos hClos d (by omega)
  have hSepCD : Disjoint A (C∪D) := Set.disjoint_union_right.mpr ⟨hSep,hSepD⟩
  have hBound := bound_native_covariance_with_clipped_passive clockMeasure A C D hSepCD f g h
    (native_effective_path_read_measurable ban q l t)
    (native_effective_path_read_measurable ban q r s)
    (native_effective_path_read_measurable ban q a u)
    (native_effective_path_read_unit ban q l t)
    (native_effective_path_read_unit ban q r s)
    (native_effective_path_read_unit ban q a u)
    (native_passive_unchanged_by_clip_covering_closure hinit ban v xs hV hL τ hτ hBan
      clos hClos a hA hAP ha q u (C∪D) Set.subset_union_right)
  have hDL : d≤L := by omega
  have hMf : (ν {x | f x≠f' x})≤(d.factorial:ℝ≥0∞)⁻¹ :=
    measure_diff_native_read_clipped_le hinit ban v xs hV τ hτ hBan l hF hP hl q d hDL hDQ t
  have hσ (j : Fin L) : faceVerts (σ j).val={v,ys j.castSucc,ys j.succ} := by
    rw [show σ j=τ j.rev from rfl,hτ]
    ext z
    simp [ys,Fin.rev_castSucc,Fin.rev_succ,or_comm,or_left_comm]
  have hBan' (U : Offer) (hU : U∈os) : U∈ban↔∃ j,(σ j).val=U := by
    rw [hBan U hU]
    exact ⟨fun ⟨j,hj⟩=>⟨j.rev,by simpa [σ] using hj⟩,fun ⟨j,hj⟩=>⟨j.rev,hj⟩⟩
  have hF' : (physicalCall r).focus={coneSpoke v ys 0} := by simpa [ys,coneSpoke] using hG
  have hMg : (ν {x | g x≠g' x})≤(d.factorial:ℝ≥0∞)⁻¹ :=
    measure_diff_native_read_clipped_le hinit ban v ys (fun i=>hV i.rev) σ hσ hBan'
      r hF' hQ hr q d hDL hDQ s
  have hInf : (d.factorial:ℝ≥0∞)⁻¹≠⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have hReal (S : Set (I→ℝ)) (hS : ν S≤(d.factorial:ℝ≥0∞)⁻¹) :
      (ν S).toReal≤1/(d.factorial:ℝ) := by
    simpa [one_div] using ENNReal.toReal_mono hInf hS
  have h₁ := hReal _ hMf
  have h₂ := hReal _ hMg
  exact hBound.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))


end
end JSP960.TrueFourCycle
