module

public import TrueFourCycleNativeTerminalHighTransport
public import BookPrivateCavityIntegerBanned
@[expose] public section

/-! The fixed-size ban used by four-query overflow is paid on the
same accepted integer cut as the genuine low branch. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Filter MeasureTheory Set
open scoped Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem eventually_native_terminal_banned_private {a : ℝ} (ha : 0<a)
    (haε : a≤2*(1/10000000000:ℝ)) (J : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (g : Graph) (os : List Offer) (B k : ℕ),
      let x := (N:ℝ)
      let H := actualCut (1/10000000000:ℝ) N
      let m₀ := (N.choose 2:ℝ)
      let D := wheelCutDensity N m₀ H
      (∀ t∈os,Eligible g t) →
      (∀ t,Eligible g t → t∈os.toFinset) →
      (∀ e∈g.toFinset,e.1<e.2) → (∀ e∈g.toFinset,e.2<N) →
      (∀ e∈g.toFinset,|((edgeHitChoices os.toFinset e).card:ℝ)-D|≤x^(-a)*D) →
      wheelGuard N H (2^(33+1)-3) m₀ (x^(-a/4)) H g →
      8*Real.exp 1*D≤k → k≤B →
      BannedPrivateUpper g os B k D (3*x^(-a/4)) J := by
  have hv : 0<a/4 := by positivity
  have hGrowing := ((tendsto_rpow_atTop hv).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop)).eventually_ge_atTop (J:ℝ)
  filter_upwards [eventually_sharedIntegerCut_banned_singleton ha haε,
    eventually_sharedIntegerCut_banned_pair ha haε,hGrowing] with N hS hP hJ
  intro g os B k x H m₀ D hinit hPool hCanon hBound hRows hWheel hk hkB
  intro ban hb
  dsimp only
  let S := trimOffers os ban
  have hSub : S.toFinset⊆os.toFinset := fun _ he =>
    List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp he))
  have hwF (t : Offer) (ht : t∈os.toFinset) := hinit t (List.mem_toFinset.mp ht)
  have hwS (t : Offer) (ht : t∈S.toFinset) := hwF t (hSub ht)
  have hBan : os.toFinset\S.toFinset⊆ban := by
    intro t ht
    obtain ⟨hO,hN⟩ := Finset.mem_sdiff.mp ht
    by_contra hn
    exact hN (List.mem_toFinset.mpr ((mem_trim_iff _ _ _).mpr ⟨List.mem_toFinset.mp hO,hn⟩))
  have hJ' (e : CutEdge g) : ((incidence (os.toFinset\S.toFinset) e.val).card:ℝ)≤J := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _ hBan)).trans (hb e.val e.property)
  have hDepth : k=0 ∨ 0+(k-1)≤B := Or.inr (by omega)
  constructor
  · intro e
    let c := rootCall (os:=S) (L:=B) () {e}
    change (callMass c k 1).toReal ≤_
    apply (hS g os S hwF hwS hSub hPool hCanon hBound hRows hWheel e J (by positivity)
      hJ hJ' Unit B k hk c e rfl rfl hDepth 1 (by simp)).2
  · intro e f hNe T hT he hf v hv
    let c := rootCall (os:=S) (L:=B) () {e,f}
    change (callMass c k v).toReal ≤_
    apply (hP g os S hwF hwS hSub hPool hCanon hBound hRows hWheel e J (by positivity)
      hJ hJ' Unit B k hk c e f hNe rfl rfl hDepth T hT he hf v hv).2

end
end JSP960.TrueFourCycle

