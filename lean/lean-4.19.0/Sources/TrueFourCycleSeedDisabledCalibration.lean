module

public import TrueFourCycleNativeTerminalBanned
public import TrueFourCycleNativeTerminalEndpoint
public import TrueFourCycleTriangleSeed
public import TrueFourCycleActualSixModerateCommon
@[expose] public section

/-! Suppressing the planted seed face adds at most one ban per true
resource row, even while the witness imposes a further adaptive ban.
The underlying calibrated law uses the full live catalogue, not an
incorrect full-pool hypothesis on the trimmed one. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookPrivateCavity Filter
open scoped Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem trimOffers_twice (os : List Offer) (ban extra : Finset Offer) :
    trimOffers (trimOffers os ban) extra = trimOffers os (ban ∪ extra) := by
  unfold trimOffers
  rw [List.filter_filter]
  congr 1
  funext t
  by_cases h₀ : t∈ban <;> by_cases h₁ : t∈extra <;> simp [h₀,h₁]

theorem banned_private_disable_seed_face {g : Graph} {os : List Offer} {B D J : ℕ} {d eta : ℝ}
    (h : BannedPrivateUpper g os B D d eta (J+1)) (T : Offer) :
    BannedPrivateUpper g (trimOffers os {T}) B D d eta J := by
  intro ban hb
  have hMore (e : Edge) (he : e∈g.toFinset) : (incidence ({T} ∪ ban) e).card ≤ J+1 := by
    have hh : incidence ({T} ∪ ban) e ⊆ insert T (incidence ban e) := by
      intro U hU
      obtain ⟨hT,hF⟩ := Finset.mem_filter.mp hU
      rcases Finset.mem_union.mp hT with hT|hT
      · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hT))
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hT,hF⟩)
    exact (Finset.card_le_card hh).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hb e he)))
  let Bnd (os' : List Offer) : Prop :=
    (∀ e : HostEdge g, (callMass (rootCall (os := os') (L := B) () {e}) D 1).toReal ≤
      (1+eta)*benchmark d 1) ∧
    (∀ e f : HostEdge g, e ≠ f → ∀ U : Offer, U ∉ os'.toFinset →
      e.val ∈ faceEdges U → f.val ∈ faceEdges U → ∀ v ∈ Set.Icc (0:ℝ) 1,
      (callMass (rootCall (os := os') (L := B) () {e,f}) D v).toReal ≤ (1+eta)^2*weight d v)
  change Bnd (trimOffers (trimOffers os {T}) ban)
  rw [trimOffers_twice]
  exact h ({T} ∪ ban) hMore

def seedDisabledCatalog (all : Finset Offer) (g : Graph) (T : Offer) : List Offer :=
  trimOffers (suffixCatalog all g) {T}

theorem seed_disabled_catalog_eligible (all : Finset Offer) (g : Graph) (T : Offer) :
    ∀ U∈seedDisabledCatalog all g T,Eligible g U := by
  intro U hU
  exact c4_suffix_catalog_eligible all g U ((mem_trim_iff _ _ _).mp hU).1

theorem seed_disabled_catalog_enabled (all : Finset Offer) (g : Graph) (T : Offer) :
    ∀ U∈seedDisabledCatalog all g T,enabled (faceEdges T) U = true := by
  intro U hU
  exact (triangleSeed_enabled_iff_ne _ _).mpr (by simpa only [Finset.mem_singleton] using ((mem_trim_iff _ _ _).mp hU).2)

theorem triangle_seed_sparsity_one (T : Offer) (U : Finset ℕ) :
    (within U (faceEdges T)).card ≤ U.card := by
  classical
  let f : Edge → ℕ := fun e => if e = (T.a,T.c) then T.c else e.1
  apply Finset.card_le_card_of_injOn f
  · intro e he
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp he
    by_cases h : e = (T.a,T.c)
    · simpa [f,h] using h₂
    · simpa [f,h] using h₁
  · intro e he f' hf h
    have hAB : (T.a,T.b) ≠ (T.a,T.c) := fun he => T.bc.ne (congrArg Prod.snd he)
    have hBC : (T.b,T.c) ≠ (T.a,T.c) := fun he => T.ab.ne (congrArg Prod.fst he).symm
    have h₁ := mem_faceEdges.mp (Finset.mem_filter.mp he).1
    have h₂ := mem_faceEdges.mp (Finset.mem_filter.mp hf).1
    simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at h₁ h₂
    rcases h₁ with rfl|rfl|rfl <;> rcases h₂ with rfl|rfl|rfl <;>
      simp_all [f,T.ab.ne,T.bc.ne,(lt_trans T.ab T.bc).ne,Ne.symm T.ab.ne,Ne.symm T.bc.ne,Ne.symm (lt_trans T.ab T.bc).ne]

theorem eventually_native_seed_disabled_banned {a : ℝ} (ha : 0<a)
    (haε : a≤2*(1/10000000000:ℝ)) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (all : Finset Offer) (g : Graph),
      NativeTerminalEndpoint n a all g → ∀ T : Offer,
       BannedPrivateUpper g (seedDisabledCatalog all g T)
         (nativeTerminalDepth n) (nativeTerminalDepth n) (lowerCommonD n)
           (3*(n:ℝ)^(-a/4)) J := by
  filter_upwards [eventually_native_terminal_banned_private ha haε (J+1),
    native_terminal_integer_bounds] with n hB hI
  intro all g hG T
  let os := suffixCatalog all g
  let D := lowerCommonD n
  let k := nativeTerminalDepth n
  have hEqD : D=wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n) := by
    unfold D lowerCommonD actualCodegreeTarget wheelCutDensity wheelCutMass
    rfl
  have hRows (e : Edge) (he : e∈g.toFinset) :
      |((edgeHitChoices os.toFinset e).card:ℝ)-
        wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n)|≤
          (n:ℝ)^(-a)*wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n) := by
    rw [←hEqD,show os.toFinset=liveProposals all g from by simp [os,suffixCatalog]]
    exact hG.live e he
  obtain ⟨_,_,_,_,_,hK,_,_,_,_⟩ := hI
  have hPrice := hB g os k k (c4_suffix_catalog_eligible all g) hG.full_pool
    (fun e he => hG.canonical e (List.mem_toFinset.mp he)) hG.bounded hRows hG.wheels
    (by rw [←hEqD]; exact hK) le_rfl
  rw [←hEqD] at hPrice
  exact banned_private_disable_seed_face hPrice T

end
end JSP960.TrueFourCycle

