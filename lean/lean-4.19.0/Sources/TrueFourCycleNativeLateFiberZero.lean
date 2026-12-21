module

public import TrueFourCycleNativeLateCoupledSix
public import TrueFourCycleNativeArbitraryCleanOwner
@[expose] public section

/-! A clean six-phase sweep does not copy one physical pivot score
onto every logical occurrence in its fiber. The full-left probe
can change only at a logical coordinate actually queried on the
original path. All copies other than the unique clean owner therefore
have signed score zero, even though later phases use hybrid clocks. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram Set JSP960.BookPrivateCavity
open scoped List BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem timed_answer_congr_on_actual_reads {C O : Type*}
    (x y : O→ℝ) (cat : C→List O) (next : O→C) (q : ℕ) (c : C) (t : ℝ)
    (h : ∀ d a,Action.read d a∈(timed x cat next q c t).1 → x a=y a) :
    (timed x cat next q c t).2=(timed y cat next q c t).2 := by
  have hx := timed_reads x cat next q c t
  have hy := timed_reads y cat next q c t
  have hh := run_congr_on_reads (scanner (cat∘next) q t (cat c)) x y (by
    intro a ha
    rw [←congrArg Prod.fst hx] at ha
    obtain ⟨d,hd⟩ := mem_reads_iff.mp ha
    exact (h d a hd).symm)
  exact (congrArg Prod.snd hx).trans ((congrArg Prod.snd hh).symm.trans (congrArg Prod.snd hy).symm)

variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}

set_option maxHeartbeats 5000000 in
theorem routed_left_flip_eq_zero_if_not_read_on_clean_genuine_base
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (num : EffectiveScopedBase g os B ban≃Fin d) (x : ScopeKeys g os B ban Bool→ℝ)
    (pivot : EffectiveScopedBase g os B ban) (q : ℕ)
    (a : Call Root g os B) (t : ℝ)
    (hFocus : (physicalCall a).focus⊆seed) (hStart : a.history.back=[])
    (hCap : q≤B) (hSup : supportedFocus a)
    (whole : CatalogTape Root g os B) (roots : Set (Call Root g os B))
    (hChron : Chronology (actualPresentation Root g os B hinit) seen whole)
    (hCa : Causal nextCall (roots,∅) whole)
    (hRoot : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen whole=∅) :
    let sc := logicalMarkerOf (Root:=Root) seed ban
    let get : Address Root g os B→ℝ := fun o=>x (sc o,false)
    let old := (timed get catalog nextCall q a t).1
    old⊆whole →
    (∀ c o,Action.read c o∈old → sc o≠pivot) →
    leftDiff (num pivot) (routedBraceScore ban num q a t) (ordinalMasterTape num x)=0 := by
  classical
  intro sc get old hSub hNever
  let get₀ : EffectiveScopedBase g os B ban→ℝ :=
    fun u=>x (u,scopedFullSelector num (num pivot) false u)
  let get₁ : EffectiveScopedBase g os B ban→ℝ :=
    fun u=>x (u,scopedFullSelector num (num pivot) true u)
  have hCat (c : Call Root g os B) (o : Address Root g os B) (ho : Action.invoke c o∈old) :
      catalog (nextCall o)=logicalEffectiveCatalog ban (nextCall o) :=
    (actual_clean_invocation_installs_equal_effective_catalog hinit hChron hCa hCanon hAll hRoot
      ban hBan hClean (hSub ho)).symm
  have hSame := timed_congr_on_actual_entered_catalogues catalog (logicalEffectiveCatalog ban)
    nextCall get q a t (logical_effective_catalog_initial_eq ban a hStart).symm hCat
  have hG₀ : get₀∘sc=get := by
    funext o
    simp [get₀,get,scopedFullSelector,Function.comp_def]
  have hBits := timed_answer_congr_on_actual_reads get (get₁∘sc)
    (logicalEffectiveCatalog ban) nextCall q a t (by
      intro c o ho
      have ho' : Action.read c o∈old := by
        change Action.read c o∈(timed get catalog nextCall q a t).1
        rwa [congrArg Prod.fst hSame]
      have hn := hNever c o ho'
      have hu : num (sc o)≠num pivot := fun e=>hn (num.injective e)
      simp [get₁,get,scopedFullSelector,hu,hn])
  have hBase := routed_effective_bits_equal_original_on_induced_core hinit seed seen ban hAll hBan
    get₀ q a t hSup hFocus (by rw [hStart]; rfl) (by simpa [hStart] using hCap)
  have hSwap := routed_effective_bits_equal_original_on_induced_core hinit seed seen ban hAll hBan
    get₁ q a t hSup hFocus (by rw [hStart]; rfl) (by simpa [hStart] using hCap)
  change (timed (get₀∘sc) _ _ _ _ _).2=_ at hBase
  change (timed (get₁∘sc) _ _ _ _ _).2=_ at hSwap
  rw [hG₀] at hBase
  have hEq := hBase.symm.trans (hBits.trans hSwap)
  have hz₀ : hybrid (ordinalMasterTape num x) d=get₀∘num.symm :=
    funext (ordinal_telescope_full_original_lane num x (num pivot))
  have hz₁ : hybrid (pointSwap (num pivot) (ordinalMasterTape num x)) d=get₁∘num.symm :=
    funext (ordinal_telescope_full_swapped_lane num x (num pivot))
  unfold leftDiff
  rw [hz₀,hz₁]
  have hf (z : EffectiveScopedBase g os B ban→ℝ) :
      routedBraceScore ban num q a t (z∘num.symm)=
      pathBoolWeight ((timed (z∘realRoutedEffectiveKey ban) (realRoutedEffectiveCatalogue ban)
        (realRoutedEffectiveNext ban) q (.inl a) t).2) := by
    simp [routedBraceScore,routedBraceBit,Function.comp_def]
  rw [hf,hf,hEq,sub_self]

end
end JSP960.TrueFourCycle
