module

public import TrueFourCycleHigherOffActualForecastGuard
public import TrueFourCycleHigherOffOriginalGoodPrefix
public import TrueFourCycleHigherOffActualSeedSparsity
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Filter Finset
open scoped Classical Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def higherOffNativeSingleton {G : Graph} {os : List Offer} (k : ℕ) (e : Edge) :
    Call Unit G os k :=
  if he : e∈G.toFinset then rootCall () {⟨e,he⟩} else rootCall () ∅

theorem higher_off_native_singleton_focus {G : Graph} {os : List Offer} (k : ℕ) (e : Edge)
    (he : e∈G.toFinset) :
    (physicalCall (higherOffNativeSingleton (G:=G) (os:=os) k e)).focus={e} := by
  simp [higherOffNativeSingleton,he,physicalCall,physicalFocus,rootCall]

theorem higher_off_native_singleton_parent {G : Graph} {os : List Offer} (k : ℕ) (e : Edge) :
    (physicalCall (higherOffNativeSingleton (G:=G) (os:=os) k e)).parent=none := by
  unfold higherOffNativeSingleton
  split <;> rfl

theorem higher_off_native_singleton_depth {G : Graph} {os : List Offer} (k : ℕ) (e : Edge) :
    (higherOffNativeSingleton (G:=G) (os:=os) k e).history.back.length=0 := by
  unfold higherOffNativeSingleton
  split <;> rfl

/-- Fixed-cell geometry is checked under the literal accepted history,
not claimed for conditional histories outside that induced cell. The
uniform mask price is the same private-law price already supplied by
the complete accepted endpoint (2+2*46 = 94). -/
theorem eventually_higher_off_native_fixed_cell_actual_inputs :
    ∀ᶠ n : ℕ in atTop,
    let T := physicalCompleteOffers n
    let g := physicalCompleteGraph n
    let H := lowerCommonSteps n
    let k := nativeTerminalDepth n
    ∀ (h : PrefixTrace H) (seen : Finset ℕ) (seed : Finset Edge) (s : ℕ) (rim : Fin s→Edge),
      traceGood (nativeC4Strong n) 0 g h →
      seen.card≤4 → seed=within seen (host g h).toFinset →
      (∀ i,rim i∈seed) →
      let G := host g h
      let os := higherOffNativeRoster T G seen
      let root : Fin s→Call Unit G os k := fun i=>higherOffNativeSingleton k (rim i)
      (∀ U∈os,Eligible G U ∧ enabled seed U=true) ∧
      (∀ i,(physicalCall (root i)).parent=none ∧ k+(root i).history.back.length≤k+1 ∧
        (physicalCall (root i)).focus⊆seed ∧ coversFocus seen (physicalCall (root i)).focus) ∧
      (∀ e∈G.toFinset,e.1<e.2) ∧ (∀ e∈G.toFinset,e.2<n) ∧
      BannedPrivateUpper G os k k (lowerCommonD n) (3*(n:ℝ)^(-nativeC4CutA/4)) 94 := by
  filter_upwards [eventually_higher_off_original_good_prefix 0 (by norm_num) 94] with n hn
  intro T g H k h seen seed s rim hG hSeen hSeed hRim G os root
  obtain ⟨hEnd,hLegal,hPrice⟩ := hn.2.2 h hG seen hSeen
  have hSeedMem (i : Fin s) : rim i∈within seen G.toFinset := by
    rw [←hSeed]
    exact hRim i
  refine ⟨?_,?_,(fun e he=>hEnd.canonical e (List.mem_toFinset.mp he)),hEnd.bounded,hPrice⟩
  · intro U hU
    rw [hSeed]
    exact hLegal U hU
  · intro i
    have he := Finset.mem_filter.mp (hSeedMem i)
    refine ⟨higher_off_native_singleton_parent k _,?_,?_,?_⟩
    · change k+(higherOffNativeSingleton (G:=G) (os:=os) k (rim i)).history.back.length≤k+1
      rw [higher_off_native_singleton_depth]
      omega
    · change (physicalCall (higherOffNativeSingleton (G:=G) (os:=os) k (rim i))).focus⊆seed
      rw [higher_off_native_singleton_focus k _ he.1]
      exact Finset.singleton_subset_iff.mpr (hRim i)
    · change coversFocus seen (physicalCall (higherOffNativeSingleton (G:=G) (os:=os) k (rim i))).focus
      rw [higher_off_native_singleton_focus k _ he.1]
      intro e hE
      rw [Finset.mem_singleton] at hE
      exact hE.symm ▸ he.2

#print axioms eventually_higher_off_native_fixed_cell_actual_inputs
end
end JSP960.TrueFourCycle
