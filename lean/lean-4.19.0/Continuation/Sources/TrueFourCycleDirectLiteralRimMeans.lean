module

public import TrueFourCycleDirectLiteralPrices
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section

theorem eventually_direct_literal_rim_means :
    ∀ᶠ n : ℕ in atTop,∀ (v : DirectFourLabels n) (j : Fin 4) (S : Finset Edge),
      S⊆tetraNamedSeed (directNamedRoots v) → 3≤S.card → S.card≤6 →
      labelledOrdinaryRimEdge v.val j∈S →
      let V := directNamedRoots v
      directNativeStoppedSeedMean n V S (directPairPay n v j) ≤
        2*directNativeGatePrice n S.card ∧
      directNativeStoppedSeedMean n V S (directBackgroundPay n v j) ≤
        2*directNativeNuisance n S.card ∧
      directNativeStoppedSeedMean n V S (directPositiveClip n v j) ≤
        directNativeDirt n S.card+(n:ℝ)^(-23:ℝ) := by
  classical
  filter_upwards [eventually_native_one_enabled_integral,eventually_direct_nuisance_price,
    eventually_direct_actual_anneal] with n hOne hNI hInt
  intro v j S hS hS₃ hS₆ he V
  let X := directChosenFaces v j
  let A := X.nA
  let B := X.nB
  let u := X.ac
  let w := X.bd
  let P := literal_direct_partners v j
  let a := rotatedRoot v j 0
  let b := rotatedRoot v j 1
  let c := rotatedRoot v j 2
  let d := rotatedRoot v j 3
  let e := labelledOrdinaryRimEdge v.val j
  let f₁ := edge a c
  let f₂ := edge a d
  let d₁ := edge b c
  let d₂ := edge b d
  let opp := edge c d
  have hR : V=({a,b,c,d}:Finset ℕ) := direct_rotated_roots v j
  have hV : V.card≤4 := (direct_roots_card v).le
  have hTab : ∀ t : Fin 4,t+0≠t+1 ∧ t+0≠t+2 ∧ t+0≠t+3 ∧
      t+1≠t+2 ∧ t+1≠t+3 ∧ t+2≠t+3 := by decide
  have hDis {i j' : Fin 4} (hij : j+i≠j+j') : rotatedRoot v j i≠rotatedRoot v j j' :=
    fun h=>hij (v.property (Fin.val_injective h))
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hTab j
  have hab : a≠b := hDis h₁
  have hac : a≠c := hDis h₂
  have had : a≠d := hDis h₃
  have hbc : b≠c := hDis h₄
  have hbd : b≠d := hDis h₅
  have hcd : c≠d := hDis h₆
  have hAB : A≠B := X.distinct_non
  have hAv : faceVerts A⊆V := by rw [hR,show faceVerts A={a,c,d} from X.nA_verts]; intro x hx; simp at hx ⊢; tauto
  have hBv : faceVerts B⊆V := by rw [hR,show faceVerts B={b,c,d} from X.nB_verts]; intro x hx; simp at hx ⊢; tauto
  have huv : faceVerts u⊆V := by rw [hR,show faceVerts u={a,b,c} from X.ac_verts]; intro x hx; simp at hx ⊢; tauto
  have hwv : faceVerts w⊆V := by rw [hR,show faceVerts w={a,b,d} from X.bd_verts]; intro x hx; simp at hx ⊢; tauto
  have hOppA : opp∈A.edges := by apply List.mem_toFinset.mp; rw [show A.edges.toFinset={f₁,f₂,opp} from X.nA_edges]; simp
  have hOppB : opp∈B.edges := by apply List.mem_toFinset.mp; rw [show B.edges.toFinset={d₁,d₂,opp} from X.nB_edges]; simp
  have hf₁ : f₁∈A.edges := by apply List.mem_toFinset.mp; rw [show A.edges.toFinset={f₁,f₂,opp} from X.nA_edges]; simp
  have hf₂ : f₂∈A.edges := by apply List.mem_toFinset.mp; rw [show A.edges.toFinset={f₁,f₂,opp} from X.nA_edges]; simp
  have hd₁ : d₁∈B.edges := by apply List.mem_toFinset.mp; rw [show B.edges.toFinset={d₁,d₂,opp} from X.nB_edges]; simp
  have hd₂ : d₂∈B.edges := by apply List.mem_toFinset.mp; rw [show B.edges.toFinset={d₁,d₂,opp} from X.nB_edges]; simp
  have hE : e=edge a b := by simp [e,a,b,labelledOrdinaryRimEdge,rotatedRoot]
  have hU : u.edges.toFinset={e,f₁,d₁} := by rw [hE]; exact X.ac_edges
  have hW : w.edges.toFinset={e,f₂,d₂} := by rw [hE]; exact X.bd_edges
  have edgeTripleDistinct (x : ℕ) (hax : a≠x) (hbx : b≠x) :
      Function.Injective (![e,edge a x,edge b x] : Fin 3→Edge) := by
    intro i j' h
    fin_cases i <;> fin_cases j' <;>
      simp [hE,edge_eq_iff,hab,hab.symm,hax,hax.symm,hbx,hbx.symm] at h ⊢
  have hMask (g : Graph) :
      ((suffixCatalog (physicalCompleteOffers n) g).toFinset.erase u).erase w =
      (nativeNonincidentDoubleMask (suffixCatalog (physicalCompleteOffers n) g) V A B).toFinset := by
    rw [hR]
    exact direct_literal_erase_both_incident X hab hac had hbc hbd hcd _
  have hMask' (g : Graph) :
      ((suffixCatalog (physicalCompleteOffers n) g).toFinset.erase w).erase u =
      (nativeNonincidentDoubleMask (suffixCatalog (physicalCompleteOffers n) g) V A B).toFinset :=
    (show ((suffixCatalog (physicalCompleteOffers n) g).toFinset.erase w).erase u=
      ((suffixCatalog (physicalCompleteOffers n) g).toFinset.erase u).erase w from by
        ext t
        simp only [Finset.mem_erase]
        tauto).trans (hMask g)
  have hPU := hOne V hV S hS hS₃ hS₆ A B u w hAB hAv hBv huv
    e f₁ d₁ opp hOppA hOppB hf₁ hd₁ hU (edgeTripleDistinct c hac hbc)
    P.finalA P.shortAcA P.finalB P.shortAcB hMask'
  have hPW := hOne V hV S hS hS₃ hS₆ A B w u hAB hAv hBv hwv
    e f₂ d₂ opp hOppA hOppB hf₂ hd₂ hW (edgeTripleDistinct d had hbd)
    P.finalA P.shortBdA P.finalB P.shortBdB hMask
  refine ⟨?_,?_,?_⟩
  · unfold directPairPay
    dsimp only
    rw [direct_stopped_seed_mean_add]
    simpa only [two_mul] using add_le_add hPU hPW
  · have hPic (Z : Offer) (R : DirectCrossPrice n V Z e) :
      directNativeStoppedSeedMean n V S (nativeDirectNuisanceDiff n V Z e 1)≤
        directNativeNuisance n S.card := by
      have ho := hNI Z R.complete e R.partner S R.vertex 1 le_rfl R.partnerFace R.absent
        R.onEdge R.disjoint R.unequal (by omega) he
      simpa [directNativeStoppedSeedMean,R.roots,directNativeNuisance,directNativeQ,directNativeEta] using ho
    unfold directBackgroundPay
    dsimp only
    rw [direct_stopped_seed_mean_add]
    simpa only [two_mul] using add_le_add (hPic A P.finalA) (hPic B P.finalB)
  · have hP := hInt V S hV hS hS₃ (fun _ : Fin 3=>e) (fun _=>he) 0 (by simp) false
      (by simp) (by simp)
    have hm (h : PrefixTrace (lowerCommonSteps n)) :
        nativeDirectLiteralRimOff n v j h=nativeDirectOffMixedMass n V (fun _ : Fin 3=>e) 0 false h :=
      native_direct_off_singleton_is_carrier n V h (fun _ : Fin 3=>e)
    have hClip : directPositiveClip n v j = fun h =>
        max 0 (nativeDirectOffMixedMass n V (fun _ : Fin 3=>e) 0 false h-directClipU n) := by
      funext h
      unfold directPositiveClip
      rw [hm h]
    rw [hClip]
    simpa [directNativeStoppedSeedMean,directClipU,directNativeDirt,directNativeQ,directNativeEta] using hP

end
end JSP960.TrueFourCycle
