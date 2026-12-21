module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshSelectedReadback
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Count actual unmarked positive ports by the fixed live wheel
bank. A representative fresh mark proves admission, but it does
not occur in the key. Third-name multiplicity is restored later. -/
theorem off_short_actual_fresh_positive_ports_count
    (N d L a b : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (hG : G.Sublist (physicalCompleteGraph N))
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) :
    let u := 1+a+b
    ((offShortFreshActualUnmarkedPorts N d L a b G base shared).card : ℝ)≤
      3*(∑ q∈offShortAliasFixedLiveWheelBank N u shared,
        hostSeedIndicator (offShortAliasFixedSeed N u shared q) G) := by
  intro u
  let A := offShortFreshActualUnmarkedPorts N d L a b G base shared
  let K := (offShortAliasFixedLiveWheelBank N u shared).filter
    (fun q=>offShortAliasFixedSeed N u shared q⊆G.toFinset)
  have hRead (p : A) : ∃ c : OffShortOldLocalReadback N a b G shared,
      p.val=(c.f.val,(c.leftWord,c.rightWord)) := by
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp p.property
    obtain ⟨c,P,hL,_,hRoot,hW,hV⟩ :=
      off_short_fresh_actual_selected_readback N d 0 a b L 0 G base shared hSort hG w hw
    have hp : P=[] := List.length_eq_zero_iff.mp hL
    subst P
    have hf : w.1=c.f.val := by simpa [degreeGateWordEnd] using hRoot
    refine ⟨c,?_⟩
    rw [←he,hf]
    simp at hW hV
    exact Prod.ext rfl (Prod.ext hW hV)
  let c (p : A) := Classical.choose (hRead p)
  let F := K ×ˢ (Finset.univ : Finset (Fin 3))
  let tag (p : A) : F := ⟨((c p).q,(c p).pivot),
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(c p).qBank,(c p).qLive⟩,Finset.mem_univ _⟩⟩
  have hInj : Function.Injective tag := by
    intro p p' h
    have hq := congrArg (fun a : F=>a.val.1) h
    have hj := congrArg (fun a : F=>a.val.2) h
    obtain ⟨hf,_,_,hl,hr⟩ := off_short_old_actual_cross_depth_key (c p) (c p') hq hj
    apply Subtype.ext
    rw [Classical.choose_spec (hRead p),Classical.choose_spec (hRead p'),hf,hl,hr]
  have hCard : A.card≤F.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective tag hInj
  have hIndicator :
      (∑ q∈offShortAliasFixedLiveWheelBank N u shared,
        hostSeedIndicator (offShortAliasFixedSeed N u shared q) G)=(K.card:ℝ) := by
    unfold K
    simp only [Finset.card_eq_sum_ones,Nat.cast_sum,Nat.cast_one,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    simp [hostSeedIndicator,Finset.subset_iff,apply_ite]
  calc
    _ ≤ (F.card:ℝ) := by exact_mod_cast hCard
    _ = _ := by rw [hIndicator]; simp [F,Finset.card_product]; ring

theorem off_short_actual_fresh_positive_ports_stopped (a b : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ d L : ℕ,∀ base : Offer,∀ shared : Bool,
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>((offShortFreshActualUnmarkedPorts N d L a b G base shared).card:ℝ))
      i 0 (physicalCompleteGraph N)≤6*((N:ℝ)*h^(1+a+b)) := by
  filter_upwards [off_short_alias_actual_fixed_wheel_width (1+a+b)] with N hWidth
  intro i hi d L base shared h
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
    (offShortReleaseGood N) _ (fun G=>3*(∑ q∈offShortAliasFixedLiveWheelBank N (1+a+b) shared,
      hostSeedIndicator (offShortAliasFixedSeed N (1+a+b) shared q) G))
    0 i (physicalCompleteGraph N) (fun G hg=>?_)).trans ?_
  · have hG : offShortReleaseGood N i G := by simpa using hg
    exact off_short_actual_fresh_positive_ports_count N d L a b G base shared hG.2.2
      (fun f=>(physicalCompleteGraph_labels N (hG.2.2.subset (List.mem_toFinset.mp f.property))).1.le)
  · rw [guardedHostMean_mul]
    exact (mul_le_mul_of_nonneg_left (hWidth i hi shared) (by norm_num : (0:ℝ)≤3)).trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
