module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkArmGraft
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The next real birth uses a fresh third label. As the parent
offer's third label is in the footprint, this filter also removes
that offer whenever it could be in the row. -/
def offThinCleanTrunkRow (T : Finset Offer) (e : Edge) (U : Finset ℕ) : Finset Offer :=
  T.filter fun τ=>e∈τ.edges ∧ degreeGateThird e τ∉U

/-- Literal catalogue of k earlier births with their chosen child
edges, followed by the common σ without one particular child. -/
def offThinCleanTrunkRoster (T : Finset Offer) :
    ℕ→Edge→Finset ℕ→Finset (DegreeGateWord×Offer)
  | 0,e,U => (offThinCleanTrunkRow T e U).map
      ⟨fun σ=>([],σ),fun _ _ h=>congrArg Prod.snd h⟩
  | k+1,e,U => (offThinCleanTrunkRow T e U).biUnion fun τ=>
      (τ.edges.toFinset.erase e).biUnion fun f=>
        (offThinCleanTrunkRoster T k f (insert (degreeGateThird e τ) U)).map
          ⟨fun w=>((τ,f)::w.1,w.2),by
            intro a b h
            have hSnd := congrArg Prod.snd h
            exact Prod.ext (List.cons.inj (congrArg Prod.fst h)).2 hSnd⟩

theorem off_thin_clean_trunk_card_zero (T : Finset Offer) (e : Edge) (U : Finset ℕ) :
    (offThinCleanTrunkRoster T 0 e U).card=(offThinCleanTrunkRow T e U).card := by
  simp [offThinCleanTrunkRoster]

/-- No overlap between the child branches or the actual earlier
offer branches. In particular the last σ has no extra copy. -/
theorem off_thin_clean_trunk_card_succ (T : Finset Offer) (k : ℕ) (e : Edge) (U : Finset ℕ) :
    (offThinCleanTrunkRoster T (k+1) e U).card =
      ∑ τ∈offThinCleanTrunkRow T e U, ∑ f∈τ.edges.toFinset.erase e,
        (offThinCleanTrunkRoster T k f (insert (degreeGateThird e τ) U)).card := by
  rw [offThinCleanTrunkRoster,Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro τ hτ
    rw [Finset.card_biUnion]
    · simp only [Finset.card_map]
    · intro f hf g hg hNe
      apply Finset.disjoint_left.mpr
      intro w hw hw'
      obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hw
      obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hw'
      exact hNe (congrArg Prod.snd (List.cons.inj
        (congrArg Prod.fst (ha.trans hb.symm))).1)
  · intro τ hτ σ hσ hNe
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp hw'
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hf
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hg
    exact hNe (congrArg Prod.fst (List.cons.inj
      (congrArg Prod.fst (ha.trans hb.symm))).1)

/-- A selected row entry has exactly two nonparent choices. -/
theorem off_thin_clean_trunk_two_exits (T : Finset Offer) (e : Edge) (U : Finset ℕ)
    (τ : Offer) (hτ : τ∈offThinCleanTrunkRow T e U) :
    (τ.edges.toFinset.erase e).card=2 := by
  have hE : e∈τ.edges.toFinset :=
    List.mem_toFinset.mpr (Finset.mem_filter.mp hτ).2.1
  rw [Finset.card_erase_of_mem hE,degree_gate_offer_card]


/-- Uniform row bounds on actual frozen-host edges give a direct
product count of native common prefixes. The two-exit factor is
present exactly k times. -/
theorem off_thin_clean_trunk_count_bounds
    (N J : ℕ) (G : Graph) (lo hi : ℝ) (hlo : 0≤lo) (hhi : 0≤hi)
    (hRows : ∀ e∈G.toFinset, ∀ U : Finset ℕ, U.card≤J →
      lo≤((offThinCleanTrunkRow (liveProposals (physicalCompleteOffers N) G) e U).card:ℝ) ∧
      ((offThinCleanTrunkRow (liveProposals (physicalCompleteOffers N) G) e U).card:ℝ)≤hi) :
    ∀ k e, e∈G.toFinset → ∀ U : Finset ℕ, U.card+k≤J →
      (2*lo)^k*lo ≤ ((offThinCleanTrunkRoster (liveProposals (physicalCompleteOffers N) G) k e U).card:ℝ) ∧
      ((offThinCleanTrunkRoster (liveProposals (physicalCompleteOffers N) G) k e U).card:ℝ) ≤ (2*hi)^k*hi := by
  let T := liveProposals (physicalCompleteOffers N) G
  intro k
  induction k with
  | zero =>
    intro e he U hU
    rw [off_thin_clean_trunk_card_zero]
    simpa using hRows e he U (by omega)
  | succ k ih =>
    intro e he U hU
    let F := offThinCleanTrunkRow T e U
    obtain ⟨hloRow,hhiRow⟩ := hRows e he U (by omega)
    have hEach (τ : Offer) (hτ : τ∈F) (f : Edge) (hf : f∈τ.edges.toFinset.erase e) :
        (2*lo)^k*lo ≤ ((offThinCleanTrunkRoster T k f (insert (degreeGateThird e τ) U)).card:ℝ) ∧
        ((offThinCleanTrunkRoster T k f (insert (degreeGateThird e τ) U)).card:ℝ)≤(2*hi)^k*hi := by
      have ht : τ∈T := (Finset.mem_filter.mp hτ).1
      have hEligible := (Finset.mem_filter.mp ht).2
      have hf' := List.mem_toFinset.mp (Finset.mem_erase.mp hf).2
      have hfG := List.mem_toFinset.mpr ((eligible_iff_edges.mp hEligible) f hf')
      have hAdd : (insert (degreeGateThird e τ) U).card≤U.card+1 := Finset.card_insert_le _ _
      exact ih f hfG _ (by omega)
    change (2*lo)^(k+1)*lo ≤ ((offThinCleanTrunkRoster T (k+1) e U).card:ℝ) ∧
      ((offThinCleanTrunkRoster T (k+1) e U).card:ℝ)≤(2*hi)^(k+1)*hi
    rw [off_thin_clean_trunk_card_succ]
    push_cast
    have hConst (b : ℝ) :
        (∑ τ∈F, ∑ _f∈τ.edges.toFinset.erase e,b)=(F.card:ℝ)*(2*b) := by
      calc
        _ = ∑ _τ∈F, 2*b := by
          apply Finset.sum_congr rfl
          intro τ hτ
          rw [Finset.sum_const,nsmul_eq_mul,off_thin_clean_trunk_two_exits T e U τ hτ]
          norm_num
        _ = _ := by simp [nsmul_eq_mul]
    constructor
    · calc
        _ = lo*(2*((2*lo)^k*lo)) := by rw [pow_succ]; ring
        _ ≤ (F.card:ℝ)*(2*((2*lo)^k*lo)) := mul_le_mul_of_nonneg_right hloRow (by positivity)
        _ = ∑ τ∈F, ∑ _f∈τ.edges.toFinset.erase e,(2*lo)^k*lo := (hConst _).symm
        _ ≤ _ := Finset.sum_le_sum fun τ hτ => Finset.sum_le_sum fun f hf => (hEach τ hτ f hf).1
    · calc
        _ ≤ ∑ τ∈F, ∑ _f∈τ.edges.toFinset.erase e,(2*hi)^k*hi :=
          Finset.sum_le_sum fun τ hτ => Finset.sum_le_sum fun f hf => (hEach τ hτ f hf).2
        _ = (F.card:ℝ)*(2*((2*hi)^k*hi)) := hConst _
        _ ≤ hi*(2*((2*hi)^k*hi)) := mul_le_mul_of_nonneg_right hhiRow (by positivity)
        _ = _ := by rw [pow_succ]; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
