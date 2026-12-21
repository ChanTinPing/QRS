module

public import BookPrivateCavityWheelHorizon
public import RemovalTerminalLawEarlyTrackingBFLMomentPhysical
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

def effectiveWheelRoster (N r : ℕ) := Σ u : Fin N,WheelEmbedding N r u.1

instance (N r : ℕ) : Fintype (effectiveWheelRoster N r) := by
  unfold effectiveWheelRoster
  infer_instance

def effectiveWheelRosterEdges {N r : ℕ} (w : effectiveWheelRoster N r) : Finset Edge :=
  wheelRequired w.2

theorem effective_wheel_roster_card (N r : ℕ) :
    Fintype.card (effectiveWheelRoster N r) ≤ N^(r+4) := by
  let f : effectiveWheelRoster N r → Fin N × (Fin (r+3)→Fin N) := fun w=>(w.1,w.2.rim)
  have hf : Function.Injective f := by
    rintro ⟨u,wu⟩ ⟨v,wv⟩ he
    have huv : u=v := congrArg Prod.fst he
    subst v
    have hr : wu.rim=wv.rim := DFunLike.ext' (congrArg Prod.snd he)
    cases wu
    cases wv
    cases hr
    rfl
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_succ',Nat.add_assoc] using
    Fintype.card_le_of_injective f hf

theorem effective_wheel_roster_size {N r : ℕ} (w : effectiveWheelRoster N r) :
    (effectiveWheelRosterEdges w).card=2*(r+3) := wheelRequired_card w.2

theorem effective_valid_ordered_edge {N x y : ℕ} (hx : x<N) (hy : y<N) (hxy : x≠y) :
    (edge x y).1<(edge x y).2 ∧ (edge x y).1∈Finset.range N ∧ (edge x y).2∈Finset.range N := by
  unfold edge
  simp only [Finset.mem_range]
  omega

theorem effective_wheel_roster_valid {N r : ℕ} (w : effectiveWheelRoster N r) :
    bflMomentSeedValid (Finset.range N) (effectiveWheelRosterEdges w) := by
  intro e he
  change e∈wheelSpokes w.2 ∪ wheelRim w.2 at he
  rcases Finset.mem_union.mp he with h|h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    exact effective_valid_ordered_edge w.1.isLt (w.2.rim i).isLt (Ne.symm (w.2.noHub i))
  · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    apply effective_valid_ordered_edge (w.2.rim i).isLt (w.2.rim (rimNext i)).isLt
    intro hEq
    exact (rimNext_ne i).symm (w.2.rim.injective (Fin.ext hEq))

def effectiveCountOccupiedWheels (N r : ℕ) (g : Graph) : ℝ :=
  ∑ w : effectiveWheelRoster N r,hostSeedIndicator (effectiveWheelRosterEdges w) g

theorem effective_short_wheels_guarded_mean
    (N r : ℕ) (T : Finset Offer) (good : ℕ→Graph→Prop) (g : Graph)
    (m₀ δ κ : ℝ) (n : ℕ) (hm : 0<m₀-3*(n:ℝ)) (hδ : 0≤δ) (hκ : 0<κ)
    (hg : ∀ i G,good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧ (∀ e∈G,e.1<e.2) ∧
      (∀ e∈G,(1-δ)*(κ*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
         ((trackingWedges T G e).card:ℝ)≤(1+δ)*(κ*(m₀-3*(i:ℝ))^2))) :
    let m := m₀-3*(n:ℝ)
    let p := m/m₀
    let M := 2*(r+3)
    let err := 2*δ*(Real.log m₀-Real.log m)+(M:ℝ)/(κ*m^2)+3/m
    guardedHostMean T good (effectiveCountOccupiedWheels N r) n 0 g ≤
      Real.exp ((M:ℝ)*err)*N*((N:ℝ)*p^2)^(r+3) := by
  intro m p M err
  have hm₀ : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp : 0≤p := div_nonneg hm.le hm₀.le
  unfold effectiveCountOccupiedWheels
  rw [guardedHostMean_finite_sum]
  simp_rw [guardedHostMean_seed]
  calc
    _ ≤ ∑ w : effectiveWheelRoster N r,Real.exp ((M:ℝ)*err)*p^M := by
      refine Finset.sum_le_sum fun w _=>?_
      have h := guarded_union_spread_uniform_size T (Finset.range N) good g m₀ δ κ n M hm hδ hκ hg
        (effectiveWheelRosterEdges w) (le_of_eq (effective_wheel_roster_size w)) (effective_wheel_roster_valid w)
      simpa only [effective_wheel_roster_size] using h
    _ ≤ ((N:ℝ)^(r+4))*(Real.exp ((M:ℝ)*err)*p^M) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast effective_wheel_roster_card N r) (by positivity)
    _ = _ := by
      dsimp [M]
      rw [mul_pow,←pow_mul,pow_succ']
      ring

#print axioms effective_short_wheels_guarded_mean
end
end JSP960.TrueFourCycle

