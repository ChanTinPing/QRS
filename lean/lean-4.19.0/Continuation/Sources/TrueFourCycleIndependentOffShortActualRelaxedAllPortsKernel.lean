module

public import TrueFourCycleIndependentOffShortActualRelaxedBetaKernel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory NormedSpace JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

theorem off_short_sum_ordered_split_by_total (L : ℕ) (F : ℕ→ℕ→ℝ) :
    (∑ m∈range (2*L+1),∑ a∈(range (L+1)).filter (fun a=>a ≤ m ∧ m-a≤L),F a (m-a)) =
    ∑ a∈range (L+1),∑ b∈range (L+1), F a b := by
  rw [Finset.sum_sigma' (σ:=fun _=>ℕ) (range (2*L+1)) (fun m=>(range (L+1)).filter (fun a=>a ≤ m ∧ m-a≤L)) (fun m a=>F a (m-a)),←Finset.sum_product' _ _ F]
  refine Finset.sum_bij (fun i _=>(i.2,i.1-i.2)) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hm,ha⟩ := Finset.mem_sigma.mp hi
    obtain ⟨ha,haM,hb⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_product.mpr ⟨ha,Finset.mem_range.mpr (by dsimp only; omega)⟩
  · intro i hi j hj h
    have ha := (Finset.mem_filter.mp (Finset.mem_sigma.mp hi).2).2.1
    have hb := (Finset.mem_filter.mp (Finset.mem_sigma.mp hj).2).2.1
    have hL := congrArg Prod.fst h
    have hR := congrArg Prod.snd h
    rcases i with ⟨m,a⟩
    rcases j with ⟨n,b⟩
    dsimp only at hL hR ha hb
    subst b
    have hn : m=n := by omega
    subst n
    rfl
  · intro j hj
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hj
    have ha := Finset.mem_range.mp ha
    have hb := Finset.mem_range.mp hb
    refine ⟨⟨j.1+j.2,j.1⟩,Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,by dsimp only; omega,by dsimp only; omega⟩⟩,?_⟩
    exact Prod.ext rfl (by dsimp; omega)
  · intro i hi
    rfl

set_option maxHeartbeats 1200000 in
/-- Sum the exact beta coefficient over the concrete pivot bins of
the true relaxed kernel. This keeps the orientation of both arms. -/
theorem off_short_actual_relaxed_all_ports_kernel
    (N d L J : ℕ) (G : Graph) (e : CutEdge G) (h : ℝ) (hh : 0<h) :
    -(degreeGateModelQ h 1*offShortActualFiniteKernelRow N d L (J+1) G h e) =
    ∑ a∈range (L+1),∑ b∈range (L+1),
      ∑ p∈(degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).attach.filter
        (fun p=>p.val∈offShortCleanLocalPorts N d a b G),
        ∑ W∈offShortActualPortWordsAtRoot N d a b J G e p,
          offShortActualPortLeadingWeight h a b W := by
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
  let S := degreeGateNormHorizon h
  let q := degreeGateModelQ h 1
  let R := physicalTransition G T hw h
  let I (a b k : ℕ) (f : CutEdge G) (u : ℝ) :=
    (R^k) (Pi.single f 1) e*((-1:ℝ)^k*offFreshDividedPower k (S-u))*
      (h⁻¹^(a+b+1)*(-1:ℝ)^(a+b)*((a+b).choose a:ℝ)*offFreshDividedPower (a+b) u)
  have hI (a b k : ℕ) (f : CutEdge G) : Continuous (I a b k f) := by
    unfold I offFreshDividedPower
    fun_prop
  have hPoint (u : ℝ) :
      (∑ k∈range (J+1),∑ f : CutEdge G,∑ m∈range (2*L+1),
        ∑ a∈(range (L+1)).filter (fun a=>a ≤ m ∧ m-a≤L),
          (R^k) (Pi.single f 1) e*((-1:ℝ)^k*offFreshDividedPower k (S-u))*
          (h⁻¹^(m+1)*(-1:ℝ)^m*(m.choose a:ℝ)*
            offFreshDividedPower m u*((offShortCleanPortsAtPivot N d a (m-a) G f).card:ℝ))) =
      ∑ a∈range (L+1),∑ b∈range (L+1),
        ∑ p∈(degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).attach.filter
          (fun p=>p.val∈offShortCleanLocalPorts N d a b G),
          ∑ k∈range (J+1),I a b k (offShortActualLocalPivot N d a b G p) u := by
    -- First reindex (m,a) ↦ (a,m-a), then group by each actual pivot.
    have hSplit (k : ℕ) (f : CutEdge G) :
        (∑ m∈range (2*L+1),∑ a∈(range (L+1)).filter (fun a=>a ≤ m ∧ m-a≤L),
          I a (m-a) k f u*((offShortCleanPortsAtPivot N d a (m-a) G f).card:ℝ)) =
        ∑ a∈range (L+1),∑ b∈range (L+1),
          I a b k f u*((offShortCleanPortsAtPivot N d a b G f).card:ℝ) :=
      off_short_sum_ordered_split_by_total L (fun a b=>I a b k f u*((offShortCleanPortsAtPivot N d a b G f).card:ℝ))
    have hRewrite (k : ℕ) (f : CutEdge G) (m a : ℕ) (ha : a ≤ m) :
        (R^k) (Pi.single f 1) e*((-1:ℝ)^k*offFreshDividedPower k (S-u))*
          (h⁻¹^(m+1)*(-1:ℝ)^m*(m.choose a:ℝ)*offFreshDividedPower m u*
            ((offShortCleanPortsAtPivot N d a (m-a) G f).card:ℝ)) =
        I a (m-a) k f u*((offShortCleanPortsAtPivot N d a (m-a) G f).card:ℝ) := by
      unfold I
      rw [Nat.add_sub_of_le ha]
      ring
    calc
      _ = ∑ k∈range (J+1),∑ f : CutEdge G,∑ a∈range (L+1),∑ b∈range (L+1),
          I a b k f u*((offShortCleanPortsAtPivot N d a b G f).card:ℝ) := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro f _
        refine (Finset.sum_congr rfl (fun m _=>Finset.sum_congr rfl (fun a ha=>hRewrite k f m a
          (Finset.mem_filter.mp ha).2.1))).trans (hSplit k f)
      _ = _ := by
        have hPivot (a b k : ℕ) :
            (∑ f : CutEdge G,I a b k f u*((offShortCleanPortsAtPivot N d a b G f).card:ℝ)) =
            ∑ p∈(degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).attach.filter
              (fun p=>p.val∈offShortCleanLocalPorts N d a b G),
              I a b k (offShortActualLocalPivot N d a b G p) u := by
          let P := (degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).attach.filter
              (fun p=>p.val∈offShortCleanLocalPorts N d a b G)
          have hCard (f : CutEdge G) : ((offShortCleanPortsAtPivot N d a b G f).card:ℝ) =
              ∑ p∈P,if p.val.1=f.val then (1:ℝ) else 0 := by
            rw [←Finset.sum_filter]
            simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
            congr 1
            have hMap :
                ((P.filter fun p=>p.val.1=f.val).map
                  ⟨Subtype.val,Subtype.val_injective⟩) =
                  offShortCleanPortsAtPivot N d a b G f := by
              ext z
              constructor
              · intro hz
                obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hz
                obtain ⟨hp,hf⟩ := Finset.mem_filter.mp hp
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2,hf⟩
              · intro hz
                obtain ⟨hz,hf⟩ := Finset.mem_filter.mp hz
                have hSec := (Finset.mem_filter.mp hz).1
                exact Finset.mem_map.mpr ⟨⟨z,hSec⟩,Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hz⟩,hf⟩,rfl⟩
            rw [←hMap,Finset.card_map]
          simp_rw [hCard,Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p _
          let f := offShortActualLocalPivot N d a b G p
          rw [Finset.sum_eq_single f]
          · simp [f,offShortActualLocalPivot]
          · intro g _ hg
            have hN : p.val.1≠g.val := fun hx=>hg (Subtype.ext hx.symm)
            simp [hN]
          · simp
        have swap (k : ℕ) :
            (∑ f : CutEdge G,∑ a∈range (L+1),∑ b∈range (L+1),
              I a b k f u*((offShortCleanPortsAtPivot N d a b G f).card:ℝ)) =
            ∑ a∈range (L+1),∑ b∈range (L+1),
              ∑ f : CutEdge G,I a b k f u*((offShortCleanPortsAtPivot N d a b G f).card:ℝ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
        simp only [swap,hPivot]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        exact Finset.sum_comm
  rw [off_short_actual_finite_row_expand_ports]
  rw [←neg_mul]
  let ports (a b : ℕ) := (degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).attach.filter
    (fun p=>p.val∈offShortCleanLocalPorts N d a b G)
  let H a b p u := ∑ k∈range (J+1),I a b k (offShortActualLocalPivot N d a b G p) u
  trans -q * (∫ u in (0:ℝ)..S, ∑ a∈range (L+1),∑ b∈range (L+1),∑ p∈ports a b,H a b p u)
  · exact congrArg (fun z:ℝ => -q*z) (intervalIntegral.integral_congr (fun u _=>hPoint u))
  have hH (a b : ℕ) (p) : Continuous (H a b p) := by
    unfold H
    exact continuous_finset_sum _ (fun k _=>hI a b k _)
  rw [intervalIntegral.integral_finset_sum, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro a _
    rw [intervalIntegral.integral_finset_sum, Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro b _
      rw [intervalIntegral.integral_finset_sum, Finset.mul_sum]
      · apply Finset.sum_congr rfl
        intro p _
        exact (off_short_actual_relaxed_port_beta_kernel N d a b J G e p h hh).symm
      · exact fun p _=>(hH a b p).intervalIntegrable _ _
    · exact fun b _=>(continuous_finset_sum _ (fun p _=>hH a b p)).intervalIntegrable _ _
  · exact fun a _=>(continuous_finset_sum _ (fun b _=>continuous_finset_sum _ (fun p _=>hH a b p))).intervalIntegrable _ _

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
