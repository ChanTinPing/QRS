module

public import TrueFourCycleMarginalEquation
@[expose] public section

/-! Global single-gate law directly on the actual physical marginals. -/
namespace JSP960.TrueFourCycle
open TerminalInvariants RemovalProcess RemovalTerminalLaw MeasureTheory Filter Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance : BEq Edge := instBEqOfDecidableEq
local instance (P : Prop) : Decidable P := Classical.propDecidable P

private theorem gate_on_orders_agree (L R : List Offer) (c d : Offer → ℝ)
    (hL : L.Nodup) (hR : R.Nodup) (hmem : ∀ u, u ∈ L ↔ u ∈ R)
    (hc : InjOn c {u | u ∈ L}) (hd : ∀ u ∈ R, d u = c u) (s : ℝ) :
    openedOrder L c s = openedOrder R d s := by
  have hi : InjOn d {u | u ∈ R} := by
    intro x hx y hy he
    change x ∈ R at hx
    change y ∈ R at hy
    exact hc ((hmem _).mpr hx) ((hmem _).mpr hy) (by simpa only [hd x hx, hd y hy] using he)
  have hP : (openedOrder L c s).Perm (openedOrder R d s) := by
    apply (List.perm_ext_iff_of_nodup (openedOrder_nodup hL c s)
      (openedOrder_nodup hR d s)).mpr
    intro u
    rw [mem_openedOrder,mem_openedOrder,hmem]
    exact ⟨fun ⟨h,h'⟩ => ⟨h, (hd _ h).symm ▸ h'⟩,
      fun ⟨h,h'⟩ => ⟨h, hd _ h ▸ h'⟩⟩
  let r (u v : Offer) : Prop := c u < c v ∨ u = v
  let : Std.Antisymm r := ⟨by
    intro u v huv hvu
    rcases huv with h | h
    · rcases hvu with h' | h'
      · exact (lt_asymm h h').elim
      · exact h'.symm
    · exact h⟩
  refine List.Perm.eq_of_pairwise' (r:=r) ?_ ?_ hP
  · exact (openedOrder_sorted hL c hc s).imp Or.inl
  · apply (openedOrder_sorted hR d hi s).imp_of_mem
    intro u v hu hv h
    have hu' : u ∈ R := (mem_openedOrder _ _ _ _).mp hu |>.1
    have hv' : v ∈ R := (mem_openedOrder _ _ _ _).mp hv |>.1
    exact Or.inl (by simpa only [hd u hu',hd v hv'] using h)

local notation "U₁" => BookPrivateCavity.clockMeasure

/-- Rejoining the genuine enabled process uses exactly the original
iid roster. In particular this is not a replacement of global deletion
by the private local omission. -/
theorem rawResourceMarginal_eq_on_integral (S : Finset Offer) (T : Offer) (hT : T ∈ S)
    (g : Graph) (e : Edge) (t : ℝ) :
    rawResourceMarginal S g e t =
      ∫ z, onSurvival (S.erase T).toList (rosterClock (S.erase T) z.1) T g e t z.2
        ∂((PriorityClockLaw.clockMeasure U₁).prod U₁) := by
  let B (z : (S.erase T → ℝ) × ℝ) :=
    onSurvival (S.erase T).toList (rosterClock (S.erase T) z.1) T g e t z.2
  have hB : Measurable B := measurable_onSurvival_joint (S.erase T) T g e t
  let μ : Measure (S → ℝ) := PriorityClockLaw.clockMeasure U₁
  let : NullSingletonClass U₁ := by unfold BookPrivateCavity.clockMeasure; infer_instance
  have ha : ∀ᵐ x ∂μ, offSurvival S.toList (rosterClock S x) g e t =
      B (splitGateCoordinate S T hT x) := by
    filter_upwards [PriorityClockLaw.ae_injective (I:=↥S) U₁] with x hx
    let z := splitGateCoordinate S T hT x
    let A := S.erase T
    have hm (u : Offer) : u ∈ S.toList ↔ u ∈ T :: A.toList := by
      simp only [Finset.mem_toList,List.mem_cons,A,Finset.mem_erase]
      exact ⟨fun h => if hu : u = T then Or.inl hu else Or.inr ⟨hu,h⟩,
        fun h => h.elim (fun hu => hu.symm ▸ hT) And.right⟩
    have hi : InjOn (rosterClock S x) {u | u ∈ S.toList} := by
      intro u hu v hv he
      have hu' := Finset.mem_toList.mp hu
      have hv' := Finset.mem_toList.mp hv
      exact congrArg Subtype.val (hx (by simpa only [rosterClock,dite_eq_left hu',dite_eq_left hv'] using he))
    have hN : (T :: A.toList).Nodup :=
      List.nodup_cons.mpr ⟨by simp [A],Finset.nodup_toList A⟩
    have hE := gate_on_orders_agree S.toList (T :: A.toList) (rosterClock S x)
      (gateClock (rosterClock A z.1) T z.2) (Finset.nodup_toList S) hN hm hi
      (fun u hu => gateClock_split_eq S T hT x u (Finset.mem_toList.mp ((hm u).mpr hu))) t
    unfold offSurvival B onSurvival
    rw [hE]
  unfold rawResourceMarginal
  rw [integral_congr_ae ha]
  exact (measurePreserving_splitGateCoordinate U₁ S T hT).integral_comp
    (splitGateCoordinate S T hT).measurableEmbedding B

def rawGateMixedMean (S : Finset Offer) (T : Offer) (g : Graph) (e : Edge)
    (t s : ℝ) : ℝ :=
  ∫ x, offMixedSurvival S.toList (rosterClock S x) T g e t s
    ∂(PriorityClockLaw.clockMeasure U₁)

/-- Exact mixed-time forcing as a difference of real marginals on
two explicit physical offer sets, one with just T globally disabled. -/
theorem actual_single_gate_residual (S : Finset Offer) (T : Offer) (hT : T ∈ S)
    (g : Graph) (hg : g.Nodup) {e : Edge} (he : e ∈ T.edges) {t : ℝ} (ht : t ≤ 1) :
    rawResourceMarginal (S.erase T) g e t - rawResourceMarginal S g e t =
      ∫ s in Ioc 0 t, rawGateMixedMean (S.erase T) T g e t s := by
  rw [rawResourceMarginal_eq_on_integral S T hT]
  exact uniform_gate_joint (S.erase T) T (by simp) g hg he ht

end
end JSP960.TrueFourCycle
