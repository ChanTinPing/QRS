module

public import CriticalQueryOrderedShuffling
public import CriticalQueryOrderedTruePop
@[expose] public section

/-! Exact fresh-pop likelihood on the actually ordered physical
scheduler. Conditional on the revealed ordered children, the
unseen retained vertices remain the original uniform residual
slice. Randomizing siblings does not change that posterior. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem ordered_payload_injective {W : ℕ} (m : Fin (W+3)) :
    Function.Injective (orderedChildPayload (V:=V) m) := by
  intro a b h
  have hs := Sum.inl.inj (Option.some.inj h)
  exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2

theorem ordered_child_fiber_payload_mass (B : Finset V) {W : ℕ}
    (m : Fin (W+3)) (hB : m.val≤B.card) (w : Path (Option V) m.val) :
    (physicalOrderedChildFiber B m hB).mass (orderedChildPayload m w)=
      (trueUniformOrderedDraw m.val B hB).mass w := by
  classical
  change (∑ t,if orderedChildPayload m t=orderedChildPayload m w then
    (trueUniformOrderedDraw m.val B hB).mass t else 0)=_
  simp only [(ordered_payload_injective m).eq_iff,sum_ite_eq',mem_univ,if_true]

theorem ordered_actual_pop_count_mass_choose
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) (x : V) (U : Finset V)
    (k : ℕ) (hk : k≤U.card) (m : Fin (W+3))
    (hCap : (hostHits G x U).card≤W+2)
    (hmB : m.val≤(hostHits G x U).card)
    (hmk : m.val≤k) (hR : k-m.val≤(U\hostHits G x U).card) :
    let B := hostHits G x U
    (orderedActualCount G W (.pop x U k hk)).mass (some m)=
      (((B.powersetCard m.val).card:ℝ)*(((U\B).powersetCard (k-m.val)).card:ℝ)/(U.powersetCard k).card) := by
  dsimp only
  let B := hostHits G x U
  let Q := trueReadSubset U k hk B
  change (mapLaw (arrivalLaw G (.pop x U k hk)) (integerArrival W)).mass (some m)=_
  rw [integer_pop_emission_exact,map_comp_law]
  have H (S : Finset V) : (some (offspringCountWindow W (S∩B)) : IntegerAction W)=some m ↔
      (S∩B).card=m.val := by
    simp only [Option.some.injEq,Fin.ext_iff,offspringCountWindow]
    rw [Nat.min_eq_right ((card_le_card inter_subset_right).trans hCap)]
  have hL (Q : FiniteLaw (Finset V)) : (mapLaw Q (fun C=>(some (offspringCountWindow W C) : IntegerAction W))).mass (some m)=
      pathMean Q (fun C=>if some (offspringCountWindow W C)=some m then 1 else 0) := by
    unfold pathMean
    simp only [mapLaw,pushMass,FiniteLaw.mass,mul_ite,mul_one,mul_zero]
  change (mapLaw Q (fun C=>(some (offspringCountWindow W C) : IntegerAction W))).mass (some m)=_
  rw [hL]
  have hEq :
      pathMean Q (fun C=>if (some (offspringCountWindow W C) : IntegerAction W)=some m then 1 else 0)=
      pathMean Q (fun C=>if C.card=m.val then 1 else 0) := by
    unfold Q trueReadSubset
    rw [pathMean_mapLaw,pathMean_mapLaw]
    simp only [Function.comp_def,H]
  rw [hEq]
  have H' := true_read_exact_count_factor U B k m.val hk (filter_subset _ _) hmB hmk hR (fun _=>1)
  change _ = _ at *
  simpa only [Q,pathMean,mul_one,FiniteLaw.total] using H'

theorem ordered_actual_pop_atom_with_fresh_posterior
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) (x : V) (U : Finset V)
    (k : ℕ) (hk : k≤U.card) (m : Fin (W+3)) (w : Path (Option V) m.val)
    (hCap : (hostHits G x U).card≤W+2)
    (hAd : orderedDrawAdmissible (hostHits G x U) m.val w)
    (hmk : m.val≤k) (hR : k-m.val≤(U\hostHits G x U).card)
    (f : Finset V→ℝ) :
    let B := hostHits G x U
    let H := drawnOrderFinset m.val w
    let hH : m.val≤H.card := by
      obtain ⟨hN,hL,_⟩:=ordered_draw_admissible_geometry _ _ _ hAd
      change m.val≤(drawnOrderFinset m.val w).card
      rw [drawnOrderFinset_eq_list,List.toFinset_card_of_nodup hN,hL]
    sliceMean U k (fun S=>if S∩B=H then
      (trueUniformOrderedDraw m.val H hH).mass w*f (S\B) else 0)=
      (orderedActualStep G W (.pop x U k hk)).mass (some m,orderedChildPayload m w)*
        sliceMean (U\B) (k-m.val) f := by
  dsimp only
  let B := hostHits G x U
  let H := drawnOrderFinset m.val w
  obtain ⟨hN,hLen,hHB⟩:=ordered_draw_admissible_geometry _ _ _ hAd
  have hCard : H.card=m.val := by
    rw [show H=(drawnOrderList m.val w).toFinset from drawnOrderFinset_eq_list _ _,
      List.toFinset_card_of_nodup hN,hLen]
  have hmB : m.val≤B.card := hCard ▸ card_le_card hHB
  let g : ℝ := (trueUniformOrderedDraw m.val H hCard.ge).mass w
  have hShift : sliceMean U k (fun S=>if S∩B=H then g*f (S\B) else 0)=
      g*sliceMean U k (fun S=>if S∩B=H then f (S\B) else 0) := by
    rw [←sliceMean_smul]
    apply congrArg (sliceMean U k)
    funext S
    by_cases hs : S∩B=H <;> simp [hs]
  change sliceMean U k (fun S=>if S∩B=H then g*f (S\B) else 0)=_
  rw [hShift,sliceMean_batch U B H k (filter_subset _ _) hHB (hCard.trans_le hmk) hk
    (by simpa only [hCard] using hR),hCard]
  unfold orderedActualStep orderedCursorUpdate
  change _=(orderedActualCount G W (.pop x U k hk)).mass (some m)*
    (if h : m.val≤B.card then physicalOrderedChildFiber B m h else dummy none).mass (orderedChildPayload m w)*
    sliceMean (U\B) (k-m.val) f
  rw [dif_pos hmB,ordered_child_fiber_payload_mass,
    ordered_actual_pop_count_mass_choose G W x U k hk m hCap hmB hmk hR]
  have hAtom := ordered_draw_chosen_set_atom B H m.val hmB
    (mem_powersetCard.mpr ⟨hHB,hCard⟩) w rfl
  simp only [hAtom,retainedSliceLaw,if_pos (mem_powersetCard.mpr ⟨hHB,hCard⟩)]
  have hB0 : ((B.powersetCard m.val).card:ℝ)≠0 := by
    rw [card_powersetCard]
    exact_mod_cast (Nat.choose_pos hmB).ne'
  have hChoose : ((B.card.choose m.val):ℝ)≠0 := by
    exact_mod_cast (Nat.choose_pos hmB).ne'
  have hIf : H⊆B ∧ H.card=m.val := ⟨hHB,hCard⟩
  simp only [mem_powersetCard,if_pos hIf,card_powersetCard]
  change g * ((((U\B).card.choose (k-m.val):ℕ):ℝ)/(U.card.choose k:ℕ) *
      sliceMean (U\B) (k-m.val) f) =
    ((B.card.choose m.val:ℕ):ℝ)*((U\B).card.choose (k-m.val):ℕ)/(U.card.choose k:ℕ)*
      (1/(B.card.choose m.val:ℕ)*g)*sliceMean (U\B) (k-m.val) f
  have hTop : ((U.card.choose k):ℝ)≠0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  field_simp [hChoose,hTop]; ring

#print axioms ordered_actual_pop_atom_with_fresh_posterior
end
end JSP960.CriticalQuery.FixedSample

