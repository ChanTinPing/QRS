module

public import BookSingleSurvivalGlobalRankLaw
@[expose] public section

/-! # Prefix transcript jointly with the terminal graph -/
namespace JSP960.BookSingleSurvival.JointRankLaw
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.RemovalPriorityLaw
open JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival
open PrefixMixture HistoryExpectation RankPermutation GlobalRankLaw Catalog
open scoped BigOperators
set_option maxHeartbeats 1000000
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- Scan only accepted offers, padding a genuinely terminated prefix
with the same `none` convention as PrefixMixture.prefixLaw. -/
def acceptedTrace : (k : ℕ) → List Offer → PrefixTrace k
  | 0,_ => ()
  | k+1,[] => ⟨none,acceptedTrace k []⟩
  | k+1,a::as => ⟨some a,acceptedTrace k as⟩

def orderMean (book : List Offer) (g : Graph) (hist : List Offer)
    (q : List Offer → ℝ) : ℝ :=
  (∑ order ∈ historyFiber book g hist,q order)/(historyFiber book g hist).card

theorem orderMean_congr (book : List Offer) (g : Graph) (hist : List Offer)
    (q r : List Offer → ℝ) (h : ∀ w ∈ historyFiber book g hist, q w = r w) :
    orderMean book g hist q = orderMean book g hist r := by
  unfold orderMean
  rw [Finset.sum_congr rfl h]

theorem orderMean_step (book : List Offer) (hb : book.Nodup) (g : Graph) (hg : g.Nodup)
    (hist : List Offer) (hLive : (liveOffers book (replay g hist)).Nonempty)
    (q : List Offer → ℝ) :
    orderMean book g hist q =
      (∑ t ∈ liveOffers book (replay g hist), orderMean book g (hist++[t]) q) /
        (liveOffers book (replay g hist)).card := by
  let V := liveOffers book (replay g hist)
  let B := historyFiber book g hist
  let F (t : Offer) := historyFiber book g (hist++[t])
  let N (t : Offer) := ∑ order ∈ F t, q order
  have hh (t : Offer) (ht : t ∈ V) : (B.card:ℝ) = (V.card:ℝ)*((F t).card:ℝ) := by
    have h := nextAfter_card_mul_eq_history book hb g hg hist ht
    rw [←historyFiber_snoc] at h
    exact_mod_cast h.symm
  have he : ∑ order ∈ B, q order = ∑ t ∈ V, N t := by
    change (∑ order ∈ historyFiber book g hist, _) = _
    rw [←history_partition book g hg hist hLive,Finset.sum_biUnion (child_history_disjoint book g hist)]
  change (∑ order ∈ B, _)/(B.card:ℝ) = (∑ t ∈ V, N t/((F t).card:ℝ))/(V.card:ℝ)
  rw [he, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [hh t ht,div_div,mul_comm]

theorem accepted_tail_child (book : List Offer) (g : Graph) (hist : List Offer)
    (t : Offer) (w : List Offer) (h : w ∈ historyFiber book g (hist++[t])) :
    (scan g w).2.drop hist.length = t :: (scan g w).2.drop (hist++[t]).length := by
  have hTake := (local_mem_history.mp h).2
  have hPart := List.take_append_drop (hist++[t]).length (scan g w).2
  rw [hTake] at hPart
  have he := congrArg (List.drop hist.length) hPart
  simp only [List.append_assoc,List.drop_left] at he
  exact he.symm

theorem accepted_tail_dead (book : List Offer) (g : Graph) (hist w : List Offer)
    (hLive : ¬(liveOffers book (replay g hist)).Nonempty)
    (h : w ∈ historyFiber book g hist) : (scan g w).2.drop hist.length = [] := by
  obtain ⟨hp,hh⟩ := local_mem_history.mp h
  have hl : (scan g w).2.length ≤ hist.length := by
    by_contra! hs
    let t := (scan g w).2[hist.length]'hs
    have hTake : (scan g w).2.take (hist.length+1) = hist++[t] := by
      rw [List.take_succ_eq_append_getElem hs,hh]
    have ht := nextAfter_support ((nextAfter_scan g hist t w).mpr hTake)
    exact hLive ⟨t,local_live_iff.mpr ⟨hp.mem_iff.mp ht.1,ht.2⟩⟩
  exact List.drop_eq_nil_of_le hl

/-- Conditional on the enlarged accepted transcript, the unseen
global ranking gives precisely the direct finite greedy suffix. The
test may correlate the prefix labels with any terminal observable. -/
theorem conditional_joint_mean (book : List Offer) (hb : book.Nodup) (g : Graph) (hg : g.Nodup)
    (n steps : ℕ) (hist : List Offer) (hHist : (historyFiber book g hist).Nonempty)
    (hn : (replay g hist).length ≤ n) (q : PrefixTrace steps → Graph → ℝ) :
    orderMean book g hist (fun w => q (acceptedTrace steps ((scan g w).2.drop hist.length)) (scan g w).1) =
      mean (prefixLaw book.toFinset steps (replay g hist))
        (fun w => greedyMean book.toFinset (q w) n (host (replay g hist) w)) := by
  induction steps generalizing hist with
  | zero =>
    simp only [acceptedTrace,host,prefixLaw,mean,one_mul]
    refine (fiberMean_eq_greedy book hb g hg (q ()) n hist hHist hn).trans ?_
    exact (Finset.sum_singleton
      (fun w : PrefixTrace 0 => greedyMean book.toFinset (q w) n (replay g hist))
      (show PrefixTrace 0 from ())).symm
  | succ k ih =>
    let G := replay g hist
    let T := book.toFinset
    let qf (a : Option Offer) (w : PrefixTrace k) : ℝ :=
      greedyMean T (q (⟨a,w⟩ : PrefixTrace (k+1))) n (host (advance G a) w)
    change _ = mean (compoundLaw (liveChoice T G) (fun a => prefixLaw T k (advance G a))) (fun x => qf x.1 x.2)
    rw [compound_mean _ _ qf,liveChoice_mean]
    by_cases hLive : (liveOffers book G).Nonempty
    · have hT := live_roster_list book G
      rw [←hT,ite_eq_left hLive,orderMean_step book hb g hg hist hLive]
      apply congrArg (fun x : ℝ => x / _)
      apply Finset.sum_congr rfl
      intro t ht
      have hf := child_nonempty book hb g hg hist hHist t ht
      have hh := remove_strict_length (local_live_iff.mp ht).2
      have hN : (replay g (hist++[t])).length ≤ n := by
        rw [graph_replay_append]
        exact hh.le.trans hn
      calc
        _ = orderMean book g (hist++[t])
            (fun w => q ⟨some t,acceptedTrace k ((scan g w).2.drop (hist++[t]).length)⟩ (scan g w).1) := by
          apply orderMean_congr
          intro w hw
          rw [accepted_tail_child book g hist t w hw,acceptedTrace]
        _ = _ := by
          have he := ih (hist++[t]) hf hN (fun w => q ⟨some t,w⟩)
          rw [graph_replay_append] at he
          exact he
    · have hT := live_roster_list book G
      rw [←hT,ite_eq_right hLive]
      have he := ih hist hHist hn (fun w => q ⟨none,w⟩)
      change _ = mean (prefixLaw T k G) (fun w => greedyMean T (q ⟨none,w⟩) n (host G w))
      rw [←he]
      apply orderMean_congr
      intro w hw
      rw [accepted_tail_dead book g hist w hLive hw,acceptedTrace]
theorem rankOutcome_orderMean {m : ℕ} {os : List Offer}
    (e : Fin m ≃ OfferType os) (hos : os.Nodup) (g : Graph) (q : List Offer → ℝ) :
    mean (rankOutcomeLaw e) (fun r => q (rankList r)) = orderMean os g [] q := by
  classical
  let P := rankOutcomeLaw e
  let X := P.outcomes
  let H := historyFiber os g []
  have hm (r : Fin m ≃ OfferType os) : r ∈ X := by
    change r ∈ (rankOutcomeLaw e).outcomes
    simp only [rankOutcomeLaw,Finset.mem_univ]
  have hSurj (w : List Offer) (hw : w ∈ H) :
      ∃ r : Fin m ≃ OfferType os, ∃ _ : r ∈ X, rankList r = w := by
    obtain ⟨r,hr⟩ := rankList_surj_fiber e hos g w hw
    exact ⟨r,hm r,hr⟩
  have hInj (r : Fin m ≃ OfferType os) (_ : r ∈ X) (s : Fin m ≃ OfferType os) (_ : s ∈ X) :
      rankList r = rankList s → r=s := fun h => rankList_injective h
  have hCard := Finset.card_bij (s:=X) (t:=H) (fun r _ => rankList r)
    (fun r _ => rankList_mem_fiber hos g r) hInj hSurj
  have hX : (X.card:ℝ) = (m.factorial:ℝ) := by
    have ht := P.total
    change (∑ _ ∈ X,(m.factorial:ℝ)⁻¹)=1 at ht
    rw [Finset.sum_const,nsmul_eq_mul] at ht
    have hmz : (m.factorial:ℝ) ≠ 0 := by positivity
    calc
      _ = (X.card:ℝ)*(m.factorial:ℝ)⁻¹*(m.factorial:ℝ) := by field_simp
      _ = _ := by rw [ht,one_mul]
  have hS : (∑ r ∈ X, q (rankList r)) =
      ∑ order ∈ H, q order :=
    Finset.sum_bij (s:=X) (t:=H) (fun r _ => rankList r)
      (fun r _ => rankList_mem_fiber hos g r) hInj hSurj (fun _ _ => rfl)
  calc
    _ = (m.factorial:ℝ)⁻¹ * ∑ r ∈ X, q (rankList r) := by
      exact (Finset.mul_sum X (fun r => q (rankList r)) _).symm
    _ = _ := by
      change _ = (∑ order ∈ H, q order)/(H.card:ℝ)
      rw [hS,←hCard,hX,div_eq_inv_mul]

/-- Exact equality of all observables of the accepted prefix and
terminal graph, not just of the terminal marginal. Neither side
observes raw rejected-offer priorities. -/
theorem mixed_joint_mean_eq_one_rank (T : Finset Offer) (steps : ℕ)
    (g : Graph) (hg : g.Nodup) (q : PrefixTrace steps → Graph → ℝ)
    {m : ℕ} (e : Fin m ≃ OfferType T.toList) :
    mean (mixedLaw T steps g) (fun x => q x.1 (suffixTerminal T (host g x.1) x.2)) =
      mean (rankOutcomeLaw e) (fun r =>
        q (acceptedTrace steps (scan g (rankList r)).2) (terminalGraph g Subtype.val r)) := by
  rw [mixedLaw,compound_mean (prefixLaw T steps g)
    (fun w => suffixLaw T (host g w)) (fun w r => q w (suffixTerminal T (host g w) r))]
  calc
    _ = mean (prefixLaw T steps g) (fun w => greedyMean T (q w) g.length (host g w)) := by
      unfold mean
      apply Finset.sum_congr rfl
      intro w _
      exact congrArg (fun z : ℝ => (prefixLaw T steps g).weight w * z)
        (suffix_mean_eq_greedy T _ (host_nodup g hg w) (q w) _ (host_length g w))
    _ = orderMean T.toList g [] (fun w => q (acceptedTrace steps (scan g w).2) (scan g w).1) := by
      have hh := conditional_joint_mean T.toList (Finset.nodup_toList _) g hg g.length
        steps [] (root_history_nonempty T.toList g) (by exact le_rfl) q
      have hT : T.toList.toFinset = T := by ext z; simp
      simpa only [List.length_nil,List.drop_zero,replay,hT] using hh.symm
    _ = _ := (rankOutcome_orderMean e (Finset.nodup_toList _) g _).symm

theorem mixed_joint_probability_eq_one_rank (T : Finset Offer) (steps : ℕ)
    (g : Graph) (hg : g.Nodup) (q : PrefixTrace steps → Graph → Bool)
    {m : ℕ} (e : Fin m ≃ OfferType T.toList) :
    prob (mixedLaw T steps g) (fun x => q x.1 (suffixTerminal T (host g x.1) x.2)) =
      prob (rankOutcomeLaw e) (fun r =>
        q (acceptedTrace steps (scan g (rankList r)).2) (terminalGraph g Subtype.val r)) :=
  mixed_joint_mean_eq_one_rank T steps g hg (fun w G => bit (q w G)) e


end
end JSP960.BookSingleSurvival.JointRankLaw

