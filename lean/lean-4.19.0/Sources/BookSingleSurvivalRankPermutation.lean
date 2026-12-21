module

public import BookSingleSurvivalHistoryExpectation
@[expose] public section

/-! # The finite rank outcome space and uniform permutations are identical -/
namespace JSP960.BookSingleSurvival.RankPermutation
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.RemovalPriorityLaw
open JSP960.CodegreeMomentAssembly PrefixMixture HistoryExpectation Catalog
open scoped BigOperators
set_option maxHeartbeats 250000
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def rankList {m : ℕ} {os : List Offer} (r : Fin m ≃ OfferType os) : List Offer :=
  List.ofFn (fun i => (r i).1)

theorem rankList_mem_fiber {m : ℕ} {os : List Offer} (hos : os.Nodup)
    (g : Graph) (r : Fin m ≃ OfferType os) : rankList r ∈ historyFiber os g [] := by
  apply local_mem_history.mpr
  refine ⟨(List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr (Subtype.val_injective.comp r.injective)) hos).mpr ?_,by simp⟩
  intro x
  constructor
  · intro h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    rw [←hi]
    exact List.mem_toFinset.mp (r i).2
  · intro h
    let y : OfferType os := ⟨x,List.mem_toFinset.mpr h⟩
    exact List.mem_ofFn.mpr ⟨r.symm y,by simp [y]⟩

theorem rankList_injective {m : ℕ} {os : List Offer} :
    Function.Injective (rankList (m:=m) (os:=os)) := by
  intro r s h
  apply Equiv.ext
  intro j
  apply Subtype.ext
  have h' := congrArg (fun l : List Offer => l[j.1]?) h
  simpa [rankList,j.isLt] using h'

theorem rankList_surj_fiber {m : ℕ} {os : List Offer} (e : Fin m ≃ OfferType os)
    (hos : os.Nodup) (g : Graph) (order : List Offer) (ho : order ∈ historyFiber os g []) :
    ∃ r : Fin m ≃ OfferType os, rankList r = order := by
  have hp := (local_mem_history.mp ho).1
  have hm : m = order.length := by
    calc
      m = Fintype.card (OfferType os) := by simpa only [Fintype.card_fin] using Fintype.card_congr e
      _ = os.toFinset.card := Fintype.card_coe _
      _ = os.length := List.toFinset_card_of_nodup hos
      _ = order.length := hp.length_eq.symm
  let f (i : Fin m) : OfferType os := ⟨order.get (Fin.cast hm i),
    List.mem_toFinset.mpr (hp.mem_iff.mp (List.get_mem _ _))⟩
  have fi : Function.Injective f := by
    intro i j hij
    apply (Fin.cast_injective hm)
    apply (hp.nodup_iff.mpr hos).get_inj_iff.mp
    exact congrArg Subtype.val hij
  have fs : Function.Surjective f := by
    intro y
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (hp.mem_iff.mpr (List.mem_toFinset.mp y.2))
    refine ⟨Fin.cast hm.symm i,Subtype.ext ?_⟩
    dsimp [f]
    simpa using hi
  refine ⟨Equiv.ofBijective f ⟨fi,fs⟩,?_⟩
  apply List.ext_getElem
  · simpa [rankList] using hm
  · intro i hi₁ hi₂
    exact (List.getElem_ofFn (f := fun j => (f j).1) hi₁).trans (by rfl)



/-- No bias is introduced by replacing an actual uniform finite rank
with its induced list permutation: the push-forward mean is exact. -/
theorem rankOutcome_mean_eq_fiber {m : ℕ} {os : List Offer}
    (e : Fin m ≃ OfferType os) (hos : os.Nodup) (g : Graph) (q : Graph → ℝ) :
    mean (rankOutcomeLaw e) (fun r => q (terminalGraph g Subtype.val r)) = fiberMean os g [] q := by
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
  have hS : (∑ r ∈ X, q (terminalGraph g Subtype.val r)) =
      ∑ order ∈ H, q (scan g order).1 :=
    Finset.sum_bij (s:=X) (t:=H) (fun r _ => rankList r)
      (fun r _ => rankList_mem_fiber hos g r) hInj hSurj (fun _ _ => rfl)
  calc
    _ = (m.factorial:ℝ)⁻¹ * ∑ r ∈ X, q (terminalGraph g Subtype.val r) := by
      exact (Finset.mul_sum X (fun r => q (terminalGraph g Subtype.val r)) _).symm
    _ = _ := by
      change _ = (∑ order ∈ H, q (scan g order).1)/(H.card:ℝ)
      rw [hS,←hCard,hX,div_eq_inv_mul]

theorem rankOutcome_mean_eq_greedy {m : ℕ} {os : List Offer}
    (e : Fin m ≃ OfferType os) (hos : os.Nodup) (g : Graph) (hg : g.Nodup)
    (q : Graph → ℝ) (n : ℕ) (hn : g.length ≤ n) :
    mean (rankOutcomeLaw e) (fun r => q (terminalGraph g Subtype.val r)) =
      greedyMean os.toFinset q n g :=
  (rankOutcome_mean_eq_fiber e hos g q).trans
    (fiberMean_eq_greedy os hos g hg q n [] (root_history_nonempty os g) hn)

end
end JSP960.BookSingleSurvival.RankPermutation

