module

public import Response.Regular.PairedSlots
public import Response.Regular.DiscountedEmbeddings
@[expose] public section

noncomputable section
namespace Response.Regular
variable {ι A B Γ Δ D : Type*} [Fintype ι] [DecidableEq A] [DecidableEq B]
variable {R : PinRule ι A Γ} {S : PinRule ι B Δ}

def selectionBlock (V : PinView R) (W : PinView S) (I : Finset A) (J : Finset B) :=
  (R.states ×ˢ S.states).filter fun x => V.selected x.1 = I ∧ W.selected x.2 = J

theorem recover_pair (V : PinView R) (W : PinView S) (I : Finset A) (J : Finset B) :
    Set.InjOn (pairedSlots V W) (selectionBlock V W I J) := by
  intro x xh y yh e
  obtain ⟨i,j⟩ := (Finset.mem_filter.mp xh).2
  obtain ⟨u,v⟩ := (Finset.mem_filter.mp yh).2
  exact Prod.ext (V.recover _ _ (i.trans u.symm) (funext fun k => congrArg Prod.fst (congrFun e k)))
    (W.recover _ _ (j.trans v.symm) (funext fun k => congrArg Prod.snd (congrFun e k)))

variable [Fintype A] [Fintype B] [Fintype D]

def chargedSite (π : D → A) (σ : D → B) (I : Finset A) (J : Finset B)
    (f : D → Bool → Bool → ℝ) (M : ℝ) :=
  ∑ t, |fiber (slotStamp π σ I J) (stampMass π σ I J f) t| / M^(pinArity t)

theorem discounted_site_sum [DecidableEq ι]
    (V : PinView R) (W : PinView S) (I : Finset A) (J : Finset B)
    (π : D → A) (σ : D → B) (f : ι → D → Bool → Bool → ℝ) {M : ℝ} (hm : 1 ≤ M) :
    (∑ x ∈ selectionBlock V W I J, ∏ i, |siteSum R S π σ f x.1 x.2 i|) ≤
      M^(I.card+J.card) * ∏ i, chargedSite π σ I J (f i) M := by
  let k := fun i t => |fiber (slotStamp π σ I J) (stampMass π σ I J (f i)) t|
  have sub (x) (h : x ∈ selectionBlock V W I J) :
      (∑ i, pinArity (pairedSlots V W x i)) ≤ I.card+J.card := by
    obtain ⟨r,s⟩ := (Finset.mem_filter.mp h).2
    rw [← r,← s]
    exact paired_slots_limit V W x
  refine le_trans ?_ (discounted_embeddings _ _ (recover_pair V W I J)
    (fun _ t => pinArity t) _ sub k (fun i t => abs_nonneg _) hm)
  refine le_of_eq (Finset.sum_congr rfl fun x h => Finset.prod_congr rfl fun i _ => ?_)
  obtain ⟨r,s⟩ := (Finset.mem_filter.mp h).2
  rw [site_as_fiber V W π σ f x.1 x.2 i,r,s]

end Response.Regular
