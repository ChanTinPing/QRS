module

public import TrueFourCycleForwardTrueLowSquare
@[expose] public section

/-! A bounded row can hide only a bounded number of choices of the
second discrepant edge in the same initial host triangle. Pair
moments may therefore throw out diagonal or jointly incident root
pairs before using the two-seed clean catalogue. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def forwardBadPartner (offers : Finset Offer) (e : Edge) : Finset Edge :=
  insert e ((incidence offers e).biUnion (fun T => (faceEdges T).erase e))

theorem forwardBadPartner_mem (offers : Finset Offer) (e f : Edge) :
    f∈forwardBadPartner offers e ↔
      f=e ∨ ∃ T∈offers,e∈faceEdges T ∧ f∈faceEdges T := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with he|h
    · exact Or.inl he
    · obtain ⟨T,hT,hF⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hO,hE⟩ := Finset.mem_filter.mp hT
      exact Or.inr ⟨T,hO,hE,(Finset.mem_erase.mp hF).2⟩
  · intro hf
    rcases hf with rfl|⟨T,hO,hE,hF⟩
    · exact Finset.mem_insert_self _ _
    · by_cases he : f=e
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨T,Finset.mem_filter.mpr ⟨hO,hE⟩,Finset.mem_erase.mpr ⟨he,hF⟩⟩)

theorem forwardBadPartner_card (offers : Finset Offer) (B : ℕ)
    (hRows : ∀ e,(incidence offers e).card≤B) (e : Edge) :
    (forwardBadPartner offers e).card≤1+2*B := by
  classical
  calc
    _ ≤ ((incidence offers e).biUnion (fun T => (faceEdges T).erase e)).card+1 :=
      Finset.card_insert_le _ _
    _ ≤ (∑ T∈incidence offers e,((faceEdges T).erase e).card)+1 :=
      Nat.add_le_add_right Finset.card_biUnion_le _
    _ = 2*(incidence offers e).card+1 := by
      congr 1
      calc
        _ = ∑ _∈incidence offers e,2 := by
          apply Finset.sum_congr rfl
          intro T ht
          have hE := (Finset.mem_filter.mp ht).2
          have hEr := Finset.card_erase_add_one hE
          rw [faceEdges_card] at hEr
          omega
        _ = _ := by simp [Nat.mul_comm]
    _ ≤ _ := by have h := hRows e; omega

theorem independent_forward_pair_seed_enabled
    (offers : Finset Offer) {e f : Edge} (h : f∉forwardBadPartner offers e) :
    ∀ T∈offers,enabled {e,f} T=true := by
  intro T hT
  have hNot := (forwardBadPartner_mem offers e f).not.mp h
  have hConf : ¬(e∈faceEdges T ∧ f∈faceEdges T) := fun hh => hNot (Or.inr ⟨T,hT,hh⟩)
  unfold enabled
  apply decide_eq_true
  have hBound : (faceEdges T∩{e,f}).card≤1 := by
    by_cases he : e∈faceEdges T
    · have hf : f∉faceEdges T := fun hf => hConf ⟨he,hf⟩
      refine (Finset.card_le_card (show faceEdges T∩{e,f}⊆{e} from ?_)).trans_eq (by simp)
      intro t ht
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp ht).2 with rfl|h'
      · exact Finset.mem_singleton_self _
      · obtain rfl := Finset.mem_singleton.mp h'
        exact (hf (Finset.mem_inter.mp ht).1).elim
    · refine (Finset.card_le_card (show faceEdges T∩{e,f}⊆{f} from ?_)).trans_eq (by simp)
      intro t ht
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp ht).2 with rfl|h'
      · exact (he (Finset.mem_inter.mp ht).1).elim
      · exact h'
  omega

theorem forward_good_pairs_control_square
    (offers : Finset Offer) (B : ℕ) (hRows : ∀ e,(incidence offers e).card≤B) (S : Finset Edge) :
    (S.card:ℝ)^2≤2*((((S×ˢS).filter
      (fun ef => ef.2∉forwardBadPartner offers ef.1)).card : ℕ):ℝ)+((1+2*B:ℕ):ℝ)^2 := by
  classical
  let K := 1+2*B
  let all := S×ˢS
  let good := all.filter (fun ef => ef.2∉forwardBadPartner offers ef.1)
  let bad := all.filter (fun ef => ef.2∈forwardBadPartner offers ef.1)
  have hAll : good.card+bad.card=S.card^2 := by
    have h := Finset.filter_card_add_filter_neg_card_eq_card
      (s:=all) (p:=fun ef : Edge×Edge => ef.2∈forwardBadPartner offers ef.1)
    change bad.card+good.card=all.card at h
    change bad.card+good.card=(S×ˢS).card at h
    rw [Finset.card_product] at h
    rw [pow_two]
    exact (Nat.add_comm _ _).trans h
  have hSub : bad⊆S.biUnion (fun e => ({e} : Finset Edge) ×ˢ forwardBadPartner offers e) := by
    intro p hp
    obtain ⟨hP,hF⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨p.1,(Finset.mem_product.mp hP).1,
      Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,hF⟩⟩
  have hBad : bad.card≤S.card*K := by
    calc
      _ ≤ (S.biUnion (fun e => ({e} : Finset Edge) ×ˢ forwardBadPartner offers e)).card :=
        Finset.card_le_card hSub
      _ ≤ ∑ e∈S,(({e} : Finset Edge) ×ˢ forwardBadPartner offers e).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _∈S,K := by
        apply Finset.sum_le_sum
        intro e _
        simpa only [Finset.card_product,Finset.card_singleton,one_mul] using
          forwardBadPartner_card offers B hRows e
      _ = _ := by simp
  have hR : (good.card:ℝ)+(bad.card:ℝ)=(S.card:ℝ)^2 := by exact_mod_cast hAll
  have hL : (bad.card:ℝ)≤(S.card:ℝ)*(K:ℝ) := by exact_mod_cast hBad
  change (S.card:ℝ)^2≤2*(good.card:ℝ)+(K:ℝ)^2
  nlinarith [sq_nonneg ((S.card:ℝ)-(K:ℝ))]

end
end JSP960.TrueFourCycle
