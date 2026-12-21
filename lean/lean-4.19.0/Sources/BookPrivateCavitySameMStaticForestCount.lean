module

public import BookPrivateCavitySameMStaticForestRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

def forestAttachmentRoster (N : V→Finset V) :
    List ℕ→Finset V→Finset (List (List V))
  | [],_ => {[]}
  | k::ks,S => (outwardAttachmentRoster N S k).biUnion (fun p=>
      (forestAttachmentRoster N ks (S∪p.tail.toFinset)).image (List.cons p))

theorem forestAttachmentRoster_count (N : V→Finset V) (d : ℕ)
    (hN : ∀ x,(N x).card≤d) (ks : List ℕ) (S : Finset V) :
    (forestAttachmentRoster N ks S).card≤(S.card+ks.sum)^ks.length*d^ks.sum := by
  induction ks generalizing S with
  | nil => simp [forestAttachmentRoster]
  | cons k ks ih =>
    let t := S.card+(k+ks.sum)
    have hS : S.card≤t := by unfold t; omega
    have hbound (p : List V) (hp : p∈outwardAttachmentRoster N S k) :
        ((forestAttachmentRoster N ks (S∪p.tail.toFinset)).image (List.cons p)).card≤t^ks.length*d^ks.sum := by
      apply Finset.card_image_le.trans
      have h := ih (S∪p.tail.toFinset)
      rw [outwardAttachment_growth N S k p hp] at h
      simpa [t,Nat.add_assoc] using h
    simp only [forestAttachmentRoster,List.length_cons,List.sum_cons]
    calc
      _ ≤ ∑ p∈outwardAttachmentRoster N S k,
          ((forestAttachmentRoster N ks (S∪p.tail.toFinset)).image (List.cons p)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _p∈outwardAttachmentRoster N S k,t^ks.length*d^ks.sum :=
        Finset.sum_le_sum hbound
      _ = (outwardAttachmentRoster N S k).card*(t^ks.length*d^ks.sum) := by simp [nsmul_eq_mul]
      _ ≤ (t*d^k)*(t^ks.length*d^ks.sum) := by
        have h := (outwardAttachment_count N S d k hN).trans (Nat.mul_le_mul_right _ hS)
        exact Nat.mul_le_mul_right _ h
      _ = _ := by change _=t^(ks.length+1)*d^(k+ks.sum); rw [pow_succ,pow_add]; ring

end JSP960.BookPrivateCavity.SameM
