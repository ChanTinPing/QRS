module

public import CriticalQueryReferenceResidual
public import CriticalQueryMonotoneBernoulli
@[expose] public section

/-!
# A private occurrence field can be fully sampled in advance
An occurrence edge is addressed by its root-family and sequence of
chosen child labels, not by its physical unordered host edge. Thus
distinct occurrences, including two distinct children of the same
parent, refer to distinct independent coordinates. The fixed-transcript
cylinder law applies even when the addresses were chosen adaptively.
-/
namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem cylinder_mass (S : Finset E) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (w : E → Bool) :
    (∑ z : E→Bool, if ∀ a∈S, z a=w a then (bitField q hq0 hq1).mass z else 0) =
      ∏ a ∈ S, bernWeight q (w a) := by
  classical
  let weight := fun a : E => fun b : Bool =>
    if a∈S ∧ b ≠ w a then 0 else bernWeight q b
  have hh (z : E → Bool) :
    (if ∀ a∈S, z a=w a then (bitField q hq0 hq1).mass z else 0) =
      ∏ a, weight a (z a) := by
    by_cases h : ∀ a∈S, z a=w a
    · rw [if_pos h]
      apply prod_congr rfl
      intro a _
      have hn : ¬(a∈S ∧ z a ≠ w a) := fun h' => h'.2 (h a h'.1)
      simp [weight,hn]
    · rw [if_neg h]
      push_neg at h
      obtain ⟨a,ha,hn⟩ := h
      exact (prod_eq_zero (mem_univ a) (by simp [weight,ha,hn])).symm
  simp_rw [hh]
  rw [← Fintype.piFinset_univ, sum_prod_piFinset]
  have he : (univ : Finset E).filter (fun a => a∈S) = S := by ext a; simp
  nth_rw 1 [← he]
  rw [prod_filter]
  apply prod_congr rfl
  intro a _
  by_cases ha : a∈S
  · cases hw : w a <;> simp [Fintype.sum_bool,weight,ha,hw]
  · simp [Fintype.sum_bool,weight,ha,bernWeight]

theorem positive_witness_mass (S : Finset E) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ z : E→Bool, if ∀ a∈S, z a=true then (bitField q hq0 hq1).mass z else 0) = q^S.card := by
  rw [cylinder_mass S q hq0 hq1 (fun _ => true)]
  simp [bernWeight]

omit [Fintype E] [DecidableEq E] in
def addresses (ask : List Bool → E) (h : List Bool) : List Bool → List (E×Bool)
  | [] => []
  | b::bs => (ask h,b)::addresses ask (b::h) bs

omit [Fintype E] [DecidableEq E] in
def readField (ask : List Bool → E) (ω : E→Bool) (h : List Bool) : ℕ → List Bool
  | 0 => []
  | k+1 =>
    let b := ω (ask h)
    b::readField ask ω (b::h) k

omit [Fintype E] [DecidableEq E] in
theorem readField_iff_transcript (ask : List Bool → E) (ω : E→Bool)
    (h bs : List Bool) :
    readField ask ω h bs.length = bs ↔
      ∀ a ∈ addresses ask h bs, ω a.1=a.2 := by
  induction bs generalizing h with
  | nil => simp [readField,addresses]
  | cons b bs ih =>
    simp only [List.length_cons,readField,List.cons.injEq,addresses,List.mem_cons,Prod.forall]
    constructor
    · rintro ⟨hb,hr⟩ a c (hac | hac)
      · simpa only [(Prod.mk.inj hac).1,(Prod.mk.inj hac).2] using hb
      · rw [hb] at hr
        exact (ih (b::h)).mp hr (a,c) hac
    · intro hall
      have hb := hall (ask h) b (Or.inl rfl)
      refine ⟨hb,?_⟩
      rw [hb]
      exact (ih (b::h)).mpr fun z hz => hall z.1 z.2 (Or.inr hz)

/-- Pick any total bit assignment extending the requested answers (it exists
when requested addresses are distinct). The fixed history is then one exact
cylinder even when requests depend on all earlier answers. -/
theorem adaptive_read_transcript_mass (ask : List Bool → E) (h bs : List Bool)
    (w : E→Bool)
    (hw : ∀ a ∈ addresses ask h bs, w a.1=a.2)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ z : E→Bool, if readField ask z h bs.length=bs
      then (bitField q hq0 hq1).mass z else 0) =
      ∏ a ∈ ((addresses ask h bs).map Prod.fst).toFinset, bernWeight q (w a) := by
  let S := ((addresses ask h bs).map Prod.fst).toFinset
  have he (z : E→Bool) : readField ask z h bs.length=bs ↔ ∀ a∈S, z a=w a := by
    rw [readField_iff_transcript]
    constructor
    · intro H a ha
      obtain ⟨e,hm,he⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      rw [← he,H e hm,hw e hm]
    · intro H e hm
      have hh : e.1 ∈ S := List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,hm,rfl⟩)
      rw [H _ hh,hw e hm]
  simp_rw [he]
  exact cylinder_mass S q hq0 hq1 w

/-- A prescribed underlying Bernoulli proposal coordinate realizes a
monotone true bit, with the correct actual (adaptive) acceptance probability. -/
theorem realize_private_query (a b : ℝ) (ha : 0≤a) (hab : a≤b) :
    let z : Bool → Bool → ℝ := fun proposal accepted =>
      if proposal then bernWeight (a/b) accepted else if accepted then 0 else 1
    ∀ proposal accepted, bernWeight b proposal * z proposal accepted =
      BernoulliCoupling.monoMass a b (accepted,proposal) := by
  dsimp
  intro P A
  by_cases hB : b=0
  · have hA : a=0 := by linarith
    cases P <;> cases A <;> simp [bernWeight,BernoulliCoupling.monoMass,hB,hA]
  · cases P <;> cases A <;> simp [bernWeight,BernoulliCoupling.monoMass] <;>
      field_simp [hB]

#print axioms cylinder_mass
#print axioms adaptive_read_transcript_mass
#print axioms realize_private_query
end
end JSP960.CriticalQuery.Reference
