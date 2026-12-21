module

public import CriticalQuerySupercriticalSupportCardinality
@[expose] public section

/-! Geometry of a filter whose output is a vertex set and its induced
pairs. The filter may choose positions using the entire sampled graph. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Poissonization
open scoped Classical
noncomputable section

def nativePositionInducedReport (k : ℕ)
    (select : Finset (Fin k×Fin k)→Finset (Fin k)) (E : Finset (Fin k×Fin k)) :
    Finset (Fin k)×Finset (Fin k×Fin k) :=
  let S := select E
  (S,E.filter (fun p=>p.1∈S ∧ p.2∈S))

def nativeFilteredSupportCodes (V : Type*) (k m : ℕ) :=
  Σ S : { S : Finset (Fin k) // S.card≤m }, (↥S.val→V)

instance nativeFilteredSupportCodesFintype {V : Type*} [Fintype V] (k m : ℕ) :
    Fintype (nativeFilteredSupportCodes V k m) := by unfold nativeFilteredSupportCodes; infer_instance

def nativeFilteredSupportLift {V : Type*} {k : ℕ} (S : Finset (Fin k)) (f : ↥S→V) (d : V)
    (i : Fin k) : V := if h : i∈S then f ⟨i,h⟩ else d

def nativeFilteredSupportRead {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (d : V) (k m : ℕ)
    (c : nativeFilteredSupportCodes V k m) : Finset (Fin k)×Finset (Fin k×Fin k) :=
  (c.1.val,univ.filter (fun p=>p.1∈c.1.val ∧ p.2∈c.1.val ∧
      G.Adj (nativeFilteredSupportLift c.1.val c.2 d p.1) (nativeFilteredSupportLift c.1.val c.2 d p.2)))

theorem native_filtered_support_code_card {V : Type*} [Fintype V] [Nonempty V] (k m : ℕ) :
    Fintype.card (nativeFilteredSupportCodes V k m)≤2^k*(Fintype.card V)^m := by
  unfold nativeFilteredSupportCodes
  rw [Fintype.card_sigma]
  let A := {S : Finset (Fin k) // S.card≤m}
  have hSize : Fintype.card A≤2^k := by
    have h := Fintype.card_le_of_injective (Subtype.val : A→Finset (Fin k)) Subtype.val_injective
    simpa only [Fintype.card_finset,Fintype.card_fin] using h
  have hComp (i : A) : Fintype.card (↥i.val→V)≤(Fintype.card V)^m := by
    rw [Fintype.card_fun,Fintype.card_coe]
    exact Nat.pow_le_pow_right Fintype.card_pos i.property
  calc
    _ ≤ ∑ _i : A,(Fintype.card V)^m := sum_le_sum (fun i _=>hComp i)
    _ = Fintype.card A*(Fintype.card V)^m := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hSize

set_option maxHeartbeats 2800000 in
theorem native_filtered_support_read_injection {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (d : V) (k m : ℕ)
    (select : Finset (Fin k×Fin k)→Finset (Fin k)) (e : Fin k↪↥U)
    (h : (select (nativeInjectionPairs G U k e)).card≤m) :
    ∃ c : nativeFilteredSupportCodes V k m,
      nativeFilteredSupportRead G d k m c=nativePositionInducedReport k select (nativeInjectionPairs G U k e) := by
  let E := nativeInjectionPairs G U k e
  let S := select E
  let c : nativeFilteredSupportCodes V k m := ⟨⟨S,h⟩,fun i=>(e i.val).val⟩
  refine ⟨c,Prod.ext rfl ?_⟩
  ext ab
  obtain ⟨a,b⟩ := ab
  have hE : (a,b)∈E ↔ G.Adj (e a).val (e b).val := by
    unfold E nativeInjectionPairs literalInducedPairs readEnumerationPairs
    simp [(e a).property,(e b).property]
  change (a,b)∈(univ.filter (fun p=>p.1∈S ∧ p.2∈S ∧
        G.Adj (nativeFilteredSupportLift S (fun i=>(e i.val).val) d p.1)
          (nativeFilteredSupportLift S (fun i=>(e i.val).val) d p.2))) ↔
    (a,b)∈E.filter (fun p=>p.1∈S ∧ p.2∈S)
  simp only [mem_filter,mem_univ,true_and,Prod.fst,Prod.snd,hE]
  by_cases ha : a∈S <;> by_cases hb : b∈S <;>
    simp [ha,hb,nativeFilteredSupportLift]

#print axioms native_filtered_support_code_card
#print axioms native_filtered_support_read_injection
end
end JSP960.CriticalQuery.FixedSample

