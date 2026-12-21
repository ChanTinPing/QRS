module

public import TerminalDegreeSharedRecordAtom
public import TerminalDegreeAdaptiveDoubleChernoff
public import CriticalQueryReferenceVisiblePathLaw
@[expose] public section

/-! The actual sequence of records under one shared clock tape and
independent sampled seeds has the ordinary adaptive path law. Only a
realized prefix's likelihood is used, so there is no total conditional
probability requirement on zero-probability histories. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference
noncomputable section
variable {E V A B : Type*}

def degreePathObserve {X : Type*} : (n : ℕ)→Path X n→List X
  | 0,_=>[]
  | n+1,w=>w.1::degreePathObserve n w.2

def degreePathSeeds : (n : ℕ)→Path (A×B) n→Path A n
  | 0,_=>PUnit.unit
  | n+1,w=>(w.1.1,degreePathSeeds n w.2)

def degreePathAudit (run : List (A×B)→A→(E→V)→B) (x : E→V) :
    (n : ℕ)→List (A×B)→Path A n→Path (A×B) n
  | 0,_,_=>PUnit.unit
  | n+1,h,s=>
    let u := (s.1,run h s.1 x)
    (u,degreePathAudit run x n (u::h) s.2)

theorem degree_path_observe_injective {X : Type*} (n : ℕ) :
    Function.Injective (degreePathObserve (X:=X) n) := by
  induction n with
  | zero => intro x y _; cases x; cases y; rfl
  | succ n ih =>
    intro x y he
    obtain ⟨h1,h2⟩:=List.cons.inj he
    exact Prod.ext h1 (ih h2)

theorem degree_path_observed_seeds (n : ℕ) (w : Path (A×B) n) :
    (degreePathObserve n w).map Prod.fst=degreePathObserve n (degreePathSeeds n w) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [degreePathObserve,degreePathSeeds,ih]

theorem degree_path_audit_seeds (run : List (A×B)→A→(E→V)→B) (x : E→V)
    (n : ℕ) (h : List (A×B)) (s : Path A n) :
    degreePathSeeds n (degreePathAudit run x n h s)=s := by
  induction n generalizing h with
  | zero => cases s; rfl
  | succ n ih => simp [degreePathAudit,degreePathSeeds,ih]

theorem degree_path_audit_observe (run : List (A×B)→A→(E→V)→B) (x : E→V)
    (n : ℕ) (h : List (A×B)) (s : Path A n) :
    degreePathObserve n (degreePathAudit run x n h s)=
      degreeTrials run x h (degreePathObserve n s) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp [degreePathObserve,degreePathAudit,degreeTrials,ih]

theorem degree_path_audit_atom (run : List (A×B)→A→(E→V)→B)
    (x : E→V) (n : ℕ) (h : List (A×B)) (s : Path A n) (w : Path (A×B) n) :
    degreePathAudit run x n h s=w ↔
      s=degreePathSeeds n w ∧ degreeFitsHistory run h (degreePathObserve n w) x := by
  constructor
  · intro he
    have hS := congrArg (degreePathSeeds n) he
    rw [degree_path_audit_seeds] at hS
    refine ⟨hS,?_⟩
    have h := congrArg (degreePathObserve n) he
    rw [degree_path_audit_observe,hS,←degree_path_observed_seeds] at h
    exact h
  · rintro ⟨rfl,hC⟩
    apply degree_path_observe_injective n
    rw [degree_path_audit_observe,←degree_path_observed_seeds]
    exact hC

def degreeSequentialProducts {X : Type*} (k : List X→X→ℝ) (h : List X) :
    List X→ℝ
  | []=>1
  | x::xs=>k h x*degreeSequentialProducts k (x::h) xs

theorem degree_product_append {X : Type*} (k : List X→X→ℝ) (h obs : List X) (s : X) :
    degreeSequentialProducts k h (obs++[s])=
      degreeSequentialProducts k h obs * k (obs.reverse++h) s := by
  induction obs generalizing h with
  | nil => simp [degreeSequentialProducts]
  | cons a as ih =>
    simp only [List.cons_append,degreeSequentialProducts,ih,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append]
    ring

theorem degree_conditional_atoms_product [Fintype E] [DecidableEq E] [Fintype V]
    (P : FiniteLaw (E→V)) (run : List (A×B)→A→(E→V)→B)
    (k : List (A×B)→A→B→ℝ) (h : List (A×B))
    (hOne : ∀ obs a b,
      probability P (degreeFitsHistory run h (obs++[(a,b)]))=
        probability P (degreeFitsHistory run h obs)*k (obs.reverse++h) a b)
    (obs : List (A×B)) :
    probability P (degreeFitsHistory run h obs)=
      degreeSequentialProducts (fun h (a,b)=>k h a b) h obs := by
  classical
  induction obs using List.reverseRecOn with
  | nil =>
    have h0 : degreeFitsHistory run h []=(fun _=>True) := by
      funext x
      simp [degreeFitsHistory,degreeTrials]
    rw [h0,probability_const,if_true]
    rfl
  | append_singleton rest w ih =>
    obtain ⟨a,b⟩:=w
    rw [hOne,ih,degree_product_append]

theorem degree_pathLaw_as_products {X : Type*} [Fintype X]
    (K : List X→FiniteLaw X) (h : List X) (n : ℕ) (w : Path X n) :
    (pathLaw K h n).mass w=
      degreeSequentialProducts (fun h a=>(K h).mass a) h (degreePathObserve n w) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    change (K h).mass w.1*(pathLaw K (w.1::h) n).mass w.2 =
      (K h).mass w.1*degreeSequentialProducts (fun h a=>(K h).mass a) (w.1::h) (degreePathObserve n w.2)
    rw [ih]

theorem degree_seed_coeff_multiply [Fintype A] [Fintype B]
    (S : FiniteLaw A) (K : List (A×B)→A→FiniteLaw B)
    (n : ℕ) (h : List (A×B)) (w : Path (A×B) n) :
    (pathLaw (fun _=>S) [] n).mass (degreePathSeeds n w) *
      degreeSequentialProducts (fun h (a,b)=>(K h a).mass b) h (degreePathObserve n w) =
        (pathLaw (fun h=>join S (K h)) h n).mass w := by
  induction n generalizing h with
  | zero => simp [pathLaw,nilLaw,degreeSequentialProducts,degreePathObserve]
  | succ n ih =>
    simp only [degreePathSeeds,degreePathObserve,pathLaw,degreeSequentialProducts]
    change (S.mass w.1.1 * (pathLaw (fun _=>S) [w.1.1] n).mass (degreePathSeeds n w.2)) *
      ((K h w.1.1).mass w.1.2 *
        degreeSequentialProducts (fun h (a,b)=>(K h a).mass b) (w.1::h) (degreePathObserve n w.2)) =
      (S.mass w.1.1*(K h w.1.1).mass w.1.2) *
        (pathLaw (fun h=>join S (K h)) (w.1::h) n).mass w.2
    have hS0 : (pathLaw (fun _=>S) [w.1.1] n).mass (degreePathSeeds n w.2)=
        (pathLaw (fun _=>S) [] n).mass (degreePathSeeds n w.2) := by
      simp only [degree_pathLaw_as_products]
      generalize degreePathObserve n (degreePathSeeds n w.2)=l
      have hx (l : List A) (u v : List A) :
          degreeSequentialProducts (fun _ a=>S.mass a) u l=
            degreeSequentialProducts (fun _ a=>S.mass a) v l := by
        induction l generalizing u v with
        | nil => rfl
        | cons a as ih => simp only [degreeSequentialProducts]; rw [ih (a::u) (a::v)]
      exact hx l .. 
    rw [hS0,←ih (w.1::h) w.2]
    ring

theorem degree_actual_shared_path_law [Fintype E] [DecidableEq E] [Fintype V]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : FiniteLaw (E→V)) (S : FiniteLaw A) (K : List (A×B)→A→FiniteLaw B)
    (run : List (A×B)→A→(E→V)→B)
    (hOne : ∀ obs a b,
      probability P (degreeFitsHistory run [] (obs++[(a,b)]))=
        probability P (degreeFitsHistory run [] obs)*(K obs.reverse a).mass b)
    (n : ℕ) :
    mapLaw (terminalSeedWitnessLaw P S n) (fun o=>degreePathAudit run o.1 n [] o.2) =
      pathLaw (fun h=>join S (K h)) [] n := by
  classical
  apply eqLaw_of_mass
  funext w
  rw [←reference_event_atom,reference_event_mapLaw]
  have hA : (fun (z : (E→V)×Path A n)=>degreePathAudit run z.1 n [] z.2=w)=(fun z=>
      z.2=degreePathSeeds n w ∧ degreeFitsHistory run [] (degreePathObserve n w) z.1) := by
    funext z
    exact propext (degree_path_audit_atom run z.1 n [] z.2 w)
  change eventProb (terminalSeedWitnessLaw P S n) (fun z=>degreePathAudit run z.1 n [] z.2=w)=_
  rw [hA]
  change probability (terminalSeedWitnessLaw P S n) _=_
  unfold terminalSeedWitnessLaw
  rw [probability_join]
  have hT (x : E→V) :
      probability (pathLaw (fun _=>S) [] n) (fun s=>
      s=degreePathSeeds n w ∧ degreeFitsHistory run [] (degreePathObserve n w) x)=
        if degreeFitsHistory run [] (degreePathObserve n w) x then
          (pathLaw (fun _=>S) [] n).mass (degreePathSeeds n w) else 0 := by
    split
    · simpa only [*,and_true] using reference_event_atom (pathLaw (fun _=>S) [] n) (degreePathSeeds n w)
    · simp [*,probability_const]
  simp_rw [hT]
  have hTran (x : E→V) :
      P.mass x*(if degreeFitsHistory run [] (degreePathObserve n w) x then
        (pathLaw (fun _=>S) [] n).mass (degreePathSeeds n w) else 0) =
      (pathLaw (fun _=>S) [] n).mass (degreePathSeeds n w) *
        (if degreeFitsHistory run [] (degreePathObserve n w) x then P.mass x else 0) := by
    split <;> simp [mul_comm]
  simp_rw [hTran,←mul_sum]
  change _ * probability P (degreeFitsHistory run [] (degreePathObserve n w))=_
  rw [degree_conditional_atoms_product P run (fun h a b=>(K h a).mass b) [] (by simpa using hOne)]
  exact degree_seed_coeff_multiply S K n [] w

#print axioms degree_actual_shared_path_law
end
end JSP960.TerminalDegreeAdaptive
