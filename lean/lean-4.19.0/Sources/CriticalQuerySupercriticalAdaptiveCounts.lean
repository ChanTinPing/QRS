module

public import CriticalQuerySupercriticalFiniteProduct
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section
variable {I X : Type*}

def nativeAdaptiveCountRead (ask : List (Option X)→Option I) (ω : I→X) :
    (H : ℕ)→List (Option X)→Path (Option X) H
  | 0,_ => PUnit.unit
  | H+1,h =>
    let x := (ask h).map ω
    (x,nativeAdaptiveCountRead ask ω H (x::h))

def nativeAdaptiveCountFresh [DecidableEq I] (ask : List (Option X)→Option I) :
    ℕ→Finset I→List (Option X)→Prop
  | 0,_,_=>True
  | n+1,S,h=>match ask h with
    | none=>nativeAdaptiveCountFresh ask n S (none::h)
    | some i=>i∉S ∧ ∀ x : X,nativeAdaptiveCountFresh ask n (insert i S) (some x::h)

variable [Fintype I] [DecidableEq I] [Fintype X]

def nativeAdaptiveCountKernel (P : I→FiniteLaw X) (ask : List (Option X)→Option I)
    (h : List (Option X)) : FiniteLaw (Option X) :=
  match ask h with
  | none=>dummy none
  | some i=>mapLaw (P i) some

private theorem native_product_event_const_false (P : FiniteLaw (I→X)) :
    eventProb P (fun _=>False)=0 := by simp [eventProb]

private theorem native_adaptive_some_point (P : FiniteLaw X) (a : Option X) :
    (mapLaw P some).mass a=a.elim 0 P.mass := by
  cases a with
  | none => simp [mapLaw,pushMass]
  | some x =>
    change (∑ z : X, if some z=some x then P.mass z else 0)=_
    simp

theorem native_adaptive_count_fibre_mass
    (P : I→FiniteLaw X) (ask : List (Option X)→Option I)
    (n : ℕ) (S : Finset I) (v : I→X) (h : List (Option X))
    (hFresh : nativeAdaptiveCountFresh ask n S h) (t : Path (Option X) n) :
    eventProb (piLaw P) (fun ω=>(∀ i∈S,ω i=v i)∧nativeAdaptiveCountRead ask ω n h=t)=
      eventProb (piLaw P) (fun ω=>∀ i∈S,ω i=v i)*
        (pathLaw (nativeAdaptiveCountKernel P ask) h n).mass t := by
  induction n generalizing S v h with
  | zero =>
    cases t
    simp [nativeAdaptiveCountRead,pathLaw,nilLaw]
    apply congrArg (eventProb (piLaw P))
    funext ω
    exact propext ⟨And.left, fun hω => ⟨hω,rfl⟩⟩
  | succ n ih =>
    obtain ⟨x,t⟩ := t
    cases hAsk : ask h with
    | none =>
      have hD : nativeAdaptiveCountFresh ask n S (none::h) := by
        simpa only [nativeAdaptiveCountFresh,hAsk] using hFresh
      cases x with
      | none =>
        have he : (fun ω : I→X=>(∀ i∈S,ω i=v i)∧nativeAdaptiveCountRead ask ω (n+1) h=(none,t))=
            (fun ω=>(∀ i∈S,ω i=v i)∧nativeAdaptiveCountRead ask ω n (none::h)=t) := by
          funext ω
          apply propext
          simp only [nativeAdaptiveCountRead,hAsk,Option.map_none]
          constructor
          · rintro ⟨ha,he⟩
            exact ⟨ha,congrArg Prod.snd he⟩
          · rintro ⟨ha,he⟩
            exact ⟨ha,Prod.ext rfl he⟩
        rw [he,ih S v (none::h) hD t]
        simp [pathLaw,join,nativeAdaptiveCountKernel,hAsk,dummy]
      | some y =>
        have he : (fun ω : I→X=>(∀ i∈S,ω i=v i)∧nativeAdaptiveCountRead ask ω (n+1) h=(some y,t))=
            (fun _=>False) := by
          funext ω
          apply propext
          simp only [nativeAdaptiveCountRead,hAsk,Option.map_none]
          constructor
          · rintro ⟨_,he⟩
            cases congrArg Prod.fst he
          · exact False.elim
        rw [he,native_product_event_const_false]
        simp [pathLaw,join,nativeAdaptiveCountKernel,hAsk,dummy]
    | some j =>
      have hD : j∉S ∧ ∀ y : X,nativeAdaptiveCountFresh ask n (insert j S) (some y::h) := by
        simpa only [nativeAdaptiveCountFresh,hAsk] using hFresh
      cases x with
      | none =>
        have he : (fun ω : I→X=>(∀ i∈S,ω i=v i)∧nativeAdaptiveCountRead ask ω (n+1) h=(none,t))=
            (fun _=>False) := by
          funext ω
          apply propext
          simp only [nativeAdaptiveCountRead,hAsk,Option.map_some]
          constructor
          · rintro ⟨_,he⟩
            cases congrArg Prod.fst he
          · exact False.elim
        rw [he,native_product_event_const_false]
        simp [pathLaw,join,nativeAdaptiveCountKernel,hAsk,native_adaptive_some_point]
      | some y =>
        let z (i : I) := if i=j then y else v i
        have hp (ω : I→X) : ((∀ i∈S,ω i=v i)∧ω j=y)↔∀ i∈insert j S,ω i=z i := by
          constructor
          · intro hx i hi
            rcases mem_insert.mp hi with rfl|hi
            · simpa [z] using hx.2
            · simpa [z,show i≠j from fun e=>hD.1 (e ▸ hi)] using hx.1 i hi
          · intro hx
            constructor
            · intro i hi
              simpa [z,show i≠j from fun e=>hD.1 (e ▸ hi)] using hx i (mem_insert_of_mem hi)
            · simpa [z] using hx j (mem_insert_self _ _)
        have he : (fun ω : I→X=>(∀ i∈S,ω i=v i)∧nativeAdaptiveCountRead ask ω (n+1) h=(some y,t))=
            (fun ω=>(∀ i∈insert j S,ω i=z i)∧nativeAdaptiveCountRead ask ω n (some y::h)=t) := by
          funext ω
          apply propext
          simp only [nativeAdaptiveCountRead,hAsk,Option.map_some]
          constructor
          · rintro ⟨h₁,h₂⟩
            have h₃ : ω j=y := Option.some.inj (congrArg Prod.fst h₂)
            have h₄ : nativeAdaptiveCountRead ask ω n (some (ω j)::h)=t := congrArg Prod.snd h₂
            exact ⟨(hp ω).mp ⟨h₁,h₃⟩,by simpa only [h₃] using h₄⟩
          · rintro ⟨h₁,h₂⟩
            obtain ⟨h₃,h₄⟩ := (hp ω).mpr h₁
            refine ⟨h₃,Prod.ext (congrArg some h₄) ?_⟩
            change nativeAdaptiveCountRead ask ω n (some (ω j)::h)=t
            rwa [h₄]
        have hCylinder : eventProb (piLaw P) (fun ω=>∀ i∈insert j S,ω i=z i)=
            (P j).mass y*eventProb (piLaw P) (fun ω=>∀ i∈S,ω i=v i) := by
          have hh : (fun ω : I→X=>∀ i∈insert j S,ω i=z i)=
              (fun ω=>(∀ i∈S,ω i=v i)∧ω j=y) := funext (fun ω=>propext (hp ω).symm)
          rw [hh,native_product_fresh_exact P S v j hD.1 y]
        rw [he,ih (insert j S) z (some y::h) (hD.2 y) t,hCylinder]
        simp only [pathLaw,join,nativeAdaptiveCountKernel,hAsk,native_adaptive_some_point,Option.elim_some]
        ring

theorem native_adaptive_count_tape_exact [Nonempty X]
    (P : I→FiniteLaw X) (ask : List (Option X)→Option I) (n : ℕ)
    (h : List (Option X)) (hFresh : nativeAdaptiveCountFresh ask n ∅ h) :
    mapLaw (piLaw P) (fun ω=>nativeAdaptiveCountRead ask ω n h)=pathLaw (nativeAdaptiveCountKernel P ask) h n := by
  apply eqLaw_of_mass
  funext t
  have hx := native_adaptive_count_fibre_mass P ask n ∅ (fun _=>Classical.choice (inferInstance : Nonempty X)) h hFresh t
  have hb (ω : I→X) : ∀ i∈(∅ : Finset I),ω i=Classical.choice (inferInstance : Nonempty X) := by simp
  have h0 : (fun ω : I→X=>∀ i∈(∅ : Finset I),ω i=Classical.choice (inferInstance : Nonempty X))=(fun _=>True) :=
    funext (fun ω=>propext ⟨fun _=>trivial,fun _=>hb ω⟩)
  have h1 : (fun ω : I→X=>(∀ i∈(∅ : Finset I),ω i=Classical.choice (inferInstance : Nonempty X))∧
      nativeAdaptiveCountRead ask ω n h=t)=(fun ω=>nativeAdaptiveCountRead ask ω n h=t) :=
    funext (fun ω=>propext ⟨fun h=>h.2,fun h=>⟨hb ω,h⟩⟩)
  rw [h0,h1,eventProb_true,one_mul] at hx
  refine Eq.trans ?_ hx
  unfold mapLaw pushMass eventProb
  apply sum_congr rfl
  intro ω _
  by_cases hw : nativeAdaptiveCountRead ask ω n h=t <;> simp [hw]

#print axioms native_adaptive_count_tape_exact
end
end JSP960.CriticalQuery.FixedSample

