module

public import SATDotRayPackets
@[expose] public section

namespace Response.SATSign.Middle.NorthFinite.RayMoment
open Pack Arms
set_option maxHeartbeats 600000

abbrev Parts := List (Inputs × List ℕ)
def seeds (parts : Parts) : Inputs := (parts.map Prod.fst).flatten
def packetSum (parts : Parts) (i : ℕ) :=
  (parts.map fun t => t.2[i]?.getD 0).sum

inductive ValidParts : Parts → Prop
  | empty : ValidParts []
  | more {x : Inputs} {t : List ℕ} {ps : Parts}
      (h : Values x t) (hp : ValidParts ps) : ValidParts ((x,t)::ps)

theorem ValidParts.read {parts : Parts} (hp : ValidParts parts) (i : ℕ) (hi : i ≤ 124) :
    evalSeed (seeds parts) i = packetSum parts i := by
  induction hp with
  | empty => simp only [seeds,packetSum,evalSeed,List.map_nil,List.flatten_nil,List.sum_nil]
  | more h _ ih =>
    simp only [seeds,List.map_cons,List.flatten_cons,packetSum,List.sum_cons]
    rw [eval_append,h i hi]
    exact congrArg _ ih

theorem assembly {parts : Parts} (hp : ValidParts parts) {init : Fin 62 → ℕ}
    (hi : ∀ x, minusRow x = init x)
    (hseed : List.ofFn (fun x => (coeffL x, init x)) = seeds parts)
    (i : ℕ) (hd : i ≤ 124) : packetSum parts i = sumRow minusRow i := by
  rw [←hp.read i hd,input_values]
  have he : input = fun x => (coeffL x, init x) := by
    funext x
    rw [input,hi]
  rw [he,hseed]

theorem assemblyOfChecks {parts : Parts} (hp : ValidParts parts) {init : Fin 62 → ℕ}
    (hi : ∀ x, minusRow x = init x)
    (hseed : List.ofFn (fun x => (coeffL x, init x)) = seeds parts)
    {V : ℕ → ℕ → ℕ} {W : ℕ → ℕ}
    (hp₀ : (List.range 125).all fun i => agrees (V 0 i) (packetSum parts i) 125)
    (hn₀ : agrees (W 0) (packetSum parts 0) 249)
    (hpx : ∀ k, k < 124 → ptestRow V k)
    (hnx : ntestAll W) : Enclosure (pm V) (nm W) :=
  packets V W _ (assembly hp hi hseed) hp₀ hn₀ hpx hnx

theorem joinChecks {g : ℕ → Bool} {a b c : ℕ}
    (h : (List.range (b-a)).all fun n => g (a+n))
    (t : ∀ k, b ≤ k → k < c → g k) :
    ∀ k, a ≤ k → k < c → g k := by
  intro k hk hu
  by_cases hm : k < b
  · simpa only [Nat.add_sub_of_le hk] using
      List.all_eq_true.mp h (k-a) (List.mem_range.mpr (by omega))
  exact t k (by omega) hu

#print axioms assemblyOfChecks
end Response.SATSign.Middle.NorthFinite.RayMoment
