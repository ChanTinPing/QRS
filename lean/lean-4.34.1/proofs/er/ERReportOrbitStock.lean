module

public import ERReportOrbit
public import Response.SATGraph.Reserve
public import Response.SATGraph.MacroMean
@[expose] public section
/-! Exact stock arithmetic for an outward real star. An offset request
charges both its fresh port and its reversed old mate, including when
the two symbols coincide. A pinned vertex slot adds one hole and is not
an offset request. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Pairing
open Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A] (rev : A → A)

def orbitDemand (c : Counts (RequestOrbit rev)) (a : A) : ℕ :=
  ∑ o, c o * orbitNeed rev o a

theorem orbitDemand_add (c c' : Counts (RequestOrbit rev)) (a : A) :
    orbitDemand rev (c+c') a = orbitDemand rev c a + orbitDemand rev c' a := by
  simp only [orbitDemand,Pi.add_apply,add_mul,sum_add_distrib]

theorem orbitDemand_vector {n : ℕ} (f : Fin n → RequestOrbit rev) (a : A) :
    orbitDemand rev (vector (List.ofFn f)) a = ∑ i, orbitNeed rev (f i) a := by
  rw [pile_vector]
  simp only [orbitDemand,pile_eq,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro o _ h
    simp [Ne.symm h]
  · exact fun h => (h (mem_univ _)).elim

theorem orbitDemand_actual_list (hr : Function.Involutive rev) {n : ℕ} (r : Fin n → A) (a : A) :
    orbitDemand rev (vector (List.ofFn (orbitOf rev ∘ r))) a =
      Pairing.demand rev (Pairing.asks rev r) a := by
  rw [orbitDemand_vector,actual_request_demand _ hr]
  rfl

def slotCount {S : Type} [Fintype S] (w : S → A) (a : A) : ℕ :=
  Fintype.card {x : S // w x = a}

omit [Fintype A] in
theorem slotCount_sum {S J : Type} [Fintype S] [Fintype J] (w : S → A) (u : J → A) (a : A) :
    slotCount (Sum.elim w u) a = slotCount w a + slotCount u a := by
  let E : {x : S ⊕ J // Sum.elim w u x = a} ≃ ({s : S // w s = a} ⊕ {j : J // u j = a}) :=
    { toFun := fun x => match x with
        | ⟨Sum.inl s,h⟩ => Sum.inl ⟨s,h⟩
        | ⟨Sum.inr j,h⟩ => Sum.inr ⟨j,h⟩
      invFun := fun x => match x with
        | Sum.inl ⟨s,h⟩ => ⟨Sum.inl s,h⟩
        | Sum.inr ⟨j,h⟩ => ⟨Sum.inr j,h⟩
      left_inv := by rintro ⟨s|j,h⟩ <;> rfl
      right_inv := by rintro (s|j) <;> rfl }
  exact (Fintype.card_congr E).trans Fintype.card_sum

omit [Fintype A] in
theorem direct_demand {J : Type} [Fintype J] (u : J → A) (a : A) :
    Pairing.demand rev u a = slotCount (rev ∘ u) a := rfl

omit [Fintype A] in
theorem all_slots_blank {S : Type} [Fintype S] (w : S → A) (a : A) :
    (Pairing.blank rev w).stock a = slotCount w a :=
  Fintype.card_congr (Equiv.subtypeEquivRight (fun s =>
    and_iff_left (show (Pairing.blank rev w).Hole s from fun _ => id)))

theorem outward_charge {t : ℕ} (u : Fin t → A) (a : A) :
    orbitDemand rev (vector (List.ofFn (orbitOf rev ∘ u))) a =
      slotCount u a + Pairing.demand rev u a := by
  simp only [orbitDemand_vector,Function.comp_apply,orbitNeed_eq,sum_add_distrib,direct_demand,
    slotCount,Fintype.card_subtype,card_filter,eq_comm]

/-- The word remaining after the cut has its true post-attachment stock.
No subtractive cancellation is permitted without the supply guard. -/
def correctedStock {S : Type} [Fintype S] {t : ℕ}
    (w : S → A) (u : Fin t → A) (c : Counts (RequestOrbit rev)) (a : A) : ℕ :=
  slotCount w a - (orbitDemand rev c a + Pairing.demand rev u a)

theorem correctedStock_paths {S I : Type} [Fintype S] [Fintype I] {t : ℕ}
    (w : S → A) (u : Fin t → A) (v : I → A) (c : Counts (RequestOrbit rev)) (a : A)
    (room : orbitDemand rev c a + Pairing.demand rev u a ≤ slotCount w a) :
    (Pairing.demand rev u a + correctedStock rev w u c a =
      slotCount w a - orbitDemand rev c a) ∧
    (slotCount (Sum.elim (Sum.elim w u) v) a -
      orbitDemand rev (c + vector (List.ofFn (orbitOf rev ∘ u))) a =
      pinnedStock (correctedStock rev w u c) v a) := by
  have ho := outward_charge rev u a
  rw [orbitDemand_add,ho,slotCount_sum,slotCount_sum]
  simp only [correctedStock,pinnedStock,slotCount] at *
  omega

omit [Fintype A] in
theorem orbit_unique_of_mem (hr : Function.Involutive rev) (o : RequestOrbit rev)
    (a : A) (h : a ∈ o.val) : o = orbitOf rev a := by
  obtain ⟨b,hb⟩ := o.property
  apply Subtype.ext
  rw [← hb]
  rw [← hb] at h
  have h' : a = b ∨ a = rev b := by simpa [orbitSet] using h
  rcases h' with rfl|rfl
  · rfl
  · ext x
    simp only [orbitOf,orbitSet,Finset.mem_insert,Finset.mem_singleton]
    rw [hr b]
    exact or_comm

/-- A physical symbol sees a single reversal orbit; in the singleton
case its demand is twice that orbit's edge count. -/
theorem orbitDemand_one (hr : Function.Involutive rev) (c : Counts (RequestOrbit rev)) (a : A) :
    orbitDemand rev c a = c (orbitOf rev a) * (if rev a = a then 2 else 1) := by
  unfold orbitDemand
  rw [sum_eq_single (orbitOf rev a)]
  · rw [orbitNeed_eq]
    by_cases h : rev a = a <;> simp [h]
  · intro o _ h
    have hm : a ∉ o.val := fun j => h (orbit_unique_of_mem rev hr o a j)
    simp [orbitNeed,hm]
  · exact fun h => (h (mem_univ _)).elim

/-- A good physical demand floor prevents clipped subtraction on every
orbit, for any offset with at most L requests. -/
theorem demand_floor_no_clipping (hr : Function.Involutive rev) (c : Counts (RequestOrbit rev))
    (l : List (RequestOrbit rev)) (h : ∀ a, 2*l.length ≤ orbitDemand rev c a) :
    vector l ≤ c := by
  intro o
  obtain ⟨b,hb⟩ := o.property
  have he : orbitOf rev b = o := Subtype.ext hb
  have h := h b
  rw [orbitDemand_one rev hr c b,he] at h
  refine (vector_cap l o).trans ?_
  by_cases e : rev b = b <;> simp only [e,ite_true,ite_false,mul_one] at h <;> omega

variable {S : Type} [Fintype S] {w : S → A} {m n : ℕ} {a : Fin m → A} {b : Fin n → A}

/-- The real ordered injection's stock depends only on the physical
reversal-orbit census. Orientation and order can be dropped in the
posterior experiment for the actual graph and tape-only pins. -/
theorem actual_orbit_stock_equal (hr : Function.Involutive rev)
    (L : BlankOrder rev w a) (R : BlankOrder rev w b)
    (h : vector (List.ofFn (orbitOf rev ∘ a)) = vector (List.ofFn (orbitOf rev ∘ b))) :
    (sewBlank hr L).stock = (sewBlank hr R).stock := by
  funext s
  have he : Pairing.demand rev (Pairing.asks rev a) s =
      Pairing.demand rev (Pairing.asks rev b) s := by
    rw [← orbitDemand_actual_list rev hr a, ← orbitDemand_actual_list rev hr b,h]
  have hL := (Pairing.blank rev w).sew_stock L hr s
  have hR := (Pairing.blank rev w).sew_stock R hr s
  change _ + (sewBlank hr L).stock s = _ at hL
  change _ + (sewBlank hr R).stock s = _ at hR
  rw [he] at hL
  exact Nat.add_left_cancel (hL.trans hR.symm)

theorem actual_orbit_graph_kernel (hr : Function.Involutive rev)
    (L : BlankOrder rev w a) (R : BlankOrder rev w b)
    (h : vector (List.ofFn (orbitOf rev ∘ a)) = vector (List.ofFn (orbitOf rev ∘ b)))
    (F : Pairing rev w → ℝ) :
    letI : Nonempty (BlankOrder rev w a) := ⟨L⟩
    letI : Nonempty (BlankOrder rev w b) := ⟨R⟩
    avg (Probe.uniform (BlankOrder rev w a)) (fun Q => F (sewBlank hr Q)) =
      avg (Probe.uniform (BlankOrder rev w b)) (fun Q => F (sewBlank hr Q)) := by
  have hL : Nonempty (BlankOrder rev w a) := ⟨L⟩
  have hR : Nonempty (BlankOrder rev w b) := ⟨R⟩
  have l := uniform_sewBlank hr L (fun Q => F Q.val)
  have r := uniform_sewBlank hr R (fun Q => F Q.val)
  have e := actual_orbit_stock_equal rev hr L R h
  have equal_at (k₁ k₂ : A → ℕ) (h₀ : k₁ = k₂) (s₁ : Nonempty (Pool rev w k₁))
      (s₂ : Nonempty (Pool rev w k₂)) :
      avg (@Probe.uniform _ _ s₁) (fun Q => F Q.val) =
        avg (@Probe.uniform _ _ s₂) (fun Q => F Q.val) := by
    subst k₂
    rfl
  exact l.trans ((equal_at _ _ e _ _).trans r.symm)

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.orbitDemand_actual_list
#print axioms Response.ERLower.ReportFixed.correctedStock_paths

#print axioms Response.ERLower.ReportFixed.actual_orbit_graph_kernel

#print axioms Response.ERLower.ReportFixed.demand_floor_no_clipping
