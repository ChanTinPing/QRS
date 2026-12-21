module

public import RegularPlantedAtom
@[expose] public section

/-! A bounded prescription has a finite set of possible counting formulas.
A formula records the counts of incident words and, for each edge, the
requested colour and how many ports in that colour are already unavailable. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.PairingLimit.Planted

variable {W A : Type} [Fintype W] [DecidableEq W] [DecidableEq A] {d n : ℕ}

def kernel (d : ℕ) (rev : A → A) (port : W → Fin d → A) (p : A → ℝ) :
    Marked.Kernel d W := fun i j x y =>
  (if port y j = rev (port x i) then (p (port x i))⁻¹ else 0) / d

abbrev Formula (W : Type) := (ℕ → (W → ℕ) → ℝ) × ℝ

variable (rev : A → A) (port : W → Fin d → A) (π : W → ℝ) (p : A → ℝ)

def stepFormula (w : W) (i : Fin d) (u : ℕ) (z : Formula W) : Formula W :=
  (fun n h => (n:ℝ) * ((joinedCounts port h (rev (port w i)) - u : ℕ) : ℝ)⁻¹ * z.1 n h,
    ((p (port w i))⁻¹ / d) * z.2)

def edgeFormulas : ℕ → Finset (Formula W)
  | 0 => {(fun _ _ => 1,1)}
  | r+1 => insert (fun _ _ => 0,0)
      (((univ : Finset (W × Fin d × Fin (2*r+2))) ×ˢ edgeFormulas r).image fun t =>
        stepFormula rev port p t.1.1 t.1.2.1 t.1.2.2 t.2)

def value (x : Fin n → W) (e : socket n d × socket n d) :=
  kernel d rev port p e.1.2 e.2.2 (x e.1.1) (x e.2.1)

omit [DecidableEq W] in
theorem edge_formula (x : Fin n → W) (L : List (socket n d × socket n d)) :
    ∃ z ∈ edgeFormulas rev port p L.length,
      (∀ h, z.1 n h = (n:ℝ)^L.length *
        correction rev (colours port x) (joinedCounts port h) L) ∧
      z.2 = (L.map (value rev port p x)).prod := by
  induction L with
  | nil => exact ⟨_,mem_singleton_self _,by simp [correction]⟩
  | cons e L ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨z,hz,eq,ev⟩ := ih
    rw [List.length_cons,edgeFormulas]
    by_cases ok : colours port x b = rev (colours port x a)
    · let u := spent (colours port x) a L b
      have hu : u < 2*L.length+2 := by
        have h : u ≤ (a :: endpoints L).length :=
          (card_filter_le _ _).trans (List.toFinset_card_le _)
        rw [List.length_cons,ep_size] at h
        omega
      let q := ((x a.1,a.2,⟨u,hu⟩) : W × Fin d × Fin (2*L.length+2))
      refine ⟨_,mem_insert_of_mem (mem_image_of_mem _ (a:=(q,z))
        (mem_product.mpr ⟨mem_univ q,hz⟩)),?_,?_⟩
      · intro h
        change (n:ℝ) * ((joinedCounts port h (rev (colours port x a)) - u : ℕ) : ℝ)⁻¹ *
          z.1 n h = _
        rw [correction,ite_eq_left ok,ok,eq,pow_succ]
        unfold u
        ring
      · unfold colours at ok
        simp only [q,stepFormula,ev,List.map_cons,List.prod_cons,value,kernel,ite_eq_left ok]
    · refine ⟨_,mem_insert_self _ _,?_,?_⟩
      · intro h
        simp [correction,ok]
      · unfold colours at ok
        simp [value,kernel,ok]

def assemble (q : ℕ) (c : W → ℕ) (z : Formula W) : Formula W :=
  (fun n h => z.1 n h * (∏ w, ((h w).descFactorial (c w) : ℝ)) /
      (n.descFactorial q : ℝ), (∏ w, π w ^ c w) * z.2)

def formulas (r : ℕ) : Finset (Formula W) :=
  ((univ : Finset (W → Fin (2*r+1))) ×ˢ edgeFormulas rev port p r).image
    fun t => assemble π (∑ w, (t.1 w).val) (fun w => (t.1 w).val) t.2

theorem formula (P : Marked.Pattern n d) (x : Fin n → W) :
    ∃ z ∈ formulas rev port π p P.card,
      (∀ h, z.1 n h = (n:ℝ)^P.card * multiplier rev port P x h *
        placements x (vertices P) h / (n.descFactorial (vertices P).card : ℝ)) ∧
      z.2 = (∏ v ∈ vertices P, π (x v)) * Marked.weight (kernel d rev port p) x P := by
  obtain ⟨z,hz,eq,ev⟩ := edge_formula rev port p x P.toList
  rw [length_toList] at hz
  simp only [length_toList] at eq
  have cap : (vertices P).card ≤ 2*P.card := by
    rw [vertices,two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  let c (w : W) : Fin (2*P.card+1) :=
    ⟨uses x (vertices P) w,Nat.lt_succ_of_le ((card_filter_le _ _).trans cap)⟩
  have size : (∑ w, (c w).val) = (vertices P).card := by
    simpa [c,uses] using sum_fiberwise (vertices P) x (fun _ => (1:ℕ))
  refine ⟨_,mem_image_of_mem _ (a:=(c,z)) (mem_product.mpr ⟨mem_univ c,hz⟩),?_,?_⟩
  · intro h
    simp only [assemble,size,eq]
    rfl
  · have a : (∏ w, π w ^ (c w).val) = ∏ v ∈ vertices P, π (x v) := by
      rw [← prod_fiberwise (vertices P) x (fun v => π (x v))]
      refine prod_congr rfl fun w _ => ?_
      rw [prod_congr rfl (fun v hv => congrArg π (mem_filter.mp hv).2),prod_const]
      rfl
    simp only [assemble,a,ev,prod_map_toList]
    rfl

end Response.Regular.PairingLimit.Planted
