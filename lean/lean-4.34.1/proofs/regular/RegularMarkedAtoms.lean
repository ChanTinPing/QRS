module

public import RegularMarkedPins
@[expose] public section

/-! It suffices to estimate one prescribed word at each incident vertex.
All bounds below are for fixed numbers of prescribed edges. -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Marked

private theorem nodup_of_paired {U : Type} (m : U → U)
    (hi : Function.Involutive m) (hf : ∀ i, m i ≠ i) (L : List (U × U))
    (hL : L.Nodup) (ho : ∀ e ∈ L, e.swap ∉ L) (hp : ∀ e ∈ L, m e.1 = e.2) :
    (endpoints L).Nodup := by
  induction L with
  | nil => simp [endpoints]
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    have e : m a = b := hp _ (List.mem_cons_self ..)
    have back : m b = a := e ▸ hi a
    have ne : a ≠ b := fun h => hf a (e.trans h.symm)
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp hL
    have inv : (b,a) ∉ l := fun h => ho _ (List.mem_cons_self ..) (List.mem_cons_of_mem _ h)
    have aux (c) (h : c ∈ endpoints l) :
        (c,m c) ∈ l ∨ (m c,c) ∈ l := by
      obtain ⟨⟨u,v⟩,hv,hc⟩ := List.mem_flatMap.mp h
      have q : m u = v := hp _ (List.mem_cons_of_mem _ hv)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl
      · exact Or.inl (by rw [q]; exact hv)
      · exact Or.inr (by rw [← q,hi u]; simpa only [q] using hv)
    have ha : a ∉ endpoints l := by
      intro h
      have t := aux _ h
      rw [e] at t
      exact t.elim hn inv
    have hb : b ∉ endpoints l := by
      intro h
      have t := aux _ h
      rw [back] at t
      exact t.elim inv hn
    have t := ih nd (fun p h₁ h₂ =>
      ho p (List.mem_cons_of_mem _ h₁) (List.mem_cons_of_mem _ h₂))
      (fun p h => hp _ (List.mem_cons_of_mem _ h))
    change (a :: b :: endpoints l).Nodup
    exact List.nodup_cons.mpr ⟨by simp [ne,ha],List.nodup_cons.mpr ⟨hb,t⟩⟩

theorem nodup_of_pinned {d n : ℕ} {m : socket n d → socket n d}
    (hi : Function.Involutive m) (hf : ∀ i, m i ≠ i) {P : Pattern n d}
    (ho : oriented P) (hp : pinned m P) : (endpoints P.toList).Nodup :=
  nodup_of_paired m hi hf P.toList P.nodup_toList
    (by simpa only [mem_toList,oriented] using ho)
    (by simpa only [mem_toList,pinned] using hp)

variable {W : Type} [Fintype W] {n d : ℕ}

private theorem finite_bound (K : Kernel d W) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i j x y, K i j x y ≤ B ∧ -K i j x y ≤ B := by
  let f (z : Fin d × Fin d × W × W) := |K z.1 z.2.1 z.2.2.1 z.2.2.2|
  refine ⟨1 + ∑ z, f z,le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _),?_⟩
  intro i j x y
  have b : |K i j x y| ≤ ∑ z, f z :=
    single_le_sum (f:=f) (fun _ _ => abs_nonneg _) (mem_univ (i,j,x,y))
  constructor <;> linarith only [b,le_abs_self (K i j x y),neg_le_abs (K i j x y)]

private theorem mean_bound (π : W → ℝ) (K : Kernel d W)
    (hπ0 : ∀ x, 0 ≤ π x) (hπ : ∑ x, π x = 1)
    {B : ℝ} (hb : ∀ i j x y, K i j x y ≤ B ∧ -K i j x y ≤ B)
    (P : Pattern n d) :
    mean π (fun x => weight K x P) ≤ B^P.card := by
  have h (x : Fin n → W) : weight K x P ≤ B^P.card := by
    refine (le_abs_self _).trans ?_
    rw [weight,Finset.abs_prod,← prod_const]
    apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro e _
    exact abs_le.mpr ⟨neg_le.mp (hb _ _ _ _).2,(hb _ _ _ _).1⟩
  refine (sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (h x)
    (prod_nonneg fun v _ => hπ0 (x v)))).trans_eq ?_
  rw [← sum_mul,← Fintype.prod_sum (κ:=fun _ : Fin n => W) (fun _ x => π x)]
  simp [hπ]

private theorem vertices_cap (P : Pattern n d) : (vertices P).card ≤ 2*P.card := by
  rw [vertices,two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

variable {S : ℕ → Type} [∀ n, Fintype (S n)]
    (w : (n : ℕ) → S n → ℝ)
    (m : (n : ℕ) → S n → socket n d → socket n d)
    (tape : (n : ℕ) → S n → Fin n → W)
    (π : W → ℝ) (K : Kernel d W)

/-- Only the histogram of the words fixed on `vertices P` and the specified
port likelihoods enter the right hand side. No global tail bound is required. -/
def AtomLaw : Prop :=
  ∀ r : ℕ, ∃ err : ℕ → ℝ, Tendsto err (admissible d) (𝓝 0) ∧
    ∀ᶠ n in admissible d, ∀ P : Pattern n d, P.card = r → oriented P →
      (endpoints P.toList).Nodup → ∀ x : Fin n → W,
        |(n:ℝ)^r * (∑ ω, if pinned (m n ω) P ∧ ∀ v ∈ vertices P, tape n ω v = x v
          then w n ω else 0) - (∏ v ∈ vertices P, π (x v)) * weight K x P| ≤ err n

private theorem event (x₀ : W) (hπ : ∑ x, π x = 1)
    (P : Pattern n d) {err : ℝ} (hn : 0 ≤ err)
    (h : ∀ x : Fin n → W,
        |(n:ℝ)^P.card * (∑ ω, if pinned (m n ω) P ∧ ∀ v ∈ vertices P, tape n ω v = x v
          then w n ω else 0) - (∏ v ∈ vertices P, π (x v)) * weight K x P| ≤ err)
    (f : (Fin n → W) → Prop) (hf : reads P f) :
    |(n:ℝ)^P.card * (∑ ω, if pinned (m n ω) P ∧ f (tape n ω) then w n ω else 0) -
      mean π (localWeight K P f)| ≤ (Fintype.card W : ℝ)^(vertices P).card * err := by
  let V := vertices P
  let cut (x : Fin n → W) : ↥V → W := fun v => x v
  let put (y : ↥V → W) (v : Fin n) : W := if hv : v ∈ V then y ⟨v,hv⟩ else x₀
  have inv (x : Fin n → W) (v) (hv : v ∈ V) : put (cut x) v = x v := by
    simp [put,cut,hv]
  have loc (x) : localWeight K P f (put (cut x)) = localWeight K P f x := by
    have e : weight K (put (cut x)) P = weight K x P := weight_reads K P _ _ (inv x)
    simp only [localWeight,hf _ _ (inv x),e]
  have mu : mean π (localWeight K P f) =
      mean π (fun y : ↥V → W => localWeight K P f (put y)) := by
    rw [← mean_restrict π hπ V]
    exact congrArg (mean π) (funext fun x => (loc x).symm)
  let a (y : ↥V → W) := ∑ ω,
    if pinned (m n ω) P ∧ cut (tape n ω) = y then w n ω else 0
  have e (y : ↥V → W) :
      |(n:ℝ)^P.card * a y - (∏ v, π (y v)) * weight K (put y) P| ≤ err := by
    have eq (ω) : (∀ v ∈ vertices P, tape n ω v = put y v) ↔ cut (tape n ω) = y := by
      exact ⟨fun l => funext fun v => by simpa [put,v.property] using l v v.property,
        fun l v hv => by simpa [put,V,hv,cut] using congrFun l ⟨v,hv⟩⟩
    have b : (∏ v ∈ vertices P, π (put y v)) = ∏ v, π (y v) := by
      rw [← Finset.prod_coe_sort V (fun v => π (put y v))]
      exact prod_congr rfl fun v _ => by simp [put,v.property]
    simpa only [a,eq,b] using h (put y)
  have cut_sum :
      (∑ ω, if pinned (m n ω) P ∧ f (tape n ω) then w n ω else 0) =
      ∑ y : ↥V → W, if f (put y) then a y else 0 := by
    unfold a
    conv_rhs => rw [← sum_filter,sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    have he := hf _ _ (inv (tape n ω))
    by_cases h : pinned (m n ω) P <;> simp [h,he]
  rw [cut_sum,mu,mean,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have step (y : ↥V → W) :
      |(n:ℝ)^P.card * (if f (put y) then a y else 0) -
        (∏ v, π (y v)) * localWeight K P f (put y)| ≤ err := by
    by_cases b : f (put y)
    · simpa only [localWeight,ite_eq_left b] using e y
    · simp [b,localWeight,hn]
  refine (sum_le_sum (fun y _ => step y)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]

/-- Fixed-pattern probabilities with specified incident words imply the
full local law, including a uniform bound even for incompatible pins. -/
theorem pinLaw_of_atoms (hπ0 : ∀ x, 0 ≤ π x) (hπ : ∑ x, π x = 1)
    (hmatch : ∀ᶠ n in admissible d, ∀ ω, Function.Involutive (m n ω) ∧
      ∀ i, m n ω i ≠ i)
    (hatoms : AtomLaw w m tape π K) : PinLaw w m tape π K := by
  have hn : Nonempty W := by
    by_contra! h
    simp at hπ
  obtain ⟨x₀⟩ := hn
  obtain ⟨B,hB,cap⟩ := finite_bound K
  choose err lim good using hatoms
  intro t
  let e (n : ℕ) := ∑ r ∈ range (t+1), |err r n|
  have en (n) : 0 ≤ e n := sum_nonneg fun _ _ => abs_nonneg _
  have decay : Tendsto e (admissible d) (𝓝 0) := by
    have h := tendsto_finsetSum (f:=fun r n => |err r n|) (range (t+1)) (fun r _ => (lim r).abs)
    simpa only [abs_zero,sum_const_zero] using h
  let D := (Fintype.card W : ℝ)^(2*t)
  have tail : Tendsto (fun n => D*e n) (admissible d) (𝓝 0) := by
    simpa only [mul_zero] using decay.const_mul D
  refine ⟨B^t+1,_,by positivity,tail,?_⟩
  have all := (eventually_all_finite (range (t+1)).finite_toSet).2 (fun r _ => good r)
  filter_upwards [all,hmatch,tail.eventually (gt_mem_nhds zero_lt_one)] with n a mate small
  intro P card ho
  have ev (nd : (endpoints P.toList).Nodup) (f : (Fin n → W) → Prop) (hf : reads P f) :
      |(n:ℝ)^P.card * (∑ ω, if pinned (m n ω) P ∧ f (tape n ω) then w n ω else 0) -
        mean π (localWeight K P f)| ≤ D*e n := by
    have hmem : P.card ∈ range (t+1) := mem_range.mpr (by omega)
    have h := a _ hmem P rfl ho nd
    refine le_trans (event w m tape π K x₀ hπ P (en n) (fun x =>
      (h x).trans ((le_abs_self _).trans (single_le_sum (f:=fun r => |err r n|)
        (fun _ _ => abs_nonneg _) hmem))) f hf) ?_
    have hw : (1:ℝ) ≤ Fintype.card W := by
      exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty W from ⟨x₀⟩)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw
      ((vertices_cap P).trans (Nat.mul_le_mul_left 2 card))) (en n)
  refine ⟨?_,ev⟩
  by_cases nd : (endpoints P.toList).Nodup
  · have u := (abs_le.mp (ev nd (fun _ => True) (fun _ _ _ => Iff.rfl))).2
    have full : localWeight K P (fun _ => True) = fun x => weight K x P := by
      funext x
      simp [localWeight]
    simp only [and_true,full] at u
    have b := (mean_bound π K hπ0 hπ cap P).trans (pow_le_pow_right₀ hB card)
    linarith only [u,b,small]
  · have empty (ω) : ¬ pinned (m n ω) P :=
      fun h => nd (nodup_of_pinned (mate ω).1 (mate ω).2 ho h)
    simp only [ite_eq_right (empty _),sum_const_zero,mul_zero]
    positivity

#print axioms pinLaw_of_atoms
end Response.Regular.PairingLimit.Marked
