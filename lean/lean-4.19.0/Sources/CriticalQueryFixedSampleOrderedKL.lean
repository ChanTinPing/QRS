module

public import CriticalQueryFixedSampleOrderedBits
public import CriticalQueryFiniteKL
@[expose] public section

/-!
# Relative entropy of the actual fixed-size ordered-bit law
This executes the chain rule on the real finite sample, not on an assumed
conditional sampling oracle. The conditional mean is taken over one original
uniform retained set.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
variable {V : Type*} [DecidableEq V]
noncomputable section

theorem head_contains_iff (S : Finset V) (x : V) (b : Bool) :
    S ∩ {x} = yesOf x b ↔ decide (x ∈ S) = b := by
  cases b with
  | true => simp [yesOf,inter_eq_right]
  | false =>
    simp only [yesOf,Bool.false_eq_true,if_false,decide_eq_false_iff_not]
    constructor
    · intro he hx
      have h : x ∈ S ∩ {x} := mem_inter.mpr ⟨hx,mem_singleton_self x⟩
      rw [he] at h
      exact not_mem_empty _ h
    · intro hn
      exact eq_empty_iff_forall_not_mem.mpr fun y h =>
        hn (by simpa only [mem_singleton.mp (mem_inter.mp h).2] using (mem_inter.mp h).1)

theorem head_four_budget (U S : Finset V) (k : ℕ) (x : V) (b : Bool)
    (hS : S ∈ U.powersetCard k) (hb : decide (x ∈ S) = b) :
    (yesOf x b).card ≤ k ∧ k-(yesOf x b).card ≤ (U.erase x).card := by
  have ha := (head_contains_iff S x b).mpr hb
  have hs : S ∈ fiber U {x} (yesOf x b) k :=
    mem_fiber.mpr ⟨(mem_powersetCard.mp hS).1,(mem_powersetCard.mp hS).2,ha⟩
  have hm := mem_powersetCard.mp (fiber_remove hs)
  have hU : U \ {x} = U.erase x := by ext y; simp [and_comm]
  refine ⟨?_, ?_⟩
  · rw [← ha, ← (mem_powersetCard.mp hS).2]
    exact card_le_card inter_subset_left
  · rw [← hU, ← hm.2]
    exact card_le_card hm.1

theorem sliceMean_head (U : Finset V) (k : ℕ) (x : V)
    (hx : x ∈ U) (hk : k ≤ U.card) (f : Bool → Finset V → ℝ) :
    sliceMean U k (fun S => f (decide (x ∈ S)) (S.erase x)) =
      ∑ b : Bool, (if b then (k : ℝ)/U.card else 1-(k : ℝ)/U.card) *
        sliceMean (U.erase x) (k-(yesOf x b).card) (f b) := by
  classical
  have he (S : Finset V) :
    f (decide (x ∈ S)) (S.erase x) =
      ∑ b : Bool, if S ∩ {x} = yesOf x b then f b (S.erase x) else 0 := by
    simp only [head_contains_iff]
    simp [eq_comm,em (x ∈ S)]
  simp only [he,sliceMean_sum]
  apply sum_congr rfl
  intro b _
  by_cases hf : (yesOf x b).card ≤ k ∧ k-(yesOf x b).card ≤ (U.erase x).card
  · have hU : U \ {x} = U.erase x := by ext y; simp [and_comm]
    have hS (S : Finset V) : S \ {x} = S.erase x := by ext y; simp [and_comm]
    have hb : yesOf x b ⊆ {x} := by cases b <;> simp [yesOf]
    have h1 := sliceMean_batch U {x} (yesOf x b) k (singleton_subset_iff.mpr hx) hb hf.1 hk
      (by simpa only [hU] using hf.2) (f b)
    simp only [hU,hS] at h1
    have h2 := sliceMean_batch U {x} (yesOf x b) k (singleton_subset_iff.mpr hx) hb hf.1 hk
      (by simpa only [hU] using hf.2) (fun _ => (1:ℝ))
    simp only [hU,sliceMean_one _ _ hf.2,mul_one,bits_head_weight U k x hx hk b] at h2
    rw [h1,h2]
  · have hn (S : Finset V) (hS : S ∈ U.powersetCard k) :
        S ∩ {x} ≠ yesOf x b :=
      fun he => hf (head_four_budget U S k x b hS ((head_contains_iff S x b).mp he))
    have hzero : sliceMean U k (fun S => if S ∩ {x} = yesOf x b then (1:ℝ) else 0) = 0 := by
      unfold sliceMean
      rw [sum_eq_zero (fun S hS => if_neg (hn S hS)),zero_div]
    rw [← bits_head_weight U k x hx hk b,hzero,zero_mul,sliceMean]
    rw [sum_eq_zero (fun S hS => if_neg (hn S hS)),zero_div]

def iid (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (n : ℕ) :
    FiniteLaw (Path Bool n) := pathLaw (fun _ => bern q h0 h1) [] n

theorem const_pathLaw (p : FiniteLaw Bool) (h : List Bool) (n : ℕ) :
    pathLaw (fun _ => p) h n = pathLaw (fun _ => p) [] n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    unfold pathLaw
    congr 1
    funext x
    rw [ih (x::h), ih [x]]

theorem iid_succ (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (n : ℕ) :
    iid q h0 h1 (n+1) = join (bern q h0 h1) (fun _ => iid q h0 h1 n) := by
  unfold iid
  rw [pathLaw]
  congr 1
  funext x
  exact const_pathLaw _ _ n

theorem bern_pos (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (b : Bool) :
    0 < (bern q h0.le h1.le).mass b := by
  cases b <;> simp [bern,h0,sub_pos.mpr h1]

theorem KL_bern (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    KL (bern a ha ha1) (bern b hb hb1) = bernKL a b := by
  simp [KL,Fintype.sum_bool,bern,bernKL,add_comm]

/-- The sum of the stepwise divergences, evaluated along one true retained
set S. Given S, the change of remaining quota is deterministic. -/
def charge (q : ℝ) : (xs : List V) → Finset V → ℕ → Finset V → ℝ
  | [],_,_,_ => 0
  | x::xs,U,k,S =>
    bernKL ((k : ℝ)/U.card) q +
      charge q xs (U.erase x) (k-(yesOf x (decide (x ∈ S))).card) (S.erase x)

theorem KL_bitsLaw_eq_charge (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (xs : List V) (hn : xs.Nodup) (U : Finset V) (k : ℕ) (hk : k ≤ U.card)
    (hu : ∀ x ∈ xs, x ∈ U) :
    KL (bitsLaw U k xs hk) (iid q h0.le h1.le xs.length) =
      sliceMean U k (charge q xs U k) := by
  classical
  induction xs generalizing U k with
  | nil =>
    have hmass (w : Path Bool ([] : List V).length) : bitsMass U k [] w = 1 := by
      have he : readBits ([] : List V) = fun _ => w := by funext S; cases w; rfl
      simp only [bitsMass, he, if_pos rfl]
      exact sliceMean_one U k hk
    simp [KL, iid,pathLaw,nilLaw,charge,sliceMean,xlog,show (1:ℝ)≠0 by norm_num,
      show ∀ w, (bitsLaw U k [] hk).mass w = 1 from hmass]
  | cons x xs ih =>
    have hx := hu x (by simp)
    have htails : ∀ y ∈ xs, y ∈ U.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨fun hh => (List.nodup_cons.mp hn).1 (hh ▸ hy),
        hu y (by simp [hy])⟩
    have hq0 : 0 ≤ (k : ℝ)/U.card := by positivity
    have hq1 : (k : ℝ)/U.card ≤ 1 :=
      (div_le_one (by exact_mod_cast card_pos.mpr ⟨x,hx⟩)).mpr (by exact_mod_cast hk)
    change KL (bitsLaw U k (x::xs) hk) (iid q h0.le h1.le (xs.length+1)) = _
    have hip (w : Path Bool xs.length) : 0 < (iid q h0.le h1.le xs.length).mass w :=
      positive_pathLaw _ (fun _ => bern_pos q h0 h1) [] xs.length w
    rw [bitsLaw_cons U k x xs hx hk, iid_succ,
      KL_join _ _ _ _ (bern_pos q h0 h1) (fun _ => hip), KL_bern]
    have hre :
        charge q (x::xs) U k = fun S =>
          bernKL ((k : ℝ)/U.card) q +
            charge q xs (U.erase x) (k-(yesOf x (decide (x ∈ S))).card) (S.erase x) := rfl
    rw [hre,sliceMean_add,sliceMean_const U k hk,sliceMean_head U k x hx hk
      (fun b T => charge q xs (U.erase x) (k-(yesOf x b).card) T)]
    congr 1
    apply sum_congr rfl
    intro b _
    change (if b then (k : ℝ)/U.card else 1-(k : ℝ)/U.card) *
      KL (tailBits U k x xs b) (iid q h0.le h1.le xs.length) =
      (if b then (k : ℝ)/U.card else 1-(k : ℝ)/U.card) * _
    by_cases ht : k-(yesOf x b).card ≤ (U.erase x).card
    · rw [tailBits,dif_pos ht,ih (List.nodup_cons.mp hn).2 _ _ ht htails]
    · have hf (S : Finset V) (hS : S ∈ U.powersetCard k) :
        S ∩ {x} ≠ yesOf x b := fun he =>
        ht (head_four_budget U S k x b hS ((head_contains_iff S x b).mp he)).2
      have hzero : sliceMean U k (fun S => if S ∩ {x} = yesOf x b then (1:ℝ) else 0) = 0 := by
        unfold sliceMean
        rw [sum_eq_zero (fun S hS => if_neg (hf S hS)),zero_div]
      rw [← bits_head_weight U k x hx hk b,hzero,zero_mul,zero_mul]


theorem erase_batch_rate (U B S : Finset V) (k : ℕ) (x : V) (hS : S ∈ U.powersetCard k) :
    afterRate (U.erase x) B (S.erase x) (k-(yesOf x (decide (x ∈ S))).card) =
      afterRate U (insert x B) S k := by
  classical
  let b := decide (x ∈ S)
  have hcard := (head_four_budget U S k x b hS rfl).1
  have heU : U.erase x \ B = U \ insert x B := by
    ext y
    simp only [mem_sdiff,mem_erase,mem_insert,not_or]
    tauto
  have heS : (S ∩ insert x B).card =
       (S.erase x ∩ B).card + (yesOf x b).card := by
    by_cases hx : x ∈ S
    · have hs : S ∩ insert x B = insert x (S.erase x ∩ B) := by
        ext y
        simp only [mem_inter,mem_insert,mem_erase]
        constructor
        · rintro ⟨hy,h | h⟩
          · exact Or.inl h
          · by_cases h' : y = x
            · exact Or.inl h'
            · exact Or.inr ⟨⟨h',hy⟩,h⟩
        · rintro (rfl | ⟨⟨_,hy⟩,h⟩)
          · exact ⟨hx,Or.inl rfl⟩
          · exact ⟨hy,Or.inr h⟩
      have hn : x ∉ S.erase x ∩ B := fun h => not_mem_erase _ _ (mem_inter.mp h).1
      rw [hs, card_insert_of_not_mem hn]
      simp [b, hx,yesOf]
    · have hs : S ∩ insert x B = S.erase x ∩ B := by
        rw [erase_eq_of_not_mem hx]
        ext y
        simp only [mem_inter,mem_insert]
        constructor
        · rintro ⟨hy,hz | hz⟩
          · exact (hx (hz ▸ hy)).elim
          · exact ⟨hy,hz⟩
        · rintro ⟨hy,hz⟩
          exact ⟨hy,Or.inr hz⟩
      simp [hs,b,hx,yesOf]
  change afterRate (U.erase x) B (S.erase x) (k-(yesOf x b).card) =
    afterRate U (insert x B) S k
  rw [afterRate,afterRate,heU,Nat.cast_sub hcard,heS,Nat.cast_add]
  ring

/-- The accumulated ledger KL is exactly the sum with deterministic sets of
previous query labels, all read from the same original uniform sample. -/
theorem charge_eq_index_sum (q : ℝ) (xs : List V) (U S : Finset V) (k : ℕ)
    (hS : S ∈ U.powersetCard k) :
    charge q xs U k S =
      ∑ i : Fin xs.length, bernKL (afterRate U (xs.take i.val).toFinset S k) q := by
  induction xs generalizing U S k with
  | nil => simp [charge]
  | cons x xs ih =>
    let b := decide (x ∈ S)
    have hs : S ∈ fiber U {x} (yesOf x b) k :=
      mem_fiber.mpr ⟨(mem_powersetCard.mp hS).1,(mem_powersetCard.mp hS).2,
        (head_contains_iff S x b).mpr rfl⟩
    have hU : U \ {x} = U.erase x := by ext z; simp [and_comm]
    have hS' : S \ {x} = S.erase x := by ext z; simp [and_comm]
    have hf := fiber_remove hs
    rw [hU,hS'] at hf
    change bernKL ((k : ℝ)/U.card) q +
      charge q xs (U.erase x) (k-(yesOf x b).card) (S.erase x) =
      ∑ i : Fin (xs.length+1), bernKL (afterRate U ((x::xs).take i.val).toFinset S k) q
    rw [ih _ _ _ hf,Fin.sum_univ_succ]
    simp only [Fin.val_zero,List.take_zero,List.toFinset_nil,
      afterRate, inter_empty,card_empty,Nat.cast_zero,sub_zero,sdiff_empty] at *
    congr 1
    apply sum_congr rfl
    intro i _
    have h := erase_batch_rate U (xs.take i.val).toFinset S k x hS
    simpa only [Fin.val_succ,List.take_succ_cons,List.toFinset_cons,afterRate] using
      congrArg (fun z => bernKL z q) h

/-- End-to-end TV for the entire ordered response vector of a real uniformly
chosen fixed-size sample versus independent Bernoulli bits of the same
marginal. The number of queried host labels is m; none is repeated. -/
theorem bitsLaw_tv_to_iid (U : Finset V) (k : ℕ) (xs : List V)
    (hn : xs.Nodup) (hu : ∀ x ∈ xs, x ∈ U) (hm : xs.length < U.card)
    (hk : k+1 < U.card) :
    let q := ((k : ℝ)+1)/U.card
    have hq0 : 0 < q := by
      have hU : (0 : ℝ) < U.card := by exact_mod_cast Nat.zero_lt_of_lt hk
      dsimp [q]
      positivity
    have hq1 : q < 1 := by
      have hU : (0 : ℝ) < U.card := by exact_mod_cast Nat.zero_lt_of_lt hk
      exact (div_lt_one hU).mpr (by exact_mod_cast hk)
    EventTVBound (bitsLaw U (k+1) xs hk.le).mass (iid q hq0.le hq1.le xs.length).mass
      ((xs.length : ℝ) / ((U.card : ℝ) - xs.length)) := by
  dsimp only
  let q : ℝ := ((k : ℝ)+1)/U.card
  have hU : (0 : ℝ) < U.card := by exact_mod_cast Nat.zero_lt_of_lt hk
  have h0 : 0 < q := by dsimp [q]; positivity
  have h1 : q < 1 := (div_lt_one hU).mpr (by exact_mod_cast hk)
  let seen (i : Fin xs.length) := (xs.take i.val).toFinset
  have hsub (i : Fin xs.length) : seen i ⊆ U := by
    intro z hz
    exact hu z (List.mem_of_mem_take (List.mem_toFinset.mp hz))
  have hcard (i : Fin xs.length) : (seen i).card ≤ xs.length := by
    exact (List.toFinset_card_le _).trans (by simp)
  have he :
      sliceMean U (k+1) (charge q xs U (k+1)) =
        ∑ i, sliceMean U (k+1) (fun S => bernKL (afterRate U (seen i) S (k+1)) q) := by
    rw [← sliceMean_sum]
    unfold sliceMean
    congr 1
    exact sum_congr rfl fun S hS => charge_eq_index_sum q xs U S (k+1) hS
  let p := bitsLaw U (k+1) xs hk.le
  let r := iid q h0.le h1.le xs.length
  have hK : KL p r ≤ ((xs.length : ℝ)/((U.card : ℝ)-xs.length))^2 := by
    exact (KL_bitsLaw_eq_charge q h0 h1 xs hn U (k+1) hk.le hu).trans_le
      (he.trans_le (all_next_KL_charges U xs.length k seen hsub hcard hm hk))
  have hP : ∀ w, 0 < r.mass w :=
    positive_pathLaw _ (fun _ => bern_pos q h0 h1) [] xs.length
  intro s
  exact (eventTVBound_hsq p r s).trans (by
    rw [← Real.sqrt_sq (div_nonneg (by positivity)
      (by exact sub_nonneg.mpr (by exact_mod_cast hm.le)) :
        0 ≤ (xs.length : ℝ)/((U.card : ℝ)-xs.length))]
    exact Real.sqrt_le_sqrt ((hsq_le_KL p r hP).trans hK))

#print axioms charge_eq_index_sum
#print axioms bitsLaw_tv_to_iid

#print axioms sliceMean_head
#print axioms KL_bitsLaw_eq_charge
end
end JSP960.CriticalQuery.FixedSample

