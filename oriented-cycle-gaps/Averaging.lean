module

public import YK3

@[expose] public section

namespace YK3.Averaging
open Finset
noncomputable section

variable {V W : Type} [Fintype V] [Fintype W]

def avg (f : V → ℝ) := (∑ i, f i) / Fintype.card V

lemma avg_mono {f g : V → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

lemma avg_abs (f : V → ℝ) : |avg f| ≤ avg (fun i => |f i|) := by
  unfold avg
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ Fintype.card V by positivity)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

@[simp] lemma avg_const [Nonempty V] (x : ℝ) : avg (fun _ : V => x) = x := by
  have h := Fintype.card_pos (α := V)
  simp [avg, mul_div_cancel_left₀, h.ne']

lemma avg_add (f g : V → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  simp [avg, sum_add_distrib, add_div]

lemma avg_sub (f g : V → ℝ) : avg (fun i => f i - g i) = avg f - avg g := by
  simp [avg, sum_sub_distrib, sub_div]

lemma avg_mul (a : ℝ) (f : V → ℝ) : avg (fun i => a * f i) = a * avg f := by
  simp [avg, ← mul_sum, mul_div_assoc]

omit [Fintype W] in
lemma avg_sum (s : Finset W) (f : W → V → ℝ) :
    avg (fun i => ∑ a ∈ s, f a i) = ∑ a ∈ s, avg (f a) := by
  unfold avg
  rw [sum_comm, sum_div]

lemma avg_comm (f : V → W → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  unfold avg
  rw [← sum_div, ← sum_div, sum_comm, div_right_comm]

variable [DecidableEq W]

variable [Nonempty V]

/-- Swap a fresh vertex with one fixed slot of a uniformly chosen word. -/
lemma resample (a : W) (f : (W → V) → ℝ) :
    avg (fun i => avg (fun x => f (Function.update x a i))) = avg f := by
  let e : V × (W → V) ≃ V × (W → V) := {
    toFun p := (p.2 a, Function.update p.2 a p.1)
    invFun p := (p.2 a, Function.update p.2 a p.1)
    left_inv := by intro p; simp
    right_inv := by intro p; simp }
  have h := Equiv.sum_comp e (fun p => f p.2)
  rw [← univ_product_univ, sum_product, sum_product] at h
  unfold avg
  rw [← sum_div]
  dsimp [e] at h
  rw [h]
  simp
  rw [div_right_comm, mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_pos.ne')]

lemma avg_slot (a : W) (f : V → ℝ) :
    avg (fun x : W → V => f (x a)) = avg f := by
  rw [← resample a]
  simp

lemma avg_edge (a b : W) (hab : a ≠ b) (s : V → V → ℝ) :
    avg (fun x : W → V => s (x a) (x b)) = avg (fun i => avg (s i)) := by
  rw [← resample a]
  simp [Ne.symm hab, avg_slot]

variable {k : ℕ} (s : V → V → ℝ)

def total (x : Fin k → V) : ℝ := ∑ a, s (x a) (x (finRotate k a))

def row (i : V) := avg (s i)

def cond (a b : Fin k) (i j : V) :=
  avg (fun x : Fin k → V => total s (Function.update (Function.update x a i) b j))

/-- Changing the second conditioned vertex affects just two consecutive edges. -/
lemma cond_diff (a b c : Fin k) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : finRotate k a = b) (ht : finRotate k b = c) (i j l : V) :
    cond s a b i j - cond s a b i l = s i j - s i l + (row s j - row s l) := by
  have H (x : Fin k → V) :
      total s (Function.update (Function.update x a i) b j) -
        total s (Function.update (Function.update x a i) b l) =
          s i j - s i l + (s j (x c) - s l (x c)) := by
    unfold total
    rw [← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ a),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hab,mem_univ b⟩)]
    have hz (d : Fin k) (hd : d ∈ ((univ.erase a).erase b)) :
        d ≠ b ∧ finRotate k d ≠ b :=
      ⟨(mem_erase.mp hd).1, fun h => (mem_erase.mp (mem_erase.mp hd).2).1
        ((finRotate k).injective (h.trans hr.symm))⟩
    rw [sum_eq_zero (fun d hd => by simp [-finRotate_apply, (hz d hd).1, (hz d hd).2])]
    simp [hr, ht, hab, Ne.symm hac, Ne.symm hbc]
  unfold cond row
  rw [← avg_sub]
  simp_rw [H]
  rw [avg_add, avg_const, avg_sub, avg_slot, avg_slot]

/-- Average the difference of two conditional means over the replacement vertex.
The resulting one-coordinate conditional mean is the row average of the first. -/
lemma deviation (a b c : Fin k) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : finRotate k a = b) (ht : finRotate k b = c) (hm : avg (row s) ≤ 0) :
    avg (fun i => avg (fun j => |s i j - (row s i - row s j)|)) ≤
      2 * avg (fun x : Fin k → V => |total s x|) - avg (row s) := by
  let B := cond s a b
  have hb : avg (fun i => avg (fun j => |B i j|)) ≤
      avg (fun x : Fin k → V => |total s x|) := by
    have he := resample b (fun x => |total s x|)
    rw [← he]
    apply le_of_le_of_eq (avg_mono (fun i => avg_mono (fun j =>
      avg_abs (fun x : Fin k → V => total s (Function.update (Function.update x a i) b j)))))
    rw [avg_comm]
    congr 1
    funext j
    exact resample a (fun x => |total s (Function.update x b j)|)
  have H (i j : V) : |s i j - (row s i - row s j)| ≤
      |B i j| + avg (fun l => |B i l|) - avg (row s) := by
    have he : s i j - (row s i - row s j) = B i j - avg (B i) + avg (row s) := by
      have h := congrArg avg (funext (cond_diff s a b c hab hac hbc hr ht i j))
      simp only [avg_sub, avg_add, avg_const] at h
      change B i j - avg (B i) = s i j - row s i + (row s j - avg (row s)) at h
      linarith
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonpos hm, sub_eq_add_neg]
    exact add_le_add ((abs_sub _ _).trans (add_le_add le_rfl (avg_abs _))) le_rfl
  apply (avg_mono fun i => avg_mono (H i)).trans
  simp only [avg_sub, avg_add, avg_const]
  linarith

def eps (k : ℕ) : ℝ := 1 / (6 * (2 * (k : ℝ) + 1))

def price (k : ℕ) (T : ℝ → ℝ) (x : ℝ) := (1:ℝ)/2 - (1:ℝ)/2*x + eps k * T x

lemma avg_price (T : ℝ → ℝ) (L : ∀ x y, T y - T x ≤ 3 * |x-y|)
    (psd : 0 ≤ avg (fun i => avg (fun j => T (row s i - row s j))))
    (R : ℝ) (dev : avg (fun i => avg (fun j => |s i j - (row s i - row s j)|)) ≤
      R - (2 * (k:ℝ) + 1) * avg (row s)) :
    1/2 - 3 * eps k * R ≤ avg (fun i => avg (fun j => price k T (s i j))) := by
  have h := avg_mono fun i => avg_mono fun j => L (s i j) (row s i - row s j)
  simp only [avg_sub, avg_mul] at h
  simp only [price, avg_add, avg_sub, avg_const, avg_mul]
  have he : 3 * eps k * ((2:ℝ) * k + 1) = 1/2 := by
    unfold eps
    field_simp
    norm_num
  have hp : 0 ≤ eps k := by unfold eps; positivity
  unfold row at *
  linarith only [mul_le_mul_of_nonneg_left h hp, mul_le_mul_of_nonneg_left dev hp,
    mul_nonneg hp psd, congrArg (fun x => x * avg (fun i => avg (s i))) he]

lemma deleted_cost [DecidableEq V] (T : ℝ → ℝ) (hT : T 0 = 1) (hd : ∀ i, s i i = 0)
    (d : V → V → ℝ) (cost : ∀ i j, i ≠ j → price k T (s i j) ≤ d i j)
    (R : ℝ) (p : 1/2 - 3 * eps k * R ≤ avg (fun i => avg (fun j => price k T (s i j)))) :
    (Fintype.card V : ℝ) * (((Fintype.card V : ℝ)-1)/2 -
      3 * eps k * R * Fintype.card V - eps k) ≤ ∑ i, ∑ j ∈ univ.erase i, d i j := by
  have N : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold avg at p
  rw [← sum_div, le_div_iff₀ N, le_div_iff₀ N] at p
  have H := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ.erase i)
    (fun j hj => cost i j (Ne.symm (mem_erase.mp hj).1)))
  simp_rw [sum_erase_eq_sub (mem_univ _), hd] at H
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at H
  simp only [price, hT] at H p
  simp_rw [sum_erase_eq_sub (mem_univ _)]
  linarith

lemma rotate_ne (hk : 3 ≤ k) (a : Fin k) : a ≠ finRotate k a := by
  cases k with
  | zero => omega
  | succ k =>
    intro h
    have hh := congrArg Fin.val h
    rw [coe_finRotate] at hh
    split at hh
    · subst a
      simp at hh
      omega
    · omega

lemma choose_two (n : ℕ) :
    (n : ℝ) * ((n : ℝ)-1) = 2 * (n.choose 2 : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

/-- Every repeated index contributes both orders of a collision. This accounts for
the factor two in the correction from a signed total to an absolute total. -/
lemma total_abs [DecidableEq V] (hk : 3 ≤ k) (bound : ∀ i j, s i j ≤ 1)
    (cycle : ∀ x : Fin k → V, Function.Injective x → total s x ≤ 0) :
    avg (fun x : Fin k → V => |total s x|) ≤
      (k : ℝ) * (2 * k.choose 2 / (Fintype.card V : ℝ)) - k * avg (row s) := by
  let hits (x : Fin k → V) (a : Fin k) :=
    ∑ b ∈ univ.erase a, if x a = x b then (1:ℝ) else 0
  have H (x : Fin k → V) :
      |total s x| ≤ (k:ℝ) * (∑ a, hits x a) - total s x := by
    have h0 (a) : 0 ≤ hits x a :=
      sum_nonneg fun _ _ => by split <;> norm_num
    by_cases hi : Function.Injective x
    · rw [abs_of_nonpos (cycle x hi)]
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sum_nonneg (s := univ) fun i _ => h0 i)]
    unfold Function.Injective at hi
    push Not at hi
    obtain ⟨a,b,he,hne⟩ := hi
    have H1 (i j : Fin k) (h : i ≠ j) (heq : x i = x j) : 1 ≤ hits x i := by
      unfold hits
      have hj := single_le_sum (f := fun l => if x i = x l then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩)
      simpa [heq] using hj
    have H2 : (2:ℝ) ≤ ∑ i, hits x i := by
      rw [← add_sum_erase _ _ (mem_univ a)]
      have hh := single_le_sum (f := hits x) (fun i _ => h0 i)
        (mem_erase.mpr ⟨Ne.symm hne,mem_univ _⟩)
      linarith [H1 a b hne he,H1 b a (Ne.symm hne) he.symm]
    have hs : total s x ≤ k := by
      simpa [total] using sum_le_sum (s := univ) (fun i _ => bound (x i) (x (finRotate k i)))
    apply abs_le.mpr
    constructor <;> linarith [mul_le_mul_of_nonneg_left H2 (Nat.cast_nonneg (α := ℝ) k)]
  apply (avg_mono H).trans
  have ha (a : Fin k) : avg (fun x => hits x a) =
      ((k:ℝ)-1) * (1 / (Fintype.card V : ℝ)) := by
    unfold hits
    rw [avg_sum]
    have he (b) (hb : b ∈ univ.erase a) :
        avg (fun x : Fin k → V => if x a = x b then (1:ℝ) else 0) = 1 / (Fintype.card V : ℝ) := by
      rw [avg_edge a b (Ne.symm (mem_erase.mp hb).1) (fun i j => if i = j then 1 else 0)]
      have hh (i : V) : avg (fun j => if i = j then (1:ℝ) else 0) =
          1 / (Fintype.card V : ℝ) := by simp [avg]
      simp_rw [hh, avg_const]
    rw [sum_congr rfl he]
    simp [card_erase_of_mem, Nat.cast_sub (show 1 ≤ k by omega)]
  rw [avg_sub, avg_mul, avg_sum]
  simp_rw [ha]
  unfold total
  rw [avg_sum]
  simp_rw [fun a => avg_edge a (finRotate k a) (rotate_ne hk a) s]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc (k:ℝ) ((k:ℝ)-1), choose_two, ← mul_div_assoc, mul_one]
  exact le_rfl

/-- Relabel one fixed simple cycle by all vertex permutations. Each edge has
the same mean as any prescribed ordered pair of distinct vertices. -/
lemma mean_nonpos [DecidableEq V] (hk : 3 ≤ k) (hn : k ≤ Fintype.card V)
    (hd : ∀ i, s i i = 0) (cycle : ∀ x : Fin k → V, Function.Injective x → total s x ≤ 0) :
    avg (row s) ≤ 0 := by
  classical
  let := Fintype.ofInjective (fun e : Equiv.Perm V => (e : V → V))
    (fun _ _ h => Equiv.ext (congrFun h))
  obtain ⟨x⟩ : Nonempty (Fin k ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  have h (i j : V) : avg (fun e : Equiv.Perm V => s (e i) (e j)) ≤ 0 := by
    by_cases hij : i = j
    · simp [hij,hd]
    have he (a : Fin k) : avg (fun e : Equiv.Perm V => s (e (x a)) (e (x (finRotate k a)))) =
        avg (fun e : Equiv.Perm V => s (e i) (e j)) := by
      let u := Equiv.swap i (x a)
      let g := u.trans (Equiv.swap (u j) (x (finRotate k a)))
      have hu : u i = x a := by simp [u]
      have hi : g i = x a := by
        change Equiv.swap _ _ (u i) = _
        rw [Equiv.swap_apply_of_ne_of_ne (u.injective.ne hij)
          (by rw [hu]; exact x.injective.ne (rotate_ne hk a)), hu]
      have hj : g j = x (finRotate k a) := by simp [g]
      let p : Equiv.Perm (Equiv.Perm V) := {
        toFun e := g.trans e
        invFun e := g.symm.trans e
        left_inv := by intro e; ext v; simp
        right_inv := by intro e; ext v; simp }
      unfold avg
      congr 1
      exact Fintype.sum_equiv p _ _ fun e => by simp [p,hi,hj]
    have hh := avg_mono (fun e : Equiv.Perm V => cycle (e ∘ x) (e.injective.comp x.injective))
    unfold total at hh
    rw [avg_sum, avg_const] at hh
    simp only [Function.comp_apply, he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    exact nonpos_of_mul_nonpos_right hh (by exact_mod_cast (show 0 < k by omega))
  have HH := avg_mono fun i => avg_mono fun j => h i j
  simp only [avg_const] at HH
  have he (e : Equiv.Perm V) : avg (fun i => avg (fun j => s (e i) (e j))) = avg (row s) := by
    have h1 (i : V) : avg (fun j => s i (e j)) = row s i := by
      unfold row avg
      rw [Equiv.sum_comp e (s i)]
    simp_rw [h1]
    unfold avg
    rw [Equiv.sum_comp e (row s)]
  simp_rw [fun i => avg_comm (fun j (e : Equiv.Perm V) => s (e i) (e j))] at HH
  rw [avg_comm] at HH
  simp_rw [he, avg_const] at HH
  exact HH

/-- The conditional means estimate, with the collision count for all ordered words.
Only an upper bound on entries is needed, since positive totals cause the error. -/
theorem deviation_bound [DecidableEq V] (hk : 3 ≤ k) (hn : k ≤ Fintype.card V)
    (hd : ∀ i, s i i = 0) (bound : ∀ i j, s i j ≤ 1)
    (cycle : ∀ x : Fin k → V, Function.Injective x → total s x ≤ 0) :
    avg (fun i => avg (fun j => |s i j - (row s i - row s j)|)) ≤
      4 * k * k.choose 2 / (Fintype.card V : ℝ) - (2 * (k:ℝ) + 1) * avg (row s) := by
  cases k with
  | zero => omega
  | succ m =>
    let a : Fin (m+1) := ⟨0,by omega⟩
    let b : Fin (m+1) := ⟨1,by omega⟩
    let c : Fin (m+1) := ⟨2,by omega⟩
    have hr : finRotate (m+1) a = b := finRotate_of_lt (by omega : 0 < m)
    have ht : finRotate (m+1) b = c := finRotate_of_lt (by omega : 1 < m)
    apply (deviation s a b c (by simp [a,b]) (by simp [a,c]) (by simp [b,c])
      hr ht (mean_nonpos s hk hn hd cycle)).trans
    have h := total_abs s hk bound cycle
    simp only [div_eq_mul_inv] at h ⊢
    linarith

/-- The mean deleted-cost bound, applied to any deleted costs that dominate the surviving prices.
The only inputs concerning the test function are its value at zero, Lipschitz
inequality, and the nonnegative mean on the row potential differences. -/
theorem alternative [DecidableEq V] (hk : 3 ≤ k) (hn : k ≤ Fintype.card V)
    (hd : ∀ i, s i i = 0) (bound : ∀ i j, s i j ≤ 1)
    (cycle : ∀ x : Fin k → V, Function.Injective x → total s x ≤ 0)
    (T : ℝ → ℝ) (hT : T 0 = 1) (L : ∀ x y, T y - T x ≤ 3 * |x-y|)
    (psd : 0 ≤ avg (fun i => avg (fun j => T (row s i - row s j))))
    (d : V → V → ℝ) (cost : ∀ i j, i ≠ j → price k T (s i j) ≤ d i j) :
    1/2 - (12 * eps k * k * k.choose 2 + eps k) / ((Fintype.card V : ℝ) - 1) ≤
      (∑ i, ∑ j ∈ univ.erase i, d i j) / ((Fintype.card V : ℝ) * (Fintype.card V - (1:ℝ))) := by
  have h := deleted_cost s T hT hd d cost _
    (avg_price s T L psd _ (deviation_bound s hk hn hd bound cycle))
  have N : (1 : ℝ) < Fintype.card V := by exact_mod_cast (show 1 < Fintype.card V by omega)
  have hp : (0 : ℝ) < Fintype.card V := by linarith
  have hq : (0 : ℝ) < Fintype.card V - (1 : ℝ) := by linarith
  rw [le_div_iff₀ (by positivity)]
  apply le_trans (le_of_eq _) h
  rw [mul_left_comm, sub_mul, div_mul_cancel₀ _ hq.ne',
    mul_assoc (3 * eps k), div_mul_cancel₀ _ hp.ne']
  linarith

omit [Nonempty V] in
/-- Integrate a square of signed half-circle indicators by peeling away
the interval up to the least positive breakpoint. -/
lemma tent_nonneg (w : V → ℝ) (b : ℝ) (hb : 0 ≤ b) (v : V → ℝ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ b) :
    0 ≤ ∑ i, ∑ j, w i * w j * (b - 2 * |v i - v j|) := by
  classical
  have sq (z : V → ℝ) (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ ∑ i, ∑ j, z i * z j * t := by
    simp_rw [← sum_mul]
    rw [← sum_mul_sum]
    exact mul_nonneg (mul_self_nonneg _) ht
  suffices H : ∀ n : ℕ, ∀ (b : ℝ), 0 ≤ b → ∀ v : V → ℝ,
      (∀ i, 0 ≤ v i ∧ v i ≤ b) → (univ.filter fun i => 0 < v i).card ≤ n →
      0 ≤ ∑ i, ∑ j, w i * w j * (b - 2 * |v i - v j|) from H _ b hb v hv le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b hb v hv hn
    let P := univ.filter fun i => 0 < v i
    by_cases hp : P.Nonempty
    · obtain ⟨a,ha,hmin⟩ := exists_min_image P v hp
      let t := v a
      have ht : 0 < t := (mem_filter.mp ha).2
      have hu (i : V) (hi : 0 < v i) : t ≤ v i :=
        hmin i (mem_filter.mpr ⟨mem_univ _,hi⟩)
      let u (i : V) := if 0 < v i then v i - t else 0
      let z (i : V) := if 0 < v i then w i else -w i
      have ht' : 0 ≤ b - t := sub_nonneg.mpr (hv a).2
      have h' (i : V) : 0 ≤ u i ∧ u i ≤ b - t := by
        unfold u
        split
        · next hi => exact ⟨sub_nonneg.mpr (hu i hi),by linarith [(hv i).2]⟩
        · exact ⟨le_rfl,ht'⟩
      have lt : (univ.filter fun i => 0 < u i).card < n := by
        apply lt_of_lt_of_le _ hn
        apply card_lt_card
        refine (ssubset_iff_of_subset ?_).mpr ⟨a,ha,?_⟩
        · intro i hi
          by_contra h
          have hi' : ¬ 0 < v i := fun hc => h (mem_filter.mpr ⟨mem_univ _,hc⟩)
          simp [u,hi'] at hi
        · simp [u,t]
      have he (i j : V) :
          w i * w j * (b - 2 * |v i - v j|) =
          w i * w j * (b - t - 2 * |u i - u j|) + z i * z j * t := by
        by_cases hi : 0 < v i <;> by_cases hj : 0 < v j
        · simp [u,z,hi,hj]
          linarith
        · have he := le_antisymm (le_of_not_gt hj) (hv j).1
          simp [u,z,hi,he,abs_of_pos hi,abs_of_nonneg (sub_nonneg.mpr (hu i hi))]
          linarith
        · have he := le_antisymm (le_of_not_gt hi) (hv i).1
          simp [u,z,hj,he,abs_of_pos hj,abs_of_nonpos (sub_nonpos.mpr (hu j hj))]
          linarith
        · simp [u,z,le_antisymm (le_of_not_gt hi) (hv i).1,
            le_antisymm (le_of_not_gt hj) (hv j).1]
          linarith
      simp_rw [he,sum_add_distrib]
      exact add_nonneg (ih _ lt _ ht' u h' le_rfl) (sq z t ht.le)
    have hz (i : V) : v i = 0 := le_antisymm
      (le_of_not_gt fun hi => hp ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩) (hv i).1
    simpa [hz] using sq w b hb

/-- A piecewise linear test function. On [-1,1] it is a tent wave with breakpoints -2/3, 0 and 2/3. -/
def test (x : ℝ) := |2 - (|3 * x|)| - 1

lemma test_lip (x y : ℝ) : test y - test x ≤ 3 * |x-y| := by
  have h := (le_abs_self _).trans (abs_abs_sub_abs_le (2 - |3*y|) (2 - |3*x|))
  rw [show (2 - |3*y|) - (2 - |3*x|) = |3*x| - |3*y| by linarith] at h
  have hh := h.trans (abs_abs_sub_abs_le (3*x) (3*y))
  rw [← mul_sub, abs_mul (3:ℝ) (x-y), abs_of_pos (by norm_num : (0:ℝ) < 3)] at hh
  unfold test
  linarith

private def cell (x v w : ℝ) :=
  (3*x + 3 = 2*v ∧ w = 1) ∨ (3*x + 3 = 2*v + 2 ∧ w = -1) ∨
    (3*x + 3 = 2*v + 4 ∧ w = 1)

private lemma fold (x : ℝ) (hx : -1 ≤ x ∧ x ≤ 1) :
    ∃ v w, (0 ≤ v ∧ v ≤ 1) ∧ cell x v w := by
  by_cases h : 3*x + 3 ≤ 2
  · exact ⟨(3*x+3)/2,1,⟨by linarith [hx.1],by linarith⟩,Or.inl ⟨by linarith,rfl⟩⟩
  by_cases h' : 3*x + 3 ≤ 4
  · exact ⟨(3*x+1)/2,-1,⟨by linarith,by linarith⟩,Or.inr (Or.inl ⟨by linarith,rfl⟩)⟩
  exact ⟨(3*x-1)/2,1,⟨by linarith,by linarith [hx.2]⟩,Or.inr (Or.inr ⟨by linarith,rfl⟩)⟩

private lemma folded_le {x y u v w z : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hx : cell x u w) (hy : cell y v z) :
    w * z * (1 - 2 * |u-v|) ≤ test (x-y) := by
  let t := 3*(x-y)
  have h1 := le_abs_self (2 - |t|)
  have h2 := neg_le_abs (2 - |t|)
  have h0 (h : t = 2*(u-v)) : 1 - 2 * |u-v| ≤ test (x-y) := by
    have hh : |t| = 2*|u-v| := by rw [h,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    change _ ≤ |2 - (|t|)| - 1
    linarith
  have h3 (h : |t| = 2*(u-v)+2 ∨ |t| = 2*(v-u)+2) :
      -(1 - 2 * |u-v|) ≤ test (x-y) := by
    change _ ≤ |2 - (|t|)| - 1
    rcases h with h | h
    · rw [show 2 - |t| = -(2*(u-v)) by linarith,abs_neg,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith
    · rw [show 2 - |t| = 2*(u-v) by linarith,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith
  have h4 (h : t = 2*(u-v) + 4 ∨ t = 2*(u-v) - 4) :
      1 - 2 * |u-v| ≤ test (x-y) := by
    change _ ≤ |2 - (|t|)| - 1
    rcases h with h | h <;>
      linarith [le_abs_self t,neg_le_abs t,le_abs_self (u-v),neg_le_abs (u-v)]
  have ht : t = 3*(x-y) := rfl
  rcases hx with ⟨hx,rfl⟩ | ⟨hx,rfl⟩ | ⟨hx,rfl⟩ <;>
    rcases hy with ⟨hy,rfl⟩ | ⟨hy,rfl⟩ | ⟨hy,rfl⟩ <;> simp only [neg_mul,mul_neg,neg_neg,one_mul,mul_one]
  · exact h0 (by linarith)
  · exact h3 (Or.inr (by rw [abs_of_nonpos (by linarith [hu.2,hv.1] : t ≤ 0)]; linarith))
  · exact h4 (Or.inr (by linarith))
  · exact h3 (Or.inl (by rw [abs_of_nonneg (by linarith [hu.1,hv.2] : 0 ≤ t)]; linarith))
  · exact h0 (by linarith)
  · exact h3 (Or.inr (by rw [abs_of_nonpos (by linarith [hu.2,hv.1] : t ≤ 0)]; linarith))
  · exact h4 (Or.inl (by linarith))
  · exact h3 (Or.inl (by rw [abs_of_nonneg (by linarith [hu.1,hv.2] : 0 ≤ t)]; linarith))
  · exact h0 (by linarith)

omit [Nonempty V] in
/-- On bounded potentials, the test dominates a signed half-circle correlation. -/
lemma test_nonneg (x : V → ℝ) (hx : ∀ i, -1 ≤ x i ∧ x i ≤ 1) :
    0 ≤ avg (fun i => avg (fun j => test (x i - x j))) := by
  choose v w hv hw using fun i => fold (x i) (hx i)
  unfold avg
  rw [← sum_div]
  refine div_nonneg (div_nonneg ?_ (by positivity)) (by positivity)
  apply (tent_nonneg w 1 zero_le_one v hv).trans
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => folded_le (hv i) (hv j) (hw i) (hw j)

/-- The mean deleted-cost bound with an explicit test function. -/
theorem test_deleted_cost [DecidableEq V] (hk : 3 ≤ k) (hn : k ≤ Fintype.card V)
    (hd : ∀ i, s i i = 0) (bound : ∀ i j, -1 ≤ s i j ∧ s i j ≤ 1)
    (cycle : ∀ x : Fin k → V, Function.Injective x → total s x ≤ 0)
    (d : V → V → ℝ) (cost : ∀ i j, i ≠ j → price k test (s i j) ≤ d i j) :
    1/2 - (12 * eps k * k * k.choose 2 + eps k) / ((Fintype.card V : ℝ) - 1) ≤
      (∑ i, ∑ j ∈ univ.erase i, d i j) / ((Fintype.card V : ℝ) * (Fintype.card V - (1:ℝ))) := by
  apply alternative s hk hn hd (fun i j => (bound i j).2) cycle test
    (by norm_num [test]) test_lip _ d cost
  apply test_nonneg
  intro i
  unfold row
  constructor
  · simpa using avg_mono fun j => (bound i j).1
  · simpa using avg_mono fun j => (bound i j).2

lemma price_left (k : ℕ) : price k test (-1) = 1 := by norm_num [price,test]
lemma price_right (k : ℕ) : price k test 1 = 0 := by norm_num [price,test]

lemma price_strict (hk : 0 < k) : StrictAnti (price k test) := by
  intro x y hxy
  have h := test_lip x y
  rw [abs_of_neg (sub_neg.mpr hxy)] at h
  have he : 3 * eps k < 1/2 := by
    unfold eps
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    have hp : (0:ℝ) < k := by exact_mod_cast hk
    linarith
  have hp : 0 < eps k := by unfold eps; positivity
  unfold price
  linarith only [mul_le_mul_of_nonneg_left h hp.le,
    mul_lt_mul_of_pos_right he (sub_pos.mpr hxy)]

/-- The charged indices are shifted by one, so that index zero in the sum
represents the first positive label. -/
lemma price_tail (hk : 0 < k) (t : ℕ → ℝ) (ht : StrictMono t) {a m : ℕ}
    (ham : a ≤ m) (hm : t m = 1) (D : Finset ℕ)
    (hD : ∀ i, a ≤ i → i < m → i ∈ D) :
    price k test (t a) ≤ ∑ i ∈ D, (price k test (t i) - price k test (t (i+1))) := by
  let p (i) := price k test (t i)
  have h : range m \ range a ⊆ D := by
    intro i hi
    exact hD i (by simpa using (mem_sdiff.mp hi).2) (mem_range.mp (mem_sdiff.mp hi).1)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg h (fun i _ _ =>
    sub_nonneg.mpr ((price_strict hk) (ht (Nat.lt_succ_self i))).le))
  change p a ≤ ∑ i ∈ range m \ range a, (p i - p (i+1))
  rw [sum_sdiff_eq_sub (range_mono ham), sum_range_sub', sum_range_sub',
    show p m = 0 by simp [p,hm,price_right]]
  linarith

end
end YK3.Averaging
