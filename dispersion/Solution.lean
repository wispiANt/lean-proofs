module

public import Pilot
@[expose] public section

open Finset
open scoped BigOperators
namespace Dispersion
noncomputable section
variable {n r : ℕ}

lemma pool (p : Finset (Fin n)) (x : Fin n) (hr : r < p.card)
    (w : Row n r → ℚ) (hw : ∀ a, 0 ≤ w a)
    (hs : ∀ v ∈ p, ∀ a, w (Equiv.swap x v ∘ a) = w a) :
    (∑ a, (hits a x : ℚ) * w a) ≤ ∑ a, w a := by
  have symm (v : Fin n) (hv : v ∈ p) :
      (∑ a, (hits a x : ℚ) * w a) = ∑ a, (hits a v : ℚ) * w a := by
    apply Fintype.sum_equiv ((Equiv.refl (Fin r)).arrowCongr (Equiv.swap x v))
    intro a
    change _ = (hits (Equiv.swap x v ∘ a) v : ℚ) * w (Equiv.swap x v ∘ a)
    rw [hs v hv]
    have eq (i : Fin r) : Equiv.swap x v (a i) = v ↔ a i = x := by
      simpa using (Equiv.swap x v).injective.eq_iff (a := a i) (b := x)
    simp [hits, eq]
  have hp : (0 : ℚ) < p.card := by exact_mod_cast Nat.zero_lt_of_lt hr
  apply le_of_mul_le_mul_left _ hp
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_congr rfl symm).le ?_
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro a _
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (hw a)
  have h : ∑ v ∈ p, hits a v ≤ p.card :=
    (sum_le_sum_of_subset (subset_univ p)).trans ((total a).le.trans hr.le)
  exact_mod_cast h

def rest (s : Finset (Fin n)) (x y : Fin n) (a : Row n r) : ℕ :=
  ∑ v ∈ (univ.erase y).erase x, if fixed s v + hits a v = 1 then 1 else 0

def joined (s : Finset (Fin n)) (x y : Fin n) (a : Row n r) : ℕ :=
  ∑ v ∈ univ.erase y, if fixed (s.erase x) v + hits a v = 1 then 1 else 0

lemma join_eq (s : Finset (Fin n)) (x y : Fin n) (h : x ≠ y) (a : Row n r) :
    joined s x y a = rest s x y a + if hits a x = 1 then 1 else 0 := by
  unfold joined rest
  rw [← sum_erase_add _ _ (show x ∈ univ.erase y by simp [h])]
  congr 1
  · apply sum_congr rfl
    intro v hv
    simp [fixed, (mem_erase.mp hv).1]
    rfl
  · simp [fixed]

lemma joined_swap (s : Finset (Fin n)) (x y v : Fin n) (h : x ≠ y)
    (hv : v ∉ insert y (s.erase x)) (a : Row n r) :
    joined s x y (Equiv.swap x v ∘ a) = joined s x y a := by
  simp only [mem_insert, not_or] at hv
  let e := Equiv.swap x v
  have ey : e y = y := Equiv.swap_apply_of_ne_of_ne h.symm (Ne.symm hv.1)
  symm
  apply sum_equiv e
  · intro i
    have hi : e i = y ↔ i = y := by simpa only [ey] using e.injective.eq_iff (a := i) (b := y)
    simp [hi]
  intro i _
  have hi : fixed (s.erase x) (e i) = fixed (s.erase x) i := by
    by_cases hx : i = x
    · simp [hx, e, fixed, hv.2]
    by_cases he : i = v
    · simp [he, e, fixed, hv.2]
    rw [show e i = i from Equiv.swap_apply_of_ne_of_ne hx he]
  change _ = if fixed (s.erase x) (e i) + hits (e ∘ a) (e i) = 1 then 1 else 0
  simp [hi, hits]


lemma balance (s : Finset (Fin n)) (x y : Fin n) (hx : x ∈ s) (hy : y ∉ s)
    (hr : s.card + r < n) (d : ℕ → ℚ) (hd : ∀ i, 0 ≤ d i) :
    (∑ a : Row n r, if hits a y = 1 then d (rest s x y a) else 0) ≤
      ∑ a : Row n r, if hits a y = 0 then d (rest s x y a) else 0 := by
  have h : x ≠ y := by rintro rfl; contradiction
  have keep (i : Fin r) (a : Row n r) : rest s x y (flipAt x y i a) = rest s x y a := by
    apply sum_congr rfl
    intro v hv
    simp only [flip_out x y i a v (mem_erase.mp hv).1 (mem_erase.mp (mem_erase.mp hv).2).1]
  rw [marked x y h _ (fun i a => congrArg d (keep i a))]
  let p := (insert y (s.erase x))ᶜ
  have hp : r < p.card := by
    have hy' : y ∉ s.erase x := by simp [hy]
    have := card_pos.mpr (show s.Nonempty from ⟨x,hx⟩)
    rw [show p = _ from rfl, card_compl, Fintype.card_fin, card_insert_of_notMem hy',
      card_erase_of_mem hx]
    omega
  let w := fun a : Row n r => if hits a y = 0 then d (joined s x y a) else 0
  have hw (a) : 0 ≤ w a := by unfold w; split; exact hd _; exact le_rfl
  have hs (v) (hv : v ∈ p) (a : Row n r) : w (Equiv.swap x v ∘ a) = w a := by
    have hv' := mem_compl.mp hv
    have hyv : y ≠ v := by rintro rfl; exact hv' (mem_insert_self _ _)
    have e : hits (Equiv.swap x v ∘ a) y = hits a y := by
      have eq (i : Fin r) : Equiv.swap x v (a i) = y ↔ a i = y := by
        simpa only [Equiv.swap_apply_of_ne_of_ne h.symm hyv] using
          (Equiv.swap x v).injective.eq_iff (a := a i) (b := y)
      simp [hits, eq]
    unfold w
    rw [e, joined_swap s x y v h hv']
  apply sub_nonneg.mp
  have b := sub_nonneg.mpr (pool p x hp w hw hs)
  rw [← sum_sub_distrib] at b ⊢
  refine b.trans_eq (sum_congr rfl ?_)
  intro a _
  unfold w
  rw [join_eq s x y h]
  by_cases he : hits a x = 1 <;> by_cases he' : hits a y = 0 <;> simp [he, he']


lemma head_hits (a : Row n r) (v z : Fin n) :
    hits (Fin.cons z a : Row n (r+1)) v =
      (if z = v then 1 else 0) + hits a v := by
  unfold hits
  rw [Fin.sum_univ_succ]
  simp

lemma fresh (s : Finset (Fin n)) {y : Fin n} (hy : y ∉ s) (a : Row n r) :
    score s (Fin.cons y a : Row n (r+1)) = score (insert y s) a := by
  unfold score singles
  apply sum_congr rfl
  intro v _
  simp only [head_hits]
  by_cases hv : y = v
  · subst v; simp [fixed, hy]
  · simp [fixed, hv, Ne.symm hv]

lemma collide (s : Finset (Fin n)) (x y : Fin n) (hx : x ∈ s) (hy : y ∉ s)
    (hr : s.card + r < n) (f : ℕ → ℚ) (hf : Monotone f) :
    (𝔼 a : Row n r, f (score s (Fin.cons x a : Row n (r+1)))) ≤
    trial (insert y s) r f := by
  have h : x ≠ y := by rintro rfl; contradiction
  let d := fun i => f (i+1) - f i
  have b := balance s x y hx hy hr d (fun _ => sub_nonneg.mpr (hf (Nat.le_succ _)))
  unfold trial
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sub_nonneg.mp
  have e := sub_nonneg.mpr b
  rw [← sum_sub_distrib] at e ⊢
  refine e.trans (sum_le_sum ?_)
  intro a _
  have splitScore (z : Fin n) (hz : z = x ∨ z = y) :
      score s (Fin.cons z a : Row n (r+1)) = rest s x y a +
        (if 1 + ((if z = x then 1 else 0) + hits a x) = 1 then 1 else 0) +
        (if (if z = y then 1 else 0) + hits a y = 1 then 1 else 0) := by
    unfold score singles
    rw [← sum_erase_add _ _ (mem_univ y),
      ← sum_erase_add _ _ (show x ∈ univ.erase y by simp [h])]
    simp only [head_hits, show fixed s x = 1 by simp [fixed,hx],
      show fixed s y = 0 by simp [fixed,hy], zero_add]
    congr 2
    apply sum_congr rfl
    intro v hv
    have hzv : z ≠ v := by
      simp only [mem_erase] at hv
      rcases hz with rfl | rfl <;> grind
    simp [hzv]
  rw [← fresh s hy, splitScore x (.inl rfl), splitScore y (.inr rfl)]
  simp [h, h.symm, d]
  have h1 := hf (Nat.le_succ (rest s x y a))
  have h2 := hf (Nat.le_succ (rest s x y a + 1))
  split_ifs <;> first | omega | (simp only [Nat.add_zero, Nat.succ_eq_add_one] at *; linarith)


lemma freeze [NeZero n] (s : Finset (Fin n)) (y : Fin n) (hy : y ∉ s)
    (hr : s.card + r < n) (f : ℕ → ℚ) (hf : Monotone f) :
    trial s (r+1) f ≤ trial (insert y s) r f := by
  unfold trial
  rw [firstAvg]
  apply expect_le univ_nonempty
  intro x _
  by_cases hx : x ∈ s
  · exact collide s x y hx hy hr f hf
  simp_rw [fresh s hx]
  exact (relabel _ _ (by rw [card_insert_of_notMem hx, card_insert_of_notMem hy]) r f).le

lemma add_fixed (s : Finset (Fin n)) (y : Fin n) (a : Row n r) :
    score (insert y s) a ≤ score s a + 1 := by
  unfold score singles
  rw [← sum_erase_add _ _ (mem_univ y), ← sum_erase_add univ
    (fun v => if fixed s v + hits a v = 1 then 1 else 0) (mem_univ y)]
  rw [Nat.add_assoc]
  apply Nat.add_le_add
  · apply sum_le_sum
    intro v hv
    simp [fixed, (mem_erase.mp hv).1]
    exact le_rfl
  · split_ifs <;> omega

def sites (n h : ℕ) : Finset (Fin n) :=
  (exists_subset_card_eq (show min h n ≤ (univ : Finset (Fin n)).card by simp)).choose

lemma sites_card {h : ℕ} (hh : h ≤ n) : (sites n h).card = h :=
  (exists_subset_card_eq (show min h n ≤ (univ : Finset (Fin n)).card by simp)).choose_spec.2.trans
    (min_eq_left hh)

def kernel (n m u : ℕ) (g : ℕ → ℚ) :=
  trial (sites n (m-u)) u (fun j => g (m-j))

variable {m u : ℕ}
lemma vacancy (s : Finset (Fin n)) (hs : s.card < n) : ∃ y, y ∉ s := by
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card
    (show s.card < (univ : Finset (Fin n)).card by simpa)
  exact ⟨y,hy⟩

lemma more_moving [NeZero n] (hm : m ≤ n) (hu : u < m) (g : ℕ → ℚ) (hg : Monotone g) :
    kernel n m u g ≤ kernel n m (u+1) g := by
  let s := sites n (m-(u+1))
  have hs : s.card = m-(u+1) := sites_card (by omega)
  obtain ⟨y,hy⟩ := vacancy s (by omega)
  have b := freeze (r := u) s y hy (by omega) (fun j => -g (m-j))
    (fun _ _ h => neg_le_neg (hg (Nat.sub_le_sub_left h _)))
  rw [relabel (insert y s) (sites n (m-u))
    (by rw [card_insert_of_notMem hy, sites_card (h := m-u) (by omega)]; omega)] at b
  unfold trial at b
  simp only [expect_neg_distrib, neg_le_neg_iff] at b
  exact b

lemma more_particles (hm : m < n) (hu : u ≤ m) (g : ℕ → ℚ) (hg : Monotone g) :
    kernel n m u g ≤ kernel n (m+1) u g := by
  let s := sites n (m-u)
  have hs : s.card = m-u := sites_card (by omega)
  obtain ⟨y,hy⟩ := vacancy s (by omega)
  unfold kernel
  rw [relabel (sites n (m+1-u)) (insert y s)
    (by rw [card_insert_of_notMem hy, sites_card (by omega)]; omega)]
  apply expect_le_expect
  intro a _
  apply hg
  have := add_fixed s y a
  change m - score s a ≤ _
  omega


def value (n m : ℕ) : ℕ → ℕ → ℚ
  | 0, u => if 0 < u then 1 else 0
  | k+1, u => kernel n m u (value n m k)

lemma compare [NeZero n] (k : ℕ) {m' u' : ℕ} (hm : m ≤ m') (hn : m' ≤ n)
    (hu : u ≤ m) (hu' : u' ≤ m') (hle : u ≤ u') :
    value n m k u ≤ value n m' k u' := by
  induction k generalizing m m' u u' with
  | zero =>
    simp only [value]
    split_ifs <;> first | omega | norm_num
  | succ k ih =>
    let g := fun j => value n m' k (min j m')
    have hg : Monotone g := by
      intro i j hij
      exact ih le_rfl hn (min_le_right _ _) (min_le_right _ _) (min_le_min_right _ hij)
    rw [value, value]
    calc
      _ ≤ kernel n m u g := by
        apply expect_le_expect
        intro a _
        rw [min_eq_left (by omega)]
        apply ih hm hn <;> omega
      _ ≤ kernel n m' u g := by
        clear ih hu' hle
        have aux (j) (hj : m ≤ j) (hj' : j ≤ n) :
            kernel n m u g ≤ kernel n j u g := by
          induction j, hj using Nat.le_induction with
          | base => exact le_rfl
          | succ j hj hjk => exact (hjk (by omega)).trans (more_particles (by omega) (by omega) g hg)
        exact aux m' hm hn
      _ ≤ kernel n m' u' g := by
        induction u', hle using Nat.le_induction with
        | base => exact le_rfl
        | succ j hj hjk => exact (hjk (by omega)).trans (more_moving hn (by omega) g hg)
      _ = _ := by
        apply expect_congr rfl
        intro a _
        simp

def survival (a : Row n m) (k : ℕ) : ℚ :=
  𝔼 d : Fin k → Row n m, if 0 < unhappy (run k a d) then (1 : ℚ) else 0

lemma tables [NeZero n] (hm : m ≤ n) (k : ℕ) (a : Row n m) :
    survival a k = value n m k (unhappy a) := by
  induction k generalizing a with
  | zero => simp [survival, run, value]; rfl
  | succ k ih =>
    have e : survival a (k+1) = 𝔼 d, survival (step a d) k := by
      unfold survival
      rw [firstAvg]
      simp [run]
    rw [e, value]
    simp_rw [ih]
    have hc : (happy a).card = (sites n (m - unhappy a)).card := by
      rw [happy_card, sites_card (by omega)]
      unfold unhappy
      have := single_le a
      omega
    exact (bridge a (fun j => value n m k (m-j))).trans (relabel _ _ hc _ _)

lemma initial (v : Fin n) (hm : 2 ≤ m) :
    unhappy (fun _ : Fin m => v) = m := by
  have h (z : Fin n) : hits (fun _ : Fin m => v) z ≠ 1 := by
    by_cases he : v = z
    · simp [hits, he]; omega
    · simp [hits, he]
  simp [unhappy, singles, h]

lemma crowded [NeZero n] (a : Row n m) (hm : n < m) (k : ℕ) :
    survival a k = 1 := by
  have h (b : Row n m) : 0 < unhappy b := by
    have := card_le_univ (happy b)
    rw [happy_card, Fintype.card_fin] at this
    unfold unhappy
    omega
  simp [survival, h]


lemma absorbed (a d : Row n m) (h : unhappy a = 0) : step a d = a := by
  have e : singles (hits a) = ∑ v, hits a v := by
    rw [total]
    unfold unhappy at h
    have := single_le a
    omega
  have bound (v : Fin n) (_ : v ∈ univ) :
      (if hits a v = 1 then 1 else 0) ≤ hits a v := by split <;> omega
  funext i
  have he := (sum_eq_sum_iff_of_le bound).mp e (a i) (mem_univ _)
  have hp : 1 ≤ hits a (a i) := by
    simpa only [↓reduceIte, hits] using single_le_sum (f := fun j => if a j = a i then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hi : hits a (a i) = 1 := by split at he <;> omega
  simp [step, hi]

lemma one (hn : 0 < n) (hm : 2 ≤ m) : tail n hn m 1 = 1 := by
  let : NeZero n := ⟨hn.ne'⟩
  simp [tail, run, initial _ hm, show 0 < m by omega]

lemma over (hn : 0 < n) (hm : n < m) (t : ℕ) : tail n hn m t = 1 := by
  let : NeZero n := ⟨hn.ne'⟩
  cases t with
  | zero => rfl
  | succ k => exact crowded (fun _ => ⟨0,hn⟩) hm k

theorem dispersion_tail (n : ℕ) (hn : 0 < n) (m m' t : ℕ)
    (hm : 2 ≤ m) (hle : m ≤ m') :
    tail n hn m t ≤ tail n hn m' t := by
  let : NeZero n := ⟨hn.ne'⟩
  by_cases he : m = m'
  · subst m'; exact le_rfl
  cases t with
  | zero => exact le_rfl
  | succ k =>
    by_cases hk : k = 0
    · subst k; rw [one hn hm, one hn (hm.trans hle)]
    by_cases hc : n < m'
    · rw [over hn hc, tail]
      apply expect_le univ_nonempty
      intro _ _
      split <;> norm_num
    change survival (fun _ : Fin m => (⟨0,hn⟩ : Fin n)) k ≤
      survival (fun _ : Fin m' => (⟨0,hn⟩ : Fin n)) k
    rw [tables (by omega), tables (by omega), initial _ hm, initial _ (hm.trans hle)]
    exact compare k hle (by omega) le_rfl le_rfl hle

end
end Dispersion
