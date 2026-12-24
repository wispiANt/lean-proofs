module

public import OddHulls.C.Sound

/-! Meaning of the checker, second part: the tents, and the final statement `item_star`, `item_triangle`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C.Check
open Real
open Chains (ang)
open EvenHulls (det dot)
variable {c : Cst} {A B : ℝ}

theorem up_div (x : ℕ) {y : ℕ} (hy : 0 < y) : (x : ℝ) / y ≤ ((x / y : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hy)]
  have := (Nat.lt_mul_div_succ x hy).le
  have h : (x : ℝ) ≤ y * ((x / y : ℕ) + 1) := by exact_mod_cast this
  linarith

theorem top_le {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 ≤ top l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    have e : top (x :: l) = max x (top l) := by
      change force (top l) (nmax x) = _; rw [force_eq, nmax_eq]
    rw [e]
    cases i with
    | zero => exact le_max_left _ _
    | succ i => exact (ih (by simpa using hi)).trans (le_max_right _ _)

/-- `g` bounds `N` of a group of mass `a` with `f`: the change plus `a` times the length of a ray. -/
def Tip (c : Cst) (A B : ℝ) (p : ℤ) (a g : ℕ) : Prop :=
  ∀ i : ℤ, corr (wnorm c.k A B) a (ray c.k 0 i) (ray c.k 0 p) + a * B ≤ g / D

theorem tips_ok (ok : c.Ok A B) {M cap : ℕ} (hM : cap < M) (p : ℤ) {a : ℕ} (ha : a ≤ cap) :
    Tip c A B p a ((tips (tab c M) cap).getD a 0) := fun i => by
  have hk := ok.hk
  have e : (tips (tab c M) cap).getD a 0 = top (rows c a 1) / D + 1 := by
    simp [tips, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show a < cap + 1 by omega),
      tab_row c (show a + 1 ≤ M by omega)]
  rw [e]
  have h1 := corr_le hk ok.A0 ok.B0 ok.hAB (Nat.cast_nonneg a) (i := i) (p := p) (by
    have := rows_int ok a 1 (p - i); rwa [Nat.cast_one] at this)
  have h2 : (((rows c a 1).getD (idx c.k (p - i)) 0 : ℕ) : ℝ) ≤ top (rows c a 1) := by
    exact_mod_cast top_le (by rw [rows_length ok]; exact idx_lt hk _)
  have h3 := up_div (top (rows c a 1)) (y := D) (by norm_num)
  have h4 : (((rows c a 1).getD (idx c.k (p - i)) 0 : ℕ) : ℝ) / D ^ 2 ≤ ((top (rows c a 1) / D + 1 : ℕ) : ℝ) / D := by
    rw [pow_two, ← div_div]
    refine div_le_div_of_nonneg_right ?_ D_pos.le
    push_cast at h3 ⊢
    exact (div_le_div_of_nonneg_right h2 (by norm_num)).trans h3
  linarith

theorem _root_.OddHulls.C.abs_sin_le_co {k : ℕ} (hk : 5 ≤ k) (ho : Odd k) (n : ℤ) : |sin (n * ang k)| ≤ co k := by
  obtain ⟨p, hp⟩ := ho
  have h1 := cos_odd_le hk (y := k - 2 * n) ⟨p - n, by push_cast [hp]; ring⟩
  have h2 := cos_odd_le hk (y := k - 2 * n + 2 * k) ⟨p - n + k, by push_cast [hp]; ring⟩
  rw [show ((k - 2 * n + 2 * k : ℤ) : ℝ) * (ang k / 2) = ((k - 2 * n : ℤ) : ℝ) * (ang k / 2) + k * ang k by push_cast; ring,
    mul_ang hk, cos_add_pi] at h2
  rw [show ((k - 2 * n : ℤ) : ℝ) * (ang k / 2) = π / 2 - n * ang k by rw [← mul_ang hk]; push_cast; ring,
    cos_pi_div_two_sub] at h1 h2
  exact abs_le.2 ⟨by linarith, h1⟩

theorem corr_mono {k : ℕ} (hk : 5 ≤ k) (ho : Odd k) {N : Point → ℝ} (hN : Gauge N) {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (i p : ℤ) :
    corr N a (ray k 0 i) (ray k 0 p) ≤ corr N b (ray k 0 i) (ray k 0 p) + (a - b) * co k := by
  have hs : |det (ray k 0 i) (ray k 0 p)| ≤ co k := by
    rw [abs_det_ray]; exact_mod_cast abs_sin_le_co hk ho (i - p)
  have e : ∀ x : ℝ, 0 ≤ x → |det (x • ray k 0 i) (ray k 0 p)| = x * |det (ray k 0 i) (ray k 0 p)| := fun x hx => by
    have := det_smul x 1 (ray k 0 i) (ray k 0 p)
    rw [one_smul, mul_one] at this; rw [this, abs_mul, abs_of_nonneg hx]
  have n : ∀ v : Point, N (a • ray k 0 i + v) ≤ N (b • ray k 0 i + v) + (a - b) * N (ray k 0 i) := fun v => by
    rw [← Gauge.smul hN (by linarith : 0 ≤ a - b)]
    refine le_trans (le_of_eq ?_) (hN.1 _ _)
    congr 1; rw [sub_smul]; abel
  have n1 := n (ray k 0 p); have n2 := n (-ray k 0 p)
  rw [← sub_eq_add_neg, ← sub_eq_add_neg] at n2
  unfold corr
  rw [e a (by linarith), e b hb]
  have m1 := le_max_left (N (b • ray k 0 i + ray k 0 p)) (N (b • ray k 0 i - ray k 0 p))
  have m2 := le_max_right (N (b • ray k 0 i + ray k 0 p)) (N (b • ray k 0 i - ray k 0 p))
  have m := max_le (n1.trans (add_le_add m1 le_rfl)) (n2.trans (add_le_add m2 le_rfl))
  nlinarith

theorem tip_far (ok : c.Ok A B) {p : ℤ} {a cap g : ℕ} (h : cap ≤ a) (ht : Tip c A B p cap g) :
    Tip c A B p a (g + (a - cap) * (c.cu + c.B)) := fun i => by
  have hk := ok.hk
  have h1 := corr_mono hk ok.ho (gauge_wnorm (A := A) (B := B) hk) (Nat.cast_nonneg cap) (by exact_mod_cast h : (cap : ℝ) ≤ a) i p
  have h2 := ht i
  have h3 : (0 : ℝ) ≤ (a : ℝ) - cap := by have : (cap : ℝ) ≤ a := by exact_mod_cast h
                                          linarith
  rw [le_div_iff₀ D_pos] at h2 ⊢
  push_cast [Nat.cast_sub h]
  have h4 := mul_le_mul_of_nonneg_left (add_le_add ok.hcu ok.hB) h3
  have h5 := mul_le_mul_of_nonneg_right h1 D_pos.le
  push_cast at h2 h4 h5 ⊢
  linarith

/-- `lift` for the constants of `c`. -/
def yy (c : Cst) (B : ℝ) (q : ℕ) : ℝ := lift c.k (B / (c.k * si c.k)) q

theorem yy_le (ok : c.Ok A B) (q : ℕ) : yy c B q * D ≤ ((q * D + c.kt * c.b0 / D + 1 : ℕ) : ℝ) := by
  have h1 := up_div (c.kt * c.b0) (y := D) (by norm_num)
  have hk := ok.hk
  have hb : 0 ≤ B / (c.k * si c.k) := div_nonneg ok.B0 (mul_nonneg (Nat.cast_nonneg _) (si_pos hk).le)
  have h2 : (c.k * tan (ang c.k / 2) * D) * (B / (c.k * si c.k) * D) ≤ c.kt * c.b0 :=
    mul_le_mul ok.hkt ok.hb0 (mul_nonneg hb D_pos.le) (Nat.cast_nonneg _)
  have h3 : c.k * tan (ang c.k / 2) * (B / (c.k * si c.k)) * D ≤ ((c.kt * c.b0 / D : ℕ) : ℝ) + 1 := by
    refine le_trans ?_ h1
    rw [le_div_iff₀ D_pos]; push_cast at h2 ⊢; linarith
  unfold yy lift
  push_cast at h3 ⊢
  linarith

theorem pays_option (ok : c.Ok A B) {p : ℤ} {a g : ℕ} (q : ℕ) {l : ℕ} (hl : 1 ≤ l) (ht : Tip c A B p a g) :
    Pays c.k 0 (wnorm c.k A B) (ray c.k 0 p) (yy c B q) a ((option c q a g l : ℕ) / D) := by
  have hk := ok.hk
  have hk0 : 0 < c.k := by omega
  have hkR : (0 : ℝ) < c.k := by exact_mod_cast hk0
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hst : 0 < sin (ang c.k) := by have := si_pos hk; have := co_pos hk; rw [sin_ang]; positivity
  have hstn : (0 : ℝ) < c.st := by exact_mod_cast ok.st0
  have hD := D_pos
  unfold option; simp only [force_eq]
  set z : ℕ := ((q * D + c.kt * c.b0 / D + 1) * l) / c.k + 1 with hz
  set E : ℕ := (cond (Nat.beq l 1) c.ct (D * D / (l * c.st) + 1)) + 2 * c.kt * l * l / (c.k * c.k) + 1 with hE
  set x : ℕ := nmin ((a * D - z) * D / E) (a * l * c.st) with hx
  have hz' : yy c B q * D * l / c.k ≤ z := by
    have h1 := up_div ((q * D + c.kt * c.b0 / D + 1) * l) hk0
    rw [hz]; push_cast at h1 ⊢
    refine le_trans (div_le_div_of_nonneg_right ?_ hkR.le) h1
    have := mul_le_mul_of_nonneg_right (yy_le ok q) hl0.le
    push_cast at this; exact this
  have hx' : (x : ℝ) ≤ a * l * c.st := by
    have : x ≤ a * l * c.st := by rw [hx, nmin_eq]; exact min_le_right _ _
    exact_mod_cast this
  have hZ : (1 / (l : ℝ) - (1 - cos (ang c.k))) / sin (ang c.k) * D ≤ (cond (Nat.beq l 1) c.ct (D * D / (l * c.st) + 1) : ℕ) := by
    cases h : Nat.beq l 1
    · have h1 := up_div (D * D) (y := l * c.st) (Nat.mul_pos hl ok.st0)
      simp only [cond_false]
      push_cast at h1 ⊢
      refine le_trans ?_ h1
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hst (by positivity)]
      have h2 : (1 / (l : ℝ) - (1 - cos (ang c.k))) * l ≤ 1 := by
        rw [sub_mul, one_div, inv_mul_cancel₀ hl0.ne']
        linarith [mul_nonneg (by linarith [cos_le_one (ang c.k)] : 0 ≤ 1 - cos (ang c.k)) hl0.le]
      have h3 := ok.hst
      calc _ = ((1 / (l : ℝ) - (1 - cos (ang c.k))) * l) * (10000000 * c.st) := by push_cast; ring
        _ ≤ 1 * (10000000 * c.st) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ 1 * (10000000 * (sin (ang c.k) * D)) := by gcongr
        _ = _ := by push_cast; ring
    · have : l = 1 := Nat.eq_of_beq_eq_true h
      subst this
      simp only [cond_true]
      refine le_trans (le_of_eq ?_) ok.hct
      push_cast; ring_nf
  have hE' : ((1 / (l : ℝ) - (1 - cos (ang c.k))) / sin (ang c.k) + 2 * (c.k * tan (ang c.k / 2)) * (l / c.k) ^ 2) * D ≤ E := by
    have h1 := up_div (2 * c.kt * l * l) (y := c.k * c.k) (Nat.mul_pos hk0 hk0)
    rw [hE, add_mul]; push_cast at h1 hZ ⊢
    have h2 : 2 * (c.k * tan (ang c.k / 2)) * (l / c.k) ^ 2 * (10000000 : ℝ) ≤ 2 * c.kt * l * l / (c.k * c.k) := by
      rw [le_div_iff₀ (by positivity)]
      calc _ = 2 * (l : ℝ) * l * (c.k * tan (ang c.k / 2) * D) := by push_cast; field_simp
        _ ≤ 2 * (l : ℝ) * l * c.kt := mul_le_mul_of_nonneg_left ok.hkt (by positivity)
        _ = _ := by ring
    linarith
  refine ⟨l, x / D, hl, by positivity, ?_, fun i => ?_⟩
  · rw [div_le_iff₀ hD]
    calc (x : ℝ) ≤ a * l * c.st := hx'
      _ ≤ a * l * (sin (ang c.k) * D) := mul_le_mul_of_nonneg_left ok.hst (by positivity)
      _ = _ := by ring
  · have h1 := ht i
    have h2 := up_div (x * z) (y := D) (by norm_num)
    have h3 := up_div (x * x * E) (y := 2 * D * D) (by norm_num)
    have h4 : ((g + (x * z / D + 1) + (x * x * E / (2 * D * D) + 1) : ℕ) : ℝ) ≤
        ((g + (x * z / D + 1) + (x * x * E / (2 * D * D) + 1) - a * (c.Bl + x) : ℕ) : ℝ) + (a * (c.Bl + x) : ℕ) := by
      exact_mod_cast le_tsub_add
    rw [le_div_iff₀ hD] at h1 ⊢
    have c1 : cost c.k (yy c B q) (x / D) l * D ≤ (x * z : ℝ) / D + x * x * E / (2 * D * D) := by
      have e : cost c.k (yy c B q) (x / D) l * D = x * (yy c B q * D * l / c.k) / D + x * x *
          (((1 / (l : ℝ) - (1 - cos (ang c.k))) / sin (ang c.k) + 2 * (c.k * tan (ang c.k / 2)) * (l / c.k) ^ 2) * D) / (2 * D * D) := by
        unfold cost; push_cast; field_simp; ring
      rw [e]
      exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg x)) hD.le)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE' (by positivity)) (by positivity))
    have c2 := mul_le_mul_of_nonneg_left ok.hBl (Nat.cast_nonneg (α := ℝ) a)
    have c3 : (x : ℝ) / D * a * D = a * x := by field_simp
    push_cast at h1 h2 h3 h4 c1 c2 c3 ⊢
    linarith

theorem pays_best (ok : c.Ok A B) {p : ℤ} {a g : ℕ} (q : ℕ) (ls : List ℕ) (ht : Tip c A B p a g) :
    Pays c.k 0 (wnorm c.k A B) (ray c.k 0 p) (yy c B q) a ((best c q a g ls : ℕ) / D) := by
  induction ls with
  | nil =>
    refine ⟨1, 0, le_rfl, le_rfl, ?_, fun i => ?_⟩
    · have := sin_nonneg_of_nonneg_of_le_pi (ang_pos ok.hk).le (by linarith [ang_le ok.hk, pi_pos]); positivity
    · have h1 := ht i
      have h4 : (g : ℝ) ≤ ((g - a * c.Bl : ℕ) : ℝ) + (a * c.Bl : ℕ) := by exact_mod_cast le_tsub_add
      have c2 := mul_le_mul_of_nonneg_left ok.hBl (Nat.cast_nonneg (α := ℝ) a)
      change _ ≤ ((g - a * c.Bl : ℕ) : ℝ) / D
      rw [le_div_iff₀ D_pos] at h1 ⊢
      have : cost c.k (yy c B q) 0 1 = 0 := by simp [cost]
      rw [this]; push_cast at h1 h4 c2 ⊢; linarith
  | cons l ls ih =>
    change Pays _ _ _ _ _ _ ((force (best c q a g ls) (nmin (option c q a g (l + 1))) : ℕ) / D)
    rw [force_eq, nmin_eq]
    rcases min_choice (option c q a g (l + 1)) (best c q a g ls) with h | h <;> rw [h]
    · exact pays_option ok q (by omega) ht
    · exact ih

theorem pays_value (ok : c.Ok A B) {M cap : ℕ} (hM : cap < M) (p : ℤ) (q : ℕ) (ls : List ℕ) (a : ℕ) :
    Pays c.k 0 (wnorm c.k A B) (ray c.k 0 p) (yy c B q) a ((value c (tips (tab c M) cap) cap q ls a : ℕ) / D) := by
  unfold value; rw [force_eq]
  refine pays_best ok q ls ?_
  cases h : Nat.ble a cap
  · have h' : cap ≤ a := by
      by_contra hc; simp [Nat.ble_eq_true_of_le (by omega : a ≤ cap)] at h
    exact tip_far ok h' (tips_ok ok hM p le_rfl)
  · exact tips_ok ok hM p (Nat.le_of_ble_eq_true h)

theorem base_le (ok : c.Ok A B) (q : ℕ) : base c.k B (B / (c.k * si c.k)) q * D ≤ baseN c q := by
  have hk := ok.hk
  have hb : 0 ≤ B / (c.k * si c.k) := div_nonneg ok.B0 (mul_nonneg (Nat.cast_nonneg _) (si_pos hk).le)
  have h1 := up_div (c.kt * c.b0 ^ 2) (y := 2 * D * D) (by norm_num)
  have h2 : (c.k * tan (ang c.k / 2) * D) * (B / (c.k * si c.k) * D) ^ 2 ≤ c.kt * (c.b0 : ℝ) ^ 2 :=
    mul_le_mul ok.hkt (pow_le_pow_left₀ (mul_nonneg hb D_pos.le) ok.hb0 2) (by positivity) (Nat.cast_nonneg _)
  have h3 : c.k * tan (ang c.k / 2) * (B / (c.k * si c.k)) ^ 2 / 2 * D ≤ ((c.kt * c.b0 ^ 2 / (2 * D * D) : ℕ) : ℝ) + 1 := by
    refine le_trans ?_ h1
    rw [le_div_iff₀ (by norm_num)]; push_cast at h2 ⊢; linarith
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have a1 := mul_le_mul_of_nonneg_right ok.hB q0
  have a2 := mul_le_mul_of_nonneg_right ok.hal (sq_nonneg (q : ℝ))
  have a3 := mul_le_mul_of_nonneg_right ok.hb0 q0
  unfold base baseN
  push_cast at h3 a1 a2 a3 ⊢
  linarith

theorem lines_true {T : Tab} {a b X : ℕ} (h : lines c T a b X = true) (i j l y : ℕ) (hi : i < c.k) (hj : j < c.k)
    (hl : l < c.k) (hy : y < 2 * c.k) :
    (a * b * c.S.getD ((j + c.k - i) % c.k) 0 + a * c.S.getD ((l + c.k - i) % c.k) 0 + b * c.S.getD ((l + c.k - j) % c.k) 0) * D +
      (if y % 2 = 1 then c.A else c.B) * (a * c.C.getD ((y + 2 * i) % (2 * c.k)) 0 + b * c.C.getD ((y + 2 * j) % (2 * c.k)) 0 +
        c.C.getD ((y + 2 * l) % (2 * c.k)) 0) + c.B * D + (T.row a 1).getD i 0 + (T.row b 1).getD j 0 ≤ X * D := by
  have t := upto_true (upto_true (upto_true (upto_true h i hi) j hj) l hl) y hy
  have e : (cond (Nat.beq (y % 2) 1) c.A c.B) = if y % 2 = 1 then c.A else c.B := by
    rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [h]
  rw [← e]; exact Nat.le_of_ble_eq_true t

theorem turned_cos (ok : c.Ok A B) {y p : ℤ} {y' : ℕ} (hdir : ∀ d : ℝ, wt A B (y + 2 * p) = wt A B (y' : ℕ) ∧
    |cos (d + ((y + 2 * p : ℤ) : ℝ) * (ang c.k / 2))| = |cos (d + (y' : ℕ) * (ang c.k / 2))|) (d : ℤ) :
    |cos (d * ang c.k + y * (ang c.k / 2))| * D ≤ c.C.getD ((y' + 2 * idx c.k (d - p)) % (2 * c.k)) 0 := by
  have hk := ok.hk
  have h1 := ok.cos_mod (y' + 2 * idx c.k (d - p))
  refine le_trans (le_of_eq (congrArg (fun x : ℝ => x * (D : ℝ)) ?_)) h1
  have h3 := Int.emod_add_mul_ediv (d - p) c.k
  rw [← idx_cast hk (d - p)] at h3
  have h4 : ((d : ℝ) - p) = idx c.k (d - p) + c.k * ((d - p) / c.k : ℤ) := by exact_mod_cast h3.symm
  have h5 := (hdir ((idx c.k (d - p) : ℝ) * ang c.k)).2
  rw [show ((y' + 2 * idx c.k (d - p) : ℕ) : ℝ) * (ang c.k / 2) = (idx c.k (d - p) : ℝ) * ang c.k + (y' : ℝ) * (ang c.k / 2) by
    push_cast; ring, ← h5]
  rw [show (d : ℝ) * ang c.k + y * (ang c.k / 2) = (idx c.k (d - p) : ℝ) * ang c.k + ((y + 2 * p : ℤ) : ℝ) * (ang c.k / 2) +
    ((d - p) / c.k : ℤ) * (c.k * ang c.k) by push_cast; linear_combination ang c.k * h4, mul_ang hk, abs_cos_int_mul_pi]

theorem turned_sin (ok : c.Ok A B) (p d e : ℤ) :
    |sin (((d - e : ℤ) : ℝ) * ang c.k)| * D ≤ c.S.getD ((idx c.k (d - p) + c.k - idx c.k (e - p)) % c.k) 0 := by
  have hk := ok.hk
  have a3 := idx_lt hk (e - p)
  have h2 : (((idx c.k (d - p) + c.k - idx c.k (e - p)) % c.k : ℕ) : ℤ) = (d - e) % c.k := by
    have a1 := idx_cast hk (d - p); have a2 := idx_cast hk (e - p)
    rw [Int.natCast_mod, Nat.cast_sub (by omega)]; push_cast; rw [a1, a2]
    rw [show (d - p) % (c.k : ℤ) + c.k - (e - p) % c.k = (d - p) % c.k - (e - p) % c.k + c.k by ring, Int.add_emod_right, ← Int.sub_emod]
    congr 1; ring
  have h3 := ok.hS ((idx c.k (d - p) + c.k - idx c.k (e - p)) % c.k) (Nat.mod_lt _ (by omega))
  refine le_trans (le_of_eq (congrArg (fun x : ℝ => x * (D : ℝ)) ?_)) h3
  have h1 := Int.emod_add_mul_ediv (d - e) c.k
  rw [← h2] at h1
  generalize (idx c.k (d - p) + c.k - idx c.k (e - p)) % c.k = m at h1 ⊢
  have h4 : ((d - e : ℤ) : ℝ) = (m : ℕ) + c.k * ((d - e) / c.k : ℤ) := by
    have := congrArg (Int.cast : ℤ → ℝ) h1.symm
    rw [this]; push_cast; rfl
  rw [h4, add_mul, show (c.k : ℝ) * ((d - e) / c.k : ℤ) * ang c.k = ((d - e) / c.k : ℤ) * (c.k * ang c.k) by ring, mul_ang hk,
    abs_sin_int_mul_pi]

theorem lines_ok (ok : c.Ok A B) {M a b X : ℕ} (hM : a < M) (hM' : b < M) (h : lines c (tab c M) a b X = true) {Y : ℝ} {p : ℤ}
    {q : ℕ} (hq : a + b + 1 = q) {one : Prop} [NeZero c.k] {W z : Fin c.k → ℝ} {i j : Fin c.k}
    (hS : Data c.k 0 (wnorm c.k A B) (AddSubgroup.zmultiples 1) q 0 (ray c.k 0 p) one Y W z i j a b) : Y * D ≤ X := by
  have hk := ok.hk
  obtain ⟨l, hl⟩ := hS.exact hk ok.ho ok.A0 ok.B0 ok.hAB (ρ := 1) le_rfl (by rw [← hq]; push_cast; ring)
  set i' := idx c.k (i.val - p); set j' := idx c.k (j.val - p); set l' := idx c.k (l - p)
  have hi := idx_lt hk (i.val - p); have hj := idx_lt hk (j.val - p); have hl' := idx_lt hk (l - p)
  have ci := idx_cast hk (i.val - p); have cj := idx_cast hk (j.val - p); have cl := idx_cast hk (l - p)
  set U : ℝ := ((X : ℝ) * D - B * D ^ 2 - (rows c a 1).getD i' 0 - (rows c b 1).getD j' 0) / D ^ 2 with hU
  have key := hl U ((rows c a 1).getD i' 0 / D ^ 2) ((rows c b 1).getD j' 0 / D ^ 2) ?_ ?_ ?_
  · rw [hU] at key
    have : 0 + ((X : ℝ) * D - B * D ^ 2 - (rows c a 1).getD i' 0 - (rows c b 1).getD j' 0) / D ^ 2 + ((1 : ℕ) : ℝ) * B +
        (rows c a 1).getD i' 0 / D ^ 2 + (rows c b 1).getD j' 0 / D ^ 2 = X / D := by push_cast; field_simp; ring
    rw [this, le_div_iff₀ D_pos] at key; exact key
  · intro y
    -- turn by `p`
    obtain ⟨y', hy', hdir⟩ := reduce_dir (A := A) (B := B) hk (y + 2 * p)
    have t1 := lines_true h i' j' l' y' hi hj hl' hy'
    rw [tab_row c (by omega), tab_row c (by omega)] at t1
    have hw : wt A B y = wt A B (y' : ℕ) := (wt_congr (by omega)).trans (hdir 0).1
    have u := turned_cos ok hdir
    have s := turned_sin ok p
    have w := wt_mul_le ok y'
    obtain ⟨v, hv⟩ : ∃ v : ℕ, (if y' % 2 = 1 then c.A else c.B) = v := ⟨_, rfl⟩
    rw [hv] at w t1
    have t2 : (((a : ℝ) * b * (c.S.getD ((j' + c.k - i') % c.k) 0 : ℕ) + a * (c.S.getD ((l' + c.k - i') % c.k) 0 : ℕ) +
        b * (c.S.getD ((l' + c.k - j') % c.k) 0 : ℕ)) * D + v * (a * (c.C.getD ((y' + 2 * i') % (2 * c.k)) 0 : ℕ) +
        b * (c.C.getD ((y' + 2 * j') % (2 * c.k)) 0 : ℕ) + (c.C.getD ((y' + 2 * l') % (2 * c.k)) 0 : ℕ)) + c.B * D +
        (rows c a 1).getD i' 0 + (rows c b 1).getD j' 0) ≤ X * D := by exact_mod_cast t1
    rw [hU, le_div_iff₀ (by norm_num), hw]
    have s1 := s j.val i.val; have s2 := s l i.val; have s3 := s l j.val
    have u1 := u i.val; have u2 := u j.val; have u3 := u l
    have p1 : wt A B (y' : ℕ) * (a * |cos (((i.val : ℤ) : ℝ) * ang c.k + y * (ang c.k / 2))| +
        b * |cos (((j.val : ℤ) : ℝ) * ang c.k + y * (ang c.k / 2))| + (1 : ℕ) * |cos ((l : ℝ) * ang c.k + y * (ang c.k / 2))|) * (D : ℝ) ^ 2 ≤
        v * (a * (c.C.getD ((y' + 2 * i') % (2 * c.k)) 0 : ℕ) +
        b * (c.C.getD ((y' + 2 * j') % (2 * c.k)) 0 : ℕ) + (c.C.getD ((y' + 2 * l') % (2 * c.k)) 0 : ℕ)) := by
      calc _ = (wt A B (y' : ℕ) * D) * (a * (|cos (((i.val : ℤ) : ℝ) * ang c.k + y * (ang c.k / 2))| * D) +
            b * (|cos (((j.val : ℤ) : ℝ) * ang c.k + y * (ang c.k / 2))| * D) + |cos ((l : ℝ) * ang c.k + y * (ang c.k / 2))| * D) := by
            push_cast; ring
        _ ≤ _ := mul_le_mul w (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (Nat.cast_nonneg a))
            (mul_le_mul_of_nonneg_left u2 (Nat.cast_nonneg b))) u3) (by positivity) (Nat.cast_nonneg _)
    have p2 := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ a * b * D)
    have p3 := mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ a * D)
    have p4 := mul_le_mul_of_nonneg_left s3 (by positivity : (0 : ℝ) ≤ b * D)
    have p5 := mul_le_mul_of_nonneg_right ok.hB D_pos.le
    simp only [Int.cast_natCast] at p1 p2 p3 p4 ⊢
    calc _ = a * b * D * (|sin (((j.val - i.val : ℤ) : ℝ) * ang c.k)| * D) + a * D * (|sin (((l - i.val : ℤ) : ℝ) * ang c.k)| * D) +
          b * D * (|sin (((l - j.val : ℤ) : ℝ) * ang c.k)| * D) + _ := by rw [add_mul]; congr 1; push_cast; ring
      _ ≤ _ := add_le_add (add_le_add (add_le_add p2 p3) p4) p1
      _ ≤ _ := by linarith
  · have := (rows_int ok a 1 (i.val - p)).neg; rw [neg_sub, Nat.cast_one] at this; exact this
  · have := (rows_int ok b 1 (j.val - p)).neg; rw [neg_sub, Nat.cast_one] at this; exact this

end OddHulls.C.Check
