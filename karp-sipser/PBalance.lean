module
public import Mathlib.Data.Nat.Choose.Cast
public import PFlow
public import PSwitchInverse
@[expose] public section
namespace Par
open KSRandom Finset KSAttachment Pin
noncomputable section
variable {n : ℕ} {s : Board n} {p : ℝ}
abbrev Mark (n : ℕ) := Fin n × Fin n × Fin n
def choices (s : Board n) (T : Finset (Fin n)) : Finset (Mark n) :=
  isoV (U.net s) ×ˢ ((T ×ˢ T).filter fun e => e.1 < e.2)
def forward (s : Board n) := choices s (W s)
def move (s : Board n) (m : Mark n) := add s m.1 m.2.1 m.2.2

theorem choice_mem {x y z : Fin n} {T : Finset (Fin n)} :
    (x,y,z) ∈ choices s T ↔ x ∈ isoV (U.net s) ∧ y ∈ T ∧ z ∈ T ∧ y < z := by
  simp [choices,and_assoc]

theorem count_choices (s : Board n) (T : Finset (Fin n)) :
    ((choices s T).card : ℝ) =
    (isoV (U.net s)).card * ((T.card:ℝ)*(T.card-1)/2) := by
  rw [choices,card_product,card_product_filter_lt,Nat.cast_mul,Nat.cast_choose_two]

private theorem gain_one {e : Fin n × Fin n} (h : e ∉ s) :
    weight p (insert e s) * (1-p) = weight p s * p := by
  have eq : univ \ s = insert e (univ \ insert e s) := by
    ext i; by_cases a : i = e <;> simp [a,h]
  unfold weight
  rw [prod_insert h,eq,prod_insert (by simp)]
  ring

theorem gain_two {x y z : Fin n} (h : x ∈ isoV (U.net s)) (hy : y ∈ W s) (hz : z ∈ W s)
    (d : y < z) : weight p (add s x y z) * (1-p)^2 = weight p s * p^2 := by
  have a : U.key x y ∉ insert (U.key x z) s := by simp [add_diff (x:=x) d, add_free h hy]
  rw [add,sq,← mul_assoc,gain_one a,mul_right_comm,gain_one (add_free h hz)]
  ring

theorem balance (p : ℝ) (f : Board n → ℝ) :
    avg p (fun s => (1-p)^2 * (revV s).card * f s) =
    avg p (fun s => p^2 * ∑ m ∈ forward s, f (move s m)) := by
  symm
  unfold avg
  have e (s : Board n) : weight p s * ((1-p)^2 * (revV s).card * f s) =
      ∑ _ ∈ revV s, weight p s * (1-p)^2 * f s := by rw [sum_const,nsmul_eq_mul]; ring
  simp only [e,mul_sum]
  rw [sum_sigma',sum_sigma']
  refine sum_bij (fun a _ => ⟨move a.1 a.2,a.2.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨s,x,y,z⟩ ha
    obtain ⟨h,hy,hz,d⟩ := choice_mem.mp (mem_sigma.mp ha).2
    exact mem_sigma.mpr ⟨mem_univ _,add_rev h hy hz d⟩
  · rintro ⟨s,x,y,z⟩ ha ⟨t,w,u,v⟩ hb eq
    obtain ⟨h,hy,hz,d⟩ := choice_mem.mp (mem_sigma.mp ha).2
    obtain ⟨h',hu,hv,d'⟩ := choice_mem.mp (mem_sigma.mp hb).2
    have a : x = w := congrArg (fun b => b.2) eq
    subst w
    obtain ⟨rfl,rfl,rfl⟩ := add_inj h hy hz d h' hu hv d' (congrArg Sigma.fst eq)
    rfl
  · rintro ⟨t,x⟩ ht
    obtain ⟨s,y,z,h,hy,hz,d,rfl⟩ := add_exists (show x ∈ revV t from (mem_sigma.mp ht).2)
    exact ⟨⟨s,x,y,z⟩,mem_sigma.mpr ⟨mem_univ _,choice_mem.mpr ⟨h,hy,hz,d⟩⟩,rfl⟩
  · rintro ⟨s,x,y,z⟩ ha
    obtain ⟨h,hy,hz,d⟩ := choice_mem.mp (mem_sigma.mp ha).2
    change weight p s * (p^2 * f (add s x y z)) = weight p (add s x y z) * (1-p)^2 * _
    rw [gain_two h hy hz d,mul_assoc]
    rfl

def flow (n : ℕ) (p : ℝ) : Flow n (Mark n) p 2 :=
  ⟨forward,move,fun s => (1-p)^2 * (revV s).card,balance p⟩

variable {c δ : ℝ}
theorem order_bound (T : Finset (Fin n)) : (T.card:ℝ) ≤ n := by
  exact_mod_cast (show T.card ≤ n by simpa using T.card_le_univ)

theorem flow_rate (s : Board n) :
    (flow n p).rate s = p^2 * ((isoV (U.net s)).card * (((W s).card:ℝ)*((W s).card-1)/2)) := by
  exact congrArg (p^2 * ·) (count_choices s (W s))

theorem scale (hn : 0 < (n:ℝ)) : (c/n)^2 * (n:ℝ)^2 = c^2 := by field_simp

theorem cap (hn : 0 < (n:ℝ)) (s : Board n) :
    (flow n (c/n)).rate s ≤ c^2 * n := by
  rw [flow_rate,← scale (c:=c) hn,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [mul_comm ((isoV _).card:ℝ)]
  apply mul_le_mul _ (order_bound _) (by positivity) (sq_nonneg _)
  nlinarith [order_bound (W s)]

theorem lower (hn : 0 < (n:ℝ)) (large : 2 ≤ δ*n)
    (hi : δ*n ≤ (isoV (U.net s)).card) (hw : δ*n ≤ (W s).card) :
    (c^2*δ^3/4)*n ≤ (flow n (c/n)).rate s := by
  rw [flow_rate,← scale (c:=c) hn]
  have w : (δ*n)^2/4 ≤ ((W s).card:ℝ)*((W s).card-1)/2 := by nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul hi w (by positivity) (by positivity)) (sq_nonneg ((c:ℝ)/n)))
  exact le_of_eq (by ring)

theorem change (hn : 0 < (n:ℝ)) (m : Mark n) (hm : m ∈ forward s) :
    |(flow n (c/n)).rate (move s m) - (flow n (c/n)).rate s| ≤ 2*c^2 := by
  obtain ⟨x,y,z⟩ := m
  obtain ⟨h,hy,hz,d⟩ := choice_mem.mp hm
  rw [move,flow_rate,flow_rate,add_iso h hy hz d,add_W h hy hz d,
      card_insert_of_notMem (iso_out h),card_erase_of_mem h,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub (card_pos.mpr ⟨_,h⟩),Nat.cast_one,← mul_sub,abs_mul,
      abs_of_nonneg (sq_nonneg _),← scale (c:=c) hn,mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have i := order_bound (isoV (U.net s))
  have w := order_bound (W s)
  have wn : 1 ≤ ((W s).card:ℝ) := by exact_mod_cast (show 1 ≤ (W s).card from card_pos.mpr ⟨_,hy⟩)
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul i w (by positivity) hn.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (isoV (U.net s)).card) (Nat.cast_nonneg (α:=ℝ) (W s).card)]

theorem lost {T : Finset (Fin n)} {ε : ℝ} (hn : 0 < (n:ℝ)) (he : 0 < ε)
    (sub : T ⊆ W s) (ht : ((W s).card:ℝ) ≤ T.card + ε*n) :
    (flow n (c/n)).rate s - (c/n)^2*(choices s T).card ≤ c^2*ε*n := by
  rw [flow_rate,count_choices,← scale (c:=c) hn,← mul_sub,← mul_sub]
  have e : ((W s).card:ℝ)*((W s).card-1)/2 - T.card*((T.card:ℝ)-1)/2 ≤ ε*n*n := by
    have l : (T.card:ℝ) ≤ (W s).card := by exact_mod_cast card_le_card sub
    nlinarith [order_bound (W s),mul_le_mul_of_nonneg_right ht hn.le]
  have u := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (isoV (U.net s)).card)).trans
      (mul_le_mul_of_nonneg_right (order_bound _) (by positivity))) (sq_nonneg (c/n))
  exact u.trans (le_of_eq (by ring))
