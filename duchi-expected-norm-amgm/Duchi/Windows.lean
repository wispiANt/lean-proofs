module

public import Duchi.Five

@[expose] public section

/-! Four-edge windows can share a vertex. Superadditivity of the minimum
energy suffices, so the proof does not require independent windows. -/

noncomputable section
namespace Duchi
open Finset
variable {n : ℕ}

lemma iid_mono {m : ℕ} {f g : List (Fin n) → ℝ}
    (h : ∀ l, l.length = m → f l ≤ g l) : iid m f ≤ iid m g := by
  induction m generalizing f g with
  | zero => exact h [] rfl
  | succ m ih =>
    rw [iid,iid]
    exact sum_le_sum fun i _ => ih fun l hl => h (i::l) (by simp [hl])

lemma iid_affine (m : ℕ) (a b : ℝ) (f : List (Fin n) → ℝ) :
    iid m (fun l => a+b*f l) = n^m*a + b*iid m f := by
  induction m generalizing f with
  | zero => simp [iid]
  | succ m ih =>
    rw [iid,iid]
    simp only [ih,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring

def total (n m : ℕ) := iid (m+1) (@energy n)

lemma four_step (n m : ℕ) :
    (n:ℝ)^m * total n 4 + (n:ℝ)^4 * total n m ≤ total n (m+4) := by
  have p (a b c d e : Fin n) :=
    iid_mono (m := m) (f := fun l => energy [a,b,c,d,e] + 1*energy (e::l))
      (g := fun l => energy (a::b::c::d::e::l))
      (fun l _ => by rw [one_mul]; exact energy_split ..)
  simp only [↓iid_affine,one_mul] at p
  have z := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ =>
    sum_le_sum (s := univ) fun c _ => sum_le_sum (s := univ) fun d _ =>
      sum_le_sum (s := univ) fun e _ => p a b c d e
  simp only [sum_add_distrib, ← mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  unfold total
  simp only [iid]
  convert z using 1
  ring

lemma single_step (n m : ℕ) :
    (n:ℝ)^m * (n*((n:ℝ)-1)) + n * total n m ≤ total n (m+1) := by
  have p (a b : Fin n) :=
    iid_mono (m := m) (f := fun l => (if a=b then 0 else 1) + 1*energy (b::l))
      (g := fun l => energy (a::b::l))
      (fun l _ => by rw [one_mul]; exact edge_split ..)
  simp only [↓iid_affine,one_mul] at p
  have z := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ => p a b
  have e (a b : Fin n) : (if a=b then (0:ℝ) else 1) = 1 - if a=b then 1 else 0 := by
    split <;> norm_num
  simp only [e,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,sum_ite_eq,mem_univ,ite_true,mul_one] at z
  unfold total
  simp only [iid]
  convert z using 1
  ring

lemma crude (n m : ℕ) : (m:ℝ)*((n:ℝ)-1)*n^m ≤ total n m := by
  induction m with
  | zero =>
    simp [total,iid,energy,raw]
  | succ m ih =>
    push_cast
    rw [pow_succ]
    linarith only [single_step n m,mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg n)]

lemma five_gap (hn : 5 ≤ n) {r : ℕ} (hr : r ≤ 3) (h : r+5 ≤ n) :
    4*(n:ℝ)^5 + r*(n:ℝ)^4 < total n 4 := by
  have p := Fin.castLE_injective hn
  have b := fiveSum (Fin.castLE hn 0) (Fin.castLE hn 1) (Fin.castLE hn 2) (Fin.castLE hn 3)
    (Fin.castLE hn 4) (p.ne (by decide)) (p.ne (by decide)) (p.ne (by decide))
    (p.ne (by decide)) (p.ne (by decide)) (p.ne (by decide)) (p.ne (by decide))
    (p.ne (by decide)) (p.ne (by decide)) (p.ne (by decide)) hn
  apply lt_of_lt_of_le _ b
  by_cases l : n = 5
  · subst n; have : r = 0 := by omega
    rw [this]; norm_num
  by_cases m : n = 6
  · subst n
    have a : (r:ℝ) ≤ 1 := by exact_mod_cast (show r ≤ 1 by omega)
    push_cast; linarith
  have a : (7:ℝ) ≤ n := by exact_mod_cast (show 7 ≤ n by omega)
  have c : (r:ℝ) ≤ 3 := by exact_mod_cast hr
  have e : 0 ≤ (n:ℝ)-7 := by linarith
  have g : 0 < 8*((n:ℝ)-7)^3+99*((n:ℝ)-7)^2+312*((n:ℝ)-7)+29 := by positivity
  linarith only [mul_pos (show 0 < (n:ℝ) by linarith) g,
    mul_le_mul_of_nonneg_right c (show 0 ≤ (n:ℝ)^4 by positivity)]

lemma long_gap {m : ℕ} (hm : 4 ≤ m) (hn : m+1 ≤ n) :
    (m:ℝ)*n^(m+1) < total n m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨r,rfl⟩ : ∃ r, m = r+4 := ⟨m-4,by omega⟩
    have n5 : 5 ≤ n := by omega
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply lt_of_lt_of_le _ (four_step n r)
    push_cast
    rw [show r+4+1 = r+5 from rfl, pow_add]
    by_cases l : r ≤ 3
    · linarith only [mul_lt_mul_of_pos_left (five_gap n5 l hn) (pow_pos np r),
        mul_le_mul_of_nonneg_left (crude n r) (pow_pos np 4).le]
    have g := ih r (by omega) (by omega) (by omega)
    rw [pow_succ] at g
    have s := five_gap n5 (r := 0) (by decide) n5
    push_cast at s
    linarith only [mul_lt_mul_of_pos_left s (pow_pos np r),
      mul_lt_mul_of_pos_left g (pow_pos np 4)]

end Duchi
