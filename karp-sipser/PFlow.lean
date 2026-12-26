module
public import PBase
@[expose] public section
namespace Par
open KSRandom Finset Filter Topology
noncomputable section
variable {n : ℕ} {M : Type} {p K L a b : ℝ}

structure Flow (n : ℕ) (M : Type) (p : ℝ) (d : ℕ) where
  marks : Board n → Finset M
  go : Board n → M → Board n
  back : Board n → ℝ
  balance : ∀ f : Board n → ℝ, avg p (fun s => back s * f s) =
    avg p (fun s => p^d * ∑ m ∈ marks s, f (go s m))

namespace Flow
variable {d : ℕ} (F : Flow n M p d)
def rate (s : Board n) := p^d * (F.marks s).card
def gap (s : Board n) := F.back s - F.rate s
theorem variance (hp : 0 ≤ p) (hq : p ≤ 1)
    (step : ∀ s, ∀ m ∈ F.marks s, F.gap (F.go s m) - F.gap s ≤ K)
    (cap : ∀ s, F.rate s * K ≤ L) :
    (avg p (fun s => |F.gap s|))^2 ≤ L := by
  refine (avg_sq hp hq _).trans ?_
  simp only [sq_abs]
  simp only [sq]
  conv_lhs =>
    arg 2; ext s; lhs; unfold gap
  rw [show (fun s => (F.back s - F.rate s) * F.gap s) =
      (fun s => F.back s * F.gap s - F.rate s * F.gap s) by funext; ring,
      avg_sub,F.balance,← avg_sub]
  apply le_trans _ (avg_const (V:=Fin n × Fin n) p L).le
  apply avg_mono hp hq
  intro s
  apply le_trans _ (cap s)
  unfold rate
  rw [mul_assoc,mul_assoc,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp d)
  simpa [sum_sub_distrib] using sum_le_sum (s:=F.marks s) (step s)

def test (f : Board n → ℝ) (a : ℝ) (s : Board n) := f s / max a (F.rate s)

theorem test_le (f : Board n → ℝ) (hf : ∀ s, |f s| ≤ 1) (ha : 0 < a) (s : Board n) :
    |F.test f a s| ≤ 1/a := by
  rw [test,abs_div,abs_of_pos (lt_max_of_lt_left ha)]
  exact div_le_div₀ zero_le_one (hf s) ha (le_max_left _ _)

theorem smooth (f : Board n → ℝ) (hf : ∀ s, |f s| ≤ 1) (ha : 0 < a)
    (s t : Board n) (flip : f t = - f s) (change : |F.rate t - F.rate s| ≤ K) :
    |F.test f a t + F.test f a s| ≤ K/a^2 := by
  have x : 0 < max a (F.rate t) := lt_max_of_lt_left ha
  have y : 0 < max a (F.rate s) := lt_max_of_lt_left ha
  have h : |max a (F.rate t) - max a (F.rate s)| ≤ K := by
    rw [abs_le] at change ⊢
    constructor
    · rw [neg_le_sub_iff_le_add]
      exact max_le (by linarith [le_max_left a (F.rate t),abs_nonneg (F.rate t-F.rate s),
        (abs_le.mpr change)]) (by linarith [le_max_right a (F.rate t)])
    · rw [sub_le_iff_le_add]
      exact max_le (by linarith [le_max_left a (F.rate s),abs_nonneg (F.rate t-F.rate s),
        (abs_le.mpr change)]) (by linarith [le_max_right a (F.rate s)])
  unfold test
  rw [flip,div_add_div _ _ x.ne' y.ne',show -f s * max a (F.rate s) + max a (F.rate t) * f s =
    f s * (max a (F.rate t) - max a (F.rate s)) by ring,abs_div,abs_mul,
    abs_of_pos (mul_pos x y)]
  exact div_le_div₀ ((abs_nonneg _).trans change)
    ((mul_le_of_le_one_left (abs_nonneg _) (hf s)).trans h)
    (by positivity) (by rw [sq]; exact mul_le_mul (le_max_left _ _) (le_max_left _ _) ha.le x.le)

def both (f : Board n → ℝ) (a : ℝ) (s : Board n) :=
  p^d * ∑ m ∈ F.marks s, (F.test f a (F.go s m) + F.test f a s)

theorem both_est (hw : 0 ≤ p^d) (f : Board n → ℝ) (hf : ∀ s, |f s| ≤ 1) (ha : 0 < a)
    (s : Board n) (S : Finset M) (sub : S ⊆ F.marks s)
    (flip : ∀ m ∈ S, f (F.go s m) = -f s)
    (change : ∀ m ∈ S, |F.rate (F.go s m) - F.rate s| ≤ K) :
    |F.both f a s| ≤ (F.rate s - p^d*S.card)*(2/a) + p^d*S.card*(K/a^2) := by
  classical
  rw [both,abs_mul,abs_of_nonneg hw]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw)
  rw [← sum_sdiff sub]
  have out (m : M) (_ : m ∈ F.marks s \ S) :
      |F.test f a (F.go s m) + F.test f a s| ≤ 2/a :=
    (abs_add_le _ _).trans ((add_le_add (F.test_le f hf ha _) (F.test_le f hf ha _)).trans
      (by rw [← add_div]; norm_num))
  have inside (m : M) (hm : m ∈ S) := F.smooth f hf ha s (F.go s m) (flip m hm) (change m hm)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (sum_le_sum out)
    (sum_le_sum inside)) hw)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_sdiff_of_subset sub,
    Nat.cast_sub (card_le_card sub),rate]
  exact le_of_eq (by ring)

theorem cancel (hp : 0 ≤ p) (hq : p ≤ 1) (f : Board n → ℝ)
    (hf : ∀ s, |f s| ≤ 1) (ha : 0 < a)
    (bad : Board n → Prop) (hk : 0 ≤ K) (cap : ∀ s, F.rate s ≤ L*a)
    (small : ∀ s, ¬ bad s → a ≤ F.rate s ∧ |F.both f a s| ≤ K) :
    |2 * avg p f| ≤ avg p (fun s => |F.gap s|) * (1/a) + K +
      (4+2*L) * KSAttachment.mass p bad := by
  have eq : avg p (F.both f a) = avg p (fun s => (F.back s + F.rate s)*F.test f a s) := by
    unfold both
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_add,add_mul,avg_add,
      F.balance, rate,mul_assoc]
  let r := fun s => 2*f s - 2*F.rate s*F.test f a s
  have id : 2 * avg p f = avg p (fun s => r s + F.both f a s - F.gap s * F.test f a s) := by
    rw [avg_sub,avg_add,eq,← avg_add,← avg_sub,← avg_mul]
    apply avg_congr
    intro s
    unfold r gap
    ring
  rw [id,← avg_ind,← avg_mul,← avg_mul_right]
  conv_rhs => lhs; rhs; rw [← avg_const (V:=Fin n × Fin n) p K]
  rw [← avg_add,← avg_add]
  refine (abs_avg hp hq _).trans (avg_mono hp hq ?_)
  intro s
  have h := F.test_le f hf ha s
  have b : |r s + F.both f a s| ≤ K + (4+2*L) * ind (bad s) := by
    by_cases hs : bad s
    · rw [ind_yes hs]
      have pos : 0 ≤ F.rate s := by unfold rate; positivity
      have y : 0 < max a (F.rate s) := lt_max_of_lt_left ha
      have j : |F.rate s * F.test f a s| ≤ 1 := by
        rw [test,abs_mul,abs_of_nonneg pos,abs_div,abs_of_pos y,← mul_div_assoc,div_le_iff₀ y,one_mul]
        exact (mul_le_of_le_one_right pos (hf s)).trans (le_max_right _ _)
      have l : |F.both f a s| ≤ 2*L := by
        unfold both
        rw [abs_mul,abs_of_nonneg (pow_nonneg hp d)]
        apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hp d))
        have hh (m : M) (_ : m ∈ F.marks s) :
            |F.test f a (F.go s m) + F.test f a s| ≤ 2/a :=
          (abs_add_le _ _).trans ((add_le_add (F.test_le f hf ha _) h).trans
            (by rw [← add_div]; norm_num))
        apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum hh) (pow_nonneg hp d))
        rw [sum_const,nsmul_eq_mul,← mul_assoc]
        change F.rate s * (2/a) ≤ 2*L
        rw [← mul_div_assoc,div_le_iff₀ ha]
        linarith [cap s]
      unfold r
      rw [abs_le] at j l ⊢
      have k := abs_le.mp (hf s)
      constructor <;> linarith
    · obtain ⟨hl,hb⟩ := small s hs
      have z : r s = 0 := by
        unfold r test
        rw [max_eq_right hl]
        have := ha.trans_le hl
        field_simp
        ring
      simpa [z,ind_no hs] using hb
  have w : |F.gap s * F.test f a s| ≤ |F.gap s| * (1/a) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  linarith [abs_sub (r s + F.both f a s) (F.gap s * F.test f a s)]
