module

public import Chet.Certificates
public import Chet.Series
public import Chet.Check

@[expose] public section

open Finset
namespace Chet
noncomputable section

theorem qpos : (0:ℝ) < Q := by unfold Q; positivity

def Covers (b : Box) (s g : ℝ) : Prop :=
  (b.sl : ℝ) ≤ s*Q ∧ s*Q ≤ b.su ∧ (b.gl : ℝ) ≤ -g*Q ∧ -g*Q ≤ b.gu

variable {m k p : ℕ} {s g : ℕ → ℝ} {a : ℝ}

def Prefix (xs : List Box) (s g : ℕ → ℝ) : Prop :=
  ∀ i (hi : i < xs.length), Covers xs[i] (s (i+1)) (g (i+1))

theorem boundSums (xs ys : List Box) (t : ℕ) (ht : t < k)
    (hx : ∀ i < t, ∃ b, xs[i]? = some b ∧ Covers b (s (t-i)) (g (t-i)))
    (hy : ∀ i < t, ∃ b, ys[i]? = some b ∧ Covers b (s (k-(t-i))) (g (k-(t-i)))) :
    let b := sums m k xs ys t
    let u := ∑ i ∈ range t, ((k:ℝ)-(i+1))*(-g (i+1))
    let v := ∑ i ∈ range t, ((m:ℝ)*(i+1)+k-(i+1))*s (k-(i+1))*(-g (i+1))
    (b.sl : ℝ) ≤ u*Q ∧ u*Q ≤ b.su ∧ (b.gl : ℝ) ≤ v*Q*Q ∧ v*Q*Q ≤ b.gu := by
  induction t generalizing xs ys with
  | zero => simp [sums, zeroBox]
  | succ t ih =>
    obtain ⟨x,hx0,_,_,xl,xu⟩ := hx 0 (by omega)
    obtain ⟨y,hy0,yl,yu,_⟩ := hy 0 (by omega)
    simp only [Nat.sub_zero] at xl xu yl yu
    have e := ih xs.tail ys.tail (by omega)
      (fun i hi => by simpa [List.getElem?_tail] using hx (i+1) (by omega))
      (fun i hi => by simpa [List.getElem?_tail] using hy (i+1) (by omega))
    obtain ⟨el,eu,fl,fu⟩ := e
    have ex : xs.headD zeroBox = x := by simp only [List.headD_eq_getD, List.getD, hx0, Option.getD_some]
    have ey : ys.headD zeroBox = y := by simp only [List.headD_eq_getD, List.getD, hy0, Option.getD_some]
    have d : (0:ℝ) ≤ k - ((t:ℝ)+1) := sub_nonneg.mpr (by exact_mod_cast ht.le)
    have w : (0:ℝ) ≤ m*((t:ℝ)+1)+(k-((t:ℝ)+1)) := by positivity
    have yg : 0 ≤ s (k-(t+1)) * Q := le_trans (by positivity) yl
    have xg : 0 ≤ -g (t+1) * Q := le_trans (by positivity) xl
    simp only [sums, ex, ey, sum_range_succ, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub ht.le, Nat.cast_one, add_mul]
    refine ⟨add_le_add el ?_,add_le_add eu ?_,add_le_add fl ?_,add_le_add fu ?_⟩
    · linarith only [mul_le_mul_of_nonneg_left xl d]
    · linarith only [mul_le_mul_of_nonneg_left xu d]
    · linarith only [mul_le_mul_of_nonneg_left (mul_le_mul yl xl (by positivity) yg) w]
    · linarith only [mul_le_mul_of_nonneg_left (mul_le_mul yu xu xg (by positivity)) w]

theorem rounding {l u x y d : ℕ} {z : ℝ} (hd : 0 < d)
    (hl : 0 < (l-x)/d)
    (lo : (l:ℝ)-x ≤ z*d) (hi : z*d ≤ (u:ℝ)-y) :
    (↑((l-x)/d) : ℝ) ≤ z ∧ z ≤ ↑((u-y)/d+1) := by
  have hx : x ≤ l := by
    by_contra! h
    simp [Nat.sub_eq_zero_of_le h.le] at hl
  have h1 : (↑((l-x)/d) : ℝ)*d ≤ ↑(l-x) := by exact_mod_cast Nat.div_mul_le_self (l-x) d
  rw [Nat.cast_sub hx] at h1
  have h2 : (↑(u-y) : ℝ) < ↑((u-y)/d+1)*d := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((u-y)/d))
  have h3 : (u:ℝ) ≤ ↑(u-y)+ (y:ℝ) := by exact_mod_cast (show u ≤ u-y+y by omega)
  exact ⟨le_of_mul_le_mul_right (h1.trans lo) (by positivity),
    le_of_mul_le_mul_right (by linarith) (Nat.cast_pos.mpr hd : (0:ℝ) < d)⟩

theorem rootBounds (hm : 0 < m) (ha : 0 < a) (har : a^m = (m:ℝ)+1)
    (hl : p^m ≤ (m+1)*Q^m) (hu : (m+1)*Q^m < (p+1)^m) :
    (p:ℝ) ≤ a*Q ∧ a*Q ≤ (p:ℝ)+1 := by
  have e : (a*Q)^m = ((m:ℝ)+1)*Q^m := by rw [mul_pow,har]
  constructor
  · by_contra! h
    have f := pow_lt_pow_left₀ h (by positivity) hm.ne'
    rw [e] at f
    exact (not_lt.mpr (by exact_mod_cast hl)) f
  · by_contra! h
    have f := pow_lt_pow_left₀ h (by positivity) hm.ne'
    rw [e] at f
    exact (not_lt.mpr (by exact_mod_cast hu.le)) f

set_option maxHeartbeats 2000000 in
theorem step {xs : List Box} (hk : 0 < k) (hm : k < m)
    (h : Recurrence m a s g) (ha : 0 < a)
    (hp : (p:ℝ) ≤ a*Q ∧ a*Q ≤ (p:ℝ)+1)
    (len : xs.length = k-1) (cov : Prefix xs s g)
    (hl : 0 < (next m p k xs).sl) (hg : 0 < (next m p k xs).gl) :
    Covers (next m p k xs) (s k) (g k) := by
  have bd := boundSums (m:=m) (k:=k) (s:=s) (g:=g) xs.reverse xs (k-1) (by omega)
    (fun i hi => by
      have hi' : i < xs.reverse.length := by simpa [len]
      refine ⟨_,List.getElem?_eq_getElem hi',?_⟩
      rw [List.getElem_reverse]
      convert cov (xs.length-1-i) (by omega) using 1 <;> congr 2 <;> omega)
    (fun i hi => by
      have hi' : i < xs.length := by omega
      refine ⟨_,List.getElem?_eq_getElem hi',?_⟩
      rw [show k-(k-1-i) = i+1 by omega]
      exact cov i hi')
  let b := sums m k xs.reverse xs (k-1)
  let u := ∑ i ∈ range (k-1), ((k:ℝ)-(i+1))*(-g (i+1))
  let v := ∑ i ∈ range (k-1), ((m:ℝ)*(i+1)+k-(i+1))*s (k-(i+1))*(-g (i+1))
  obtain ⟨ul,uu,vl,vu⟩ := bd
  change (b.sl:ℝ) ≤ u*Q at ul
  change u*Q ≤ (b.su:ℝ) at uu
  change (b.gl:ℝ) ≤ v*Q*Q at vl
  change v*Q*Q ≤ (b.gu:ℝ) at vu
  obtain ⟨hs,hg'⟩ := h.2.2 k hk hm
  have e : (∑ j ∈ range k, ((k:ℝ)-j)*g j) = k-u := by
    conv_lhs => arg 1; rw [← Nat.sub_add_cancel hk]
    rw [sum_range_succ',h.2.1]
    simp [u,mul_neg,sum_neg_distrib,sub_eq_add_neg,add_comm]
  rw [e] at hs
  have f : (m:ℝ)*k*(-g k) = k*s k - v := by
    simp [v,mul_neg,sum_neg_distrib,hg']
  have q := qpos
  have uq : 0 ≤ u*Q := le_trans (by positivity) ul
  let z := (k+1)*Q*Q
  have ss := rounding (l:=m*(z+p*b.sl)) (x:=m*((p+1)*k*Q))
    (u:=m*(z+(p+1)*b.su)) (y:=m*(p*k*Q)) (d:=(m-k)*Q) (z:=s k*Q)
    (by unfold Q; exact Nat.mul_pos (by omega) (by positivity))
    (by rw [← Nat.mul_sub]; exact hl)
    (by
      unfold z
      push_cast [Nat.cast_sub hm.le]
      linarith only [congrArg (fun x : ℝ => x*Q*Q) hs,
        mul_le_mul_of_nonneg_left (mul_le_mul hp.1 ul (by positivity) (by positivity)) (Nat.cast_nonneg (α:=ℝ) m),
        mul_le_mul_of_nonneg_right hp.2 (show (0:ℝ) ≤ m*(k:ℝ)*Q by positivity)])
    (by
      unfold z
      push_cast [Nat.cast_sub hm.le]
      linarith only [congrArg (fun x : ℝ => x*Q*Q) hs,
        mul_le_mul_of_nonneg_left (mul_le_mul hp.2 uu uq (by positivity)) (Nat.cast_nonneg (α:=ℝ) m),
        mul_le_mul_of_nonneg_right hp.1 (show (0:ℝ) ≤ m*(k:ℝ)*Q by positivity)])
  rw [← Nat.mul_sub, ← Nat.mul_sub] at ss
  let c := next m p k xs
  change (c.sl:ℝ) ≤ s k*Q ∧ s k*Q ≤ c.su at ss
  refine ⟨ss.1,ss.2,?_⟩
  have hm0 : 0 < m := by omega
  apply rounding (l:=k*c.sl*Q) (x:=b.gu) (u:=k*c.su*Q) (y:=b.gl)
    (d:=m*k*Q) (by unfold Q; positivity) hg
  · push_cast
    linarith only [congrArg (fun x : ℝ => x*Q*Q) f,vu,
      mul_le_mul_of_nonneg_right ss.1 (show (0:ℝ) ≤ k*(Q:ℝ) by positivity)]
  · push_cast
    linarith only [congrArg (fun x : ℝ => x*Q*Q) f,vl,
      mul_le_mul_of_nonneg_right ss.2 (show (0:ℝ) ≤ k*(Q:ℝ) by positivity)]

theorem run {xs : List Box} {t : ℕ} (hk : 0 < k) (hm : k+t = m)
    (h : Recurrence m a s g) (ha : 0 < a)
    (hp : (p:ℝ) ≤ a*Q ∧ a*Q ≤ (p:ℝ)+1)
    (len : xs.length = k-1) (cov : Prefix xs s g)
    (ok : check m p k xs t = true) :
    ∀ j : ℕ, k ≤ j → j < m → 0 < s j ∧ g j < 0 := by
  induction t generalizing xs k with
  | zero => intros; omega
  | succ t ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_iff] at ok
    obtain ⟨⟨hl,hg⟩,ok⟩ := ok
    have e := step hk (by omega) h ha hp len cov hl hg
    intro j hj hjm
    rcases hj.eq_or_lt with rfl|lt
    · have hq := qpos
      have es := lt_of_lt_of_le (Nat.cast_pos.mpr hl) e.1
      have eg := lt_of_lt_of_le (Nat.cast_pos.mpr hg) e.2.2.1
      exact ⟨pos_of_mul_pos_left es hq.le, neg_pos.mp (pos_of_mul_pos_left eg hq.le)⟩
    apply ih (k:=k+1) (xs:=xs ++ [next m p k xs]) (by omega) (by omega)
      (by simp; omega) _ ok j lt hjm
    intro i hi
    by_cases hi' : i < xs.length
    · rw [List.getElem_append_left hi']
      exact cov i hi'
    · simp at hi
      rw [List.getElem_append_right (by omega)]
      simpa only [show i-xs.length = 0 by omega, show i+1 = k by omega, List.getElem_cons_zero] using e

theorem finiteSigns (hm : 0 < m) (hm' : m < 128) (ha : 0 < a)
    (har : a^m = (m:ℝ)+1) (h : Recurrence m a s g) :
    ∀ k : ℕ, 0 < k → k < m → 0 < s k ∧ g k < 0 := by
  obtain ⟨p,hp⟩ := certified m hm hm'
  simp only [valid,Bool.and_eq_true,decide_eq_true_iff] at hp
  obtain ⟨⟨hl,hu⟩,ok⟩ := hp
  exact run (k:=1) (by decide) (by omega) h ha (rootBounds hm ha har hl hu) rfl
    (by simp [Prefix]) ok

end
end Chet
