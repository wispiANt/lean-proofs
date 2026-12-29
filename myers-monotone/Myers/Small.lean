module

public import Myers.SmallToll

@[expose] public section

/-! Four directions in the plane. Reindexing each as a left-to-right
permutation allows all four to use the same estimates. -/

open Finset Myers.Retain
namespace Myers.Small
variable {n : ℕ}

theorem transport (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (f : Equiv.Perm (Fin n)) (h : ∀ i j, s (f i) (f j) ↔ r i j) (v : Fin n) :
    num s (f v) = num r v ∧ amt s (f v) = amt r v := by
  have d (x) : num s (f x) = num r x := by
    have e := deg_map s r f.toEmbedding h x
    rw [show univ.map f.toEmbedding = univ by ext y; simp] at e
    exact e
  refine ⟨d v, ?_⟩
  rw [amt_eq,amt_eq,pred,pred,sum_filter,sum_filter,← Equiv.sum_comp f]
  simp only [h,d]

theorem rotated (q : ℕ) (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (x y : Equiv.Perm (Fin n)) (hr : ∀ i j, x i < x j ∧ y i < y j ↔ r i j)
    (hs : ∀ i j, x i < x j ∧ y j < y i ↔ s i j) :
    ∑ v, expense q (num r v) (num s v) (amt r v) (amt s v) ≤ 9*(q+1).choose 4 := by
  let σ := x.symm.trans y
  have ex (i : Fin n) : σ (x i) = y i := by simp [σ]
  have dr := transport r (Red σ) x (by simpa only [Red,ex] using hr)
  have ds := transport s (Blue σ) x (by simpa only [Blue,ex] using hs)
  apply le_trans _ (scan σ q)
  conv_rhs => rw [← Equiv.sum_comp x]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  change _ = expense q (num (Red σ) (x i)) (num (Blue σ) (x i)) _ _
  rw [(dr i).1,(dr i).2,(ds i).1,(ds i).2]

theorem local_sum {q a b c d : ℕ} (A B C E : ℕ) (hq : q ≤ 11)
    (hn : 3*q ≤ a+b+c+d) :
    4*q.choose 3 ≤ 2*(a*C + b*E + c*A + d*B) +
      expense q a b A B + expense q b c B C + expense q c d C E + expense q d a E A := by
  have h := local_bound A B C E hq hn
  unfold side at h
  unfold expense
  omega

variable (π : Equiv.Perm (Fin n))

theorem line (q : ℕ) (hq : q ≤ 11) (hn : 3*q ≤ n-1) :
    n*q.choose 3 ≤ mono π 3 univ + 9*(q+1).choose 4 := by
  have e1 := scan π q
  have e2 := rotated q (Blue π) (fl (Red π)) (π.trans Fin.revPerm) (Equiv.refl _)
    (by intro x y; simp [Blue,and_comm]) (by intro x y; simp [fl,Red,and_comm])
  have e3 := rotated q (fl (Red π)) (fl (Blue π)) Fin.revPerm (π.trans Fin.revPerm)
    (by intro x y; simp [fl,Red]) (by intro x y; simp [fl,Blue])
  have e4 := rotated q (fl (Blue π)) (Red π) π Fin.revPerm
    (by intro x y; simp [fl,Blue,and_comm]) (by intro x y; simp [Red,and_comm])
  have size (v : Fin n) : 3*q ≤ a π v + b π v + c π v + d π v := by
    obtain ⟨h1,h2,_⟩ := ranks π v
    omega
  have h := sum_le_sum (s := univ) fun v _ =>
    local_sum (amt (Red π) v) (amt (Blue π) v) (amt (fl (Red π)) v)
      (amt (fl (Blue π)) v) hq (size v)
  have r (s : Fin n → Fin n → Prop) [DecidableRel s] :
      ∑ v, num s v * amt (fl s) v = tot s 3 univ := by
    simpa only [num,amt,ch_one] using tot_split s 1 2 univ
  have r' (s : Fin n → Fin n → Prop) [DecidableRel s] :
      ∑ v, num (fl s) v * amt s v = tot s 3 univ := by
    rw [← tot_split s 2 1]
    exact sum_congr rfl fun v _ => by rw [ch_one,mul_comm]
  change (∑ v, expense q (num (Red π) v) (num (Blue π) v) _ _) ≤ _ at e1
  simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,← mul_sum] at h
  simp only [num] at e1 e2 e3 e4 r r'
  unfold a b c d at h
  rw [r,r,r',r'] at h
  unfold mono
  rw [← mul_assoc,mul_comm n _,mul_assoc] at h
  omega

theorem contact (n q : ℕ) (h : q = (n-1)/3) :
    n*q.choose 3 = F 3 n + 9*(q+1).choose 4 := by
  by_cases he : n/3=q
  · rw [← he]; exact F_contact 3 n (by decide)
  have hn : n/3=q+1 := by omega
  have hm : n%3=0 := by omega
  rw [F, hn, hm, zero_mul, add_zero, Nat.sub_zero, show n=3*(q+1) by omega,
    mul_assoc, Nat.add_one_mul_choose_eq q 3, show 3+1=(4:ℕ) by rfl]
  omega

theorem small (hn : n ≤ 36) : F 3 n ≤ monoCount π 4 := by
  let q := (n-1)/3
  have e := line π q (by unfold q; omega) (by unfold q; omega)
  rw [contact n q rfl, mono_eq π 3 (by decide)] at e
  exact Nat.le_of_add_le_add_right e

end Myers.Small
