module

public import ThreeWise.Prefix

@[expose] public section

open Finset
namespace ThreeWise
variable {n u a b c : ℕ}

theorem S_positive (n k : ℕ) : 0 < S n k :=
  sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,by simp,by simp⟩

theorem S_succ (n k : ℕ) : S n (k+1) = S n k + n.choose (k+1) := sum_range_succ _ _

private theorem rank_ratio (n a : ℕ) :
    S n a * (n-a) < S n (a+1) * (a+1) := by
  unfold S
  rw [sum_range_succ' (fun i => n.choose i) (a+1),show n.choose 0 = 1 by simp,add_mul,one_mul]
  apply lt_of_le_of_lt _ (Nat.lt_add_of_pos_right (Nat.succ_pos _))
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (show i ≤ a by omega) n)).trans
    ((Nat.choose_succ_right_eq n i).symm.le.trans (Nat.mul_le_mul_left _ (by omega)))

theorem strict_ratio (hab : a < b) (hb : b ≤ n) :
    S n a * n.choose (b+1) < S n b * n.choose (a+1) := by
  induction b with
  | zero => omega
  | succ i ih =>
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (i+2))
    rw [mul_assoc, Nat.choose_succ_right_eq n (i+1)]
    have h1 : S n a * n.choose (i+1) ≤ S n i * n.choose (a+1) := by
      rcases (show a ≤ i by omega).eq_or_lt with he|he
      · rw [he]
      exact (ih he (by omega)).le
    have h2 := (rank_ratio n i)
    have h3 : S n i * (n-(i+1)) < S n (i+1)*(i+2) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega))
        (h2.trans_le (Nat.mul_le_mul_left _ (by omega)))
    have h4 := Nat.mul_lt_mul_of_pos_right h3 (Nat.choose_pos (show a+1 ≤ n by omega))
    linarith only [Nat.mul_le_mul_right (n-(i+1)) h1,h4]

theorem balance_pair (hab : a+1 < b) (hb : b ≤ n) :
    S n a*S n b < S n (a+1)*S n (b-1) := by
  have h := strict_ratio (show a < b-1 by omega) (show b-1 ≤ n by omega)
  rw [Nat.sub_add_cancel (by omega)] at h
  have he : S n b = S n (b-1) + n.choose b := by
    simpa [Nat.sub_add_cancel (show 1 ≤ b by omega)] using S_succ n (b-1)
  rw [S_succ,he]
  linarith

private def Good (n u a b c : ℕ) : Prop :=
  S n a*S n b*S n c ≤ M n u ∧
    (M n u ≤ S n a*S n b*S n c → max a (max b c) ≤ min a (min b c)+1)

private theorem Good.rotate (h : Good n u a b c) : Good n u b c a := by
  simpa [Good,mul_assoc,mul_left_comm,mul_comm,max_assoc,max_comm,max_left_comm,
    min_assoc,min_comm,min_left_comm] using h

private theorem Good.swap (h : Good n u a b c) : Good n u a c b := by
  simpa [Good,mul_assoc,mul_left_comm,mul_comm,max_comm,min_comm] using h

theorem balanced_max (hu : u ≤ n) (hs : a+b+c = u) :
    S n a*S n b*S n c ≤ M n u ∧
    (M n u ≤ S n a*S n b*S n c → max a (max b c) ≤ min a (min b c)+1) := by
  change Good n u a b c
  suffices ∀ m : ℕ, ∀ x y z : ℕ, x+y+z = u → x^2+y^2+z^2 < m → Good n u x y z from
    this _ a b c hs (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    have spread (x y z : ℕ) (hs : x+y+z = u) (hm : x^2+y^2+z^2 < m+1)
        (he : x+1 < y) : Good n u x y z := by
      have ht := Nat.mul_lt_mul_of_pos_right (balance_pair he (show y ≤ n by omega))
        (S_positive n z)
      have h' := ih (x+1) (y-1) z (by omega) (by
        have e : y = y-1+1 := by omega
        nlinarith [congrArg (fun i : ℕ => i^2) e])
      have hh := ht.trans_le h'.1
      exact ⟨hh.le,fun h => False.elim (hh.not_ge h)⟩
    intro x y z hsum hm
    by_cases h : max x (max y z) ≤ min x (min y z)+1
    · have hp : (0,x,y,z) ∈ params u := mem_params.mpr ⟨by omega,h⟩
      have ht := Finset.le_sup (f := productValue n) hp
      exact ⟨by simpa [M,productValue] using ht, fun _ => h⟩
    by_cases hxy : x+1 < y
    · exact spread x y z hsum hm hxy
    by_cases hyz : y+1 < z
    · exact (spread y z x (by omega) (by omega) hyz).rotate.rotate
    by_cases hzx : z+1 < x
    · exact (spread z x y (by omega) (by omega) hzx).rotate
    by_cases hxz : x+1 < z
    · exact (spread x z y (by omega) (by omega) hxz).swap
    by_cases hyx : y+1 < x
    · exact (spread y x z (by omega) (by omega) hyx).rotate.swap
    exact (spread z y x (by omega) (by omega) (by omega)).swap.rotate

/-- The end of the shifted product induction in the sparse case. -/
theorem sparse_case {E F G : Family n} (hu : u < n)
    (hE : Right E) (hF : Right F) (hG : Right G)
    (hc : Cross u E F G) (hs : a+b+c = u)
    (wa : Witness E a) (wb : Witness F b) (wc : Witness G c)
    (hp : M n u ≤ E.card * F.card * G.card) :
    E.card * F.card * G.card = M n u ∧ Canonical u E F G ∧
      (0,a,b,c) ∈ params u ∧ productValue n (0,a,b,c) = M n u ∧
      E = ball univ a ∧ F = ball univ b ∧ G = ball univ c := by
  obtain ⟨le,rigid⟩ := balanced_max hu.le hs
  obtain ⟨he,hf,hg⟩ := witness_rigidity hE hF hG hc hs wa wb wc (le.trans hp)
  have size : E.card*F.card*G.card = S n a*S n b*S n c := by
    rw [he,hf,hg]
    simp [card_ball]
  have eq := le_antisymm (size.le.trans le) hp
  have hm : (0,a,b,c) ∈ params u :=
    mem_params.mpr ⟨by omega,rigid (hp.trans size.le)⟩
  have hv : productValue n (0,a,b,c) = M n u := by
    simpa [productValue] using size.symm.trans eq
  exact ⟨eq,⟨0,a,b,c,hm,hv,univ,by simp,he,hf,hg⟩,hm,hv,he,hf,hg⟩

end ThreeWise
