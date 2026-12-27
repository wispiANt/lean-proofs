module

public import PachTardos.SingleTies

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

lemma H_pos (hp : capped p) (m s : ℕ) : 0 < H p m s := by
  rw [H,cut_mass hp]
  exact mul_pos (factor_pos hp _) (prefix_pos (fun i _ => odds_unit hp i) _)

lemma G_pos (hp : capped p) (t s : ℕ) : 0 < G p t s := H_pos hp _ _

lemma H_lt (hp : capped p) (hs : s < m) (hm : m ≤ n) : H p m s < H p m (s+1) := by
  rw [H,H,cut_mass hp,cut_mass hp,F_succ (s+1)]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _
    (total_pos (fun i _ => odds_unit hp i) (by rw [first_card hm];omega))) (factor_pos hp _)

lemma P_even (p : Prob n) (t s : ℕ) : P p t (t+2*s) = G p t s ^ 2 := by
  unfold P hi lo G
  rw [show (t+2*s-t)/2 = s by omega,show t+2*s-t-s = s by omega,sq]

lemma P_odd (p : Prob n) (t s : ℕ) :
    P p t (t+2*s+1) = H p (t+2*s+1) s * H p (t+2*s+1) (s+1) := by
  unfold P hi lo
  rw [show (t+2*s+1-t)/2 = s by omega,show t+2*s+1-t-s = s+1 by omega]

lemma F_strict (hp : capped p) (hs : s < I.card) :
    total (odds p) I (s+1) * F (odds p) I s <
      F (odds p) I (s+1) * total (odds p) I s := by
  have hw (i) (_ : i ∈ I) := odds_unit hp i
  let w := odds p
  have hf := prefix_pos hw s
  have he := total_pos hw (show s+1 ≤ I.card from hs)
  have hc : 1 < F w I (s+2)/F w I (s+1) := by
    rw [lt_div_iff₀ hf,one_mul,F_succ (s+1)]
    exact lt_add_of_pos_right _ he
  have hg : 0 ≤ growth w I (F w I (s+2)/F w I (s+1)) (s+1) := by
    rw [growth,div_mul_cancel₀ _ hf.ne',sub_self]
  have hh := strict_prev hw hc hg
  rw [growth,sub_pos,div_mul_eq_mul_div,div_lt_iff₀ hf,F_succ (s+1),F_succ s] at hh
  rw [F_succ s]
  unfold w at hh
  linarith only [hh]

lemma left_test (hp : capped p) (ha : a.val = t+2*s) :
    let I := first n (t+2*s)
    let w := odds p
    let X := F w I (s+1) + w a * F w I s
    P p t (t+2*s) ≤ P p t (t+2*s+1) ↔
      w a*(1+w a)*total w I s*F w I (s+1) ≤ total w I (s+1)*X := by
  dsimp only
  rw [P_even,P_odd,G,H,H,H,cut_mass hp,cut_mass hp,cut_mass hp]
  have e := first_step a
  rw [ha] at e
  have hn : a ∉ first n (t+2*s) := by simp [ha]
  rw [e,← factor_step hp hn,F_insert hn,F_insert hn,mul_pow,mul_pow,
    mul_mul_mul_comm (factor p (insert a _)) _ (factor p (insert a _)),← sq]
  rw [mul_assoc,mul_le_mul_iff_right₀ (pow_pos (factor_pos hp _) 2),F_succ (s+1),F_succ s]
  constructor <;> intro h <;> linarith only [h]

lemma left_eq (hp : capped p) (ha : a.val = t+2*s) :
    let I := first n (t+2*s)
    let w := odds p
    let X := F w I (s+1) + w a * F w I s
    P p t (t+2*s) = P p t (t+2*s+1) ↔
      w a*(1+w a)*total w I s*F w I (s+1) = total w I (s+1)*X := by
  dsimp only
  rw [P_even,P_odd,G,H,H,H,cut_mass hp,cut_mass hp,cut_mass hp]
  have e := first_step a
  rw [ha] at e
  have hn : a ∉ first n (t+2*s) := by simp [ha]
  rw [e,← factor_step hp hn,F_insert hn,F_insert hn,mul_pow,mul_pow,
    mul_mul_mul_comm (factor p (insert a _)) _ (factor p (insert a _)),← sq]
  rw [mul_assoc,mul_right_inj' (pow_pos (factor_pos hp _) 2).ne',F_succ (s+1),F_succ s]
  constructor <;> intro h <;> linarith only [h]

lemma left_high (hp : capped p) (ht : 2 ≤ t) (ha : a.val = t+2*s)
    (h : P p t (t+2*s) ≤ P p t (t+2*s+1)) :
    let I := first n (t+2*s)
    let w := odds p
    w a*w a*total w I s < total w I (s+1) := by
  have hh := (left_test hp ha).mp h
  have hn : t+2*s ≤ n := by omega
  have hs := F_strict (s := s) (I := first n (t+2*s)) hp (by rw [first_card hn];omega)
  have hf := prefix_pos (I := first n (t+2*s)) (fun i _ => odds_unit hp i) s
  have hw := mul_lt_mul_of_pos_left hs (zero_lt_one.trans_le (odds_unit hp a))
  dsimp only at hh ⊢
  apply lt_of_mul_lt_mul_right _ hf.le
  linarith only [hh,hw]

lemma right_test (hp : capped p) (ht : 2 ≤ t) (hb : b.val = t+2*s+1) :
    let m := t+2*s+1
    P p t (t+2*(s+1)) ≤ P p t m ↔ H p m (s+1) ≤ odds p b ^ 2 * H p m s := by
  let j := t+2*s+1
  have h1 := H_lt hp (show s < j by dsimp [j];omega) (by dsimp [j];omega)
  have h2 : G p t (s+1) * (1+odds p b) = H p j (s+1) + odds p b * H p j s := by
    have he := first_step b
    rw [hb] at he
    have hn : b ∉ first n j := by simp [j,hb]
    rw [G,H,H,H,cut_mass hp,cut_mass hp,cut_mass hp,show t+2*(s+1) = j+1 by dsimp [j];omega,
      he,F_insert hn,← factor_step hp hn]
    ring
  have h3 : 0 < (1+odds p b)^2 := pow_pos (by linarith [odds_unit hp b]) _
  dsimp only
  rw [P_even,P_odd,← mul_le_mul_iff_left₀ h3,← mul_pow,h2]
  have hx := sub_pos.mpr h1
  change _ ≤ _ ↔ H p j (s+1) ≤ _
  conv_rhs => rw [← mul_le_mul_iff_left₀ hx]
  unfold j
  constructor <;> intro h <;> linarith only [h]
end PT
