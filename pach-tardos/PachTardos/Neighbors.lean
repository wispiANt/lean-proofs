module

public import PachTardos.Compare

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

def Dominates (p : Prob n) (t s : ℕ) : Prop :=
  t+2*s+1 ≤ n ∧ P p t (t+2*s) ≤ P p t (t+2*s+1) ∧
    (t+2*(s+1) ≤ n → P p t (t+2*(s+1)) ≤ P p t (t+2*s+1))

lemma winsPair.dominates (hw : winsPair p t (t+2*s+1)) : Dominates p t s :=
  ⟨hw.2.1,hw.2.2 _ (by omega) (by have := hw.2.1;omega),hw.2.2 _ (by omega)⟩

lemma Dominates.before (hp : capped p) (ht : 2 ≤ t) (h : Dominates p t s)
    (hr : r < s) : G p t r < G p t s := by
  obtain ⟨hn,hh,_⟩ := h
  cases s with
  | zero => omega
  | succ s =>
    have he : G p t s < G p t (s+1) := by
      by_contra! hle
      let i : Fin n := ⟨t+2*s,by omega⟩
      let j : Fin n := ⟨t+2*s+1,by omega⟩
      let a : Fin n := ⟨t+2*(s+1),hn⟩
      have hl := sub_nonpos.mpr hle
      rw [G_change (a := i) (b := j) hp rfl rfl] at hl
      have h0 := sub_nonpos.mp (nonpos_of_mul_nonpos_right hl (factor_pos hp _))
      have hw (k : Fin n) (_ : k ∈ first n (t+2*s)) := odds_unit hp k
      have hu := turn (I := first n (t+2*s)) (a := i) (b := j)
        (by simp [i]) (by simp [j,i]) hw
        (fun k hk => odds_order hp (by have := first_mem.mp hk;dsimp [j];omega))
        (odds_unit hp i) (odds_order hp (Nat.le_succ _))
        (by rw [first_card (by omega)];omega) h0
      have eq : first n (t+2*(s+1)) = insert j (insert i (first n (t+2*s))) := by
        rw [show t+2*(s+1) = t+2*s+2 by omega];exact first_two rfl rfl
      rw [← eq] at hu
      have hj := odds_order hp (x := j) (y := a) (by simp [j,a])
      have hpos := total_pos (I := first n (t+2*(s+1))) (k := s+1)
        (fun k _ => odds_unit hp k) (by rw [first_card (by omega)];omega)
      exact (left_high (a := a) hp ht rfl hh).not_ge
        (hu.le.trans (mul_le_mul_of_nonneg_right
          (mul_self_le_mul_self (zero_le_one.trans (odds_unit hp j)) hj) hpos.le))
    exact (G_earlier hp ht (by omega) he.le (show r ≤ s by omega)).1.trans_lt he

lemma next_ratio (hp : capped p) (hb : b ∉ I) (hm : ∀ i ∈ I, odds p i ≤ odds p b)
    (hs : 2*s+2 ≤ I.card)
    (h : F (odds p) I (s+2) ≤ odds p b^2 * F (odds p) I (s+1)) :
    total (odds p) (insert b I) (s+2) <
      odds p b ^ 2 * total (odds p) (insert b I) (s+1) := by
  let w := odds p
  have hw (j) (_ : j ∈ I) := odds_unit hp j
  have h0 := total_pos hw (show s ≤ I.card by omega)
  have h1 := total_pos hw (show s+1 ≤ I.card by omega)
  have hf := prefix_pos hw s
  have hc : total w I (s+1) < w b ^ 2 * total w I s := by
    have hh := F_strict hp (I := I) (s := s) (by omega)
    have he := mul_le_mul_of_nonneg_right h h0.le
    rw [F_succ (s+1)] at he
    apply lt_of_mul_lt_mul_right _ hf.le
    unfold w
    rw [F_succ s] at hh he ⊢
    linarith only [hh,he]
  obtain ⟨hl,hd⟩ := ratio_bounds hw hm hs
  have h2 : layerRatio w I (s+1) < layerRatio w I s := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (s:ℝ)+2 by positivity)
    unfold w
    linarith only [hl,hd]
  have h3 := (div_lt_iff₀ h1).mp (h2.trans ((div_lt_iff₀ h0).mpr hc))
  rw [total_insert hb,total_insert hb,mul_add]
  have h4 := mul_lt_mul_of_pos_left hc (zero_lt_one.trans_le (odds_unit hp b))
  unfold w at *
  linarith only [h3,h4]

lemma Dominates.after_rank (hp : capped p) (ht : 2 ≤ t) (h : Dominates p t s)
    (hb : b.val = t+2*s+1) :
    let J := first n (t+2*(s+1))
    total (odds p) J (s+2) < odds p b ^ 2 * total (odds p) J (s+1) := by
  have he := (right_test hp ht hb).mp (h.2.2 (by omega))
  rw [H,H,cut_mass hp,cut_mass hp,mul_left_comm,mul_le_mul_iff_right₀ (factor_pos hp _)] at he
  have hh := first_step b
  rw [hb] at hh
  dsimp only
  rw [show t+2*(s+1) = t+2*s+1+1 by omega,hh]
  exact next_ratio hp (by simp [hb])
    (fun i hi => odds_order hp (by have := first_mem.mp hi;omega))
    (by rw [first_card (by omega)];omega) he

lemma Dominates.next (hp : capped p) (ht : 2 ≤ t) (h : Dominates p t s)
    (ha : a.val = t+2*(s+1)) :
    total (odds p) (first n (t+2*(s+1))) (s+2) <
      odds p a * odds p a * total (odds p) (first n (t+2*(s+1))) (s+1) := by
  let j : Fin n := ⟨t+2*s+1,by omega⟩
  have hh := h.after_rank (b := j) hp ht rfl
  have hj := odds_order hp (x := j) (y := a) (by dsimp [j];omega)
  rw [sq] at hh
  exact hh.trans_le (mul_le_mul_of_nonneg_right
    (mul_self_le_mul_self (zero_le_one.trans (odds_unit hp j)) hj)
    (total_pos (fun i _ => odds_unit hp i) (by rw [first_card (by omega)];omega)).le)
end PT
