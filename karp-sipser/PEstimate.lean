module
public import PBalance
public import PSwitch
@[expose] public section
namespace Par
open KSRandom Finset KSAttachment Pin
noncomputable section
variable {n b : ℕ} {s : Board n} {c ε a : ℝ}
def bit (b : ℕ) (s : Board n) := 2 * ind (big (U.net s) % 2 = b) - 1

theorem bit_le (b : ℕ) (s : Board n) : |bit b s| ≤ 1 := by
  unfold bit
  rw [abs_le]
  constructor <;> linarith [ind_bounds (big (U.net s) % 2 = b)]

theorem variance (hn : 0 < (n:ℝ)) (hp : 0 ≤ c/n) (hq : c/n ≤ 1) :
    (avg (c/n) (fun s => |(flow n (c/n)).gap s|))^2 ≤ c^2*n*(5+2*c^2) := by
  apply Flow.variance _ hp hq (K:=5+2*c^2) _ (fun s =>
    mul_le_mul_of_nonneg_right (cap hn s) (by positivity))
  rintro s ⟨x,y,z⟩ hm
  have e := (abs_le.mp (change (c:=c) hn (x,y,z) hm)).1
  obtain ⟨h,hy,hz,d⟩ := choice_mem.mp hm
  have r : ((revV (add s x y z)).card:ℝ) ≤ (revV s).card + 5 := by
    exact_mod_cast (add_R h hy hz d).2
  have u := mul_le_mul_of_nonneg_left r (sq_nonneg (1-c/n))
  unfold Flow.gap
  change (1-c/n)^2 * (revV (add s x y z)).card - (flow n (c/n)).rate (move s (x,y,z)) -
    ((1-c/n)^2 * (revV s).card - (flow n (c/n)).rate s) ≤ _
  nlinarith [show (1-c/n)^2 ≤ 1 by nlinarith]

theorem estimate (hb : b < 2) (hn : 0 < (n:ℝ)) (he : 0 < ε) (ha : 0 < a)
    (ht : ((W s).card:ℝ) ≤ big (U.net s) + ε*n) :
    |(flow n (c/n)).both (bit b) (a*n) s| ≤ 2*c^2*ε/a + 2*c^4/(a^2*n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by exact_mod_cast hn)
  obtain ⟨i,_,bi⟩ := univ.exists_mem_eq_sup univ_nonempty (fun i => (part (U.net s) i).card)
  change big (U.net s) = _ at bi
  let T := part (U.net s) i
  have sub : T ⊆ W s := fun _ h => (part_iff.mp h).1
  have sub' : choices s T ⊆ forward s := by
    rintro ⟨x,y,z⟩ h
    obtain ⟨q,l,r,d⟩ := choice_mem.mp h
    exact choice_mem.mpr ⟨q,sub l,sub r,d⟩
  have flip (m) (hm : m ∈ choices s T) : bit b (move s m) = -bit b s := by
    obtain ⟨x,y,z⟩ := m
    obtain ⟨h,l,r,d⟩ := choice_mem.mp hm
    rw [move,bit,bit,add_big h (sub l) (sub r) d l r bi.symm]
    by_cases k : big (U.net s) % 2 = b
    · rw [ind_yes k,ind_no (by omega)]; norm_num
    · rw [ind_no k,ind_yes (by omega)]; norm_num
  apply le_trans ((flow n (c/n)).both_est (sq_nonneg _) (bit b) (bit_le b) (mul_pos ha hn)
    s (choices s T) sub' flip (fun m h => change hn m (sub' h)))
  rw [bi] at ht
  have q : (c/n)^2*(choices s T).card ≤ c^2*n :=
    le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub'))
      (sq_nonneg _)) (cap hn s)
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_right (lost (c:=c) hn he sub ht) (by positivity))
    (mul_le_mul_of_nonneg_right q (by positivity)))
  exact le_of_eq (by field_simp)
