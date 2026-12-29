module

public import Myers.KFourCover

@[expose] public section

/-! Pay every exceptional point from the slacks of the four directions. -/
open Finset
namespace Myers.K4
variable {n : ℕ}
variable (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]

def coin (v : Fin n) (i : ℕ) :=
  if m r s v = R 2 i ∧ 0 < pairs r v ∧ 0 < pairs s v ∧ 0 < slack r s i then 1 else 0

def bonus (h : ℕ) (v : Fin n) := P^[2] (coin r s v) h

theorem bonus_pos {v : Fin n} {h : ℕ} (ht : tied h (m r s v))
    (hr : 0 < pairs r v) (hs : 0 < pairs s v) (ha : active r s v) :
    1 ≤ bonus r s h v := by
  have he : m r s v = R 2 (idx (m r s v)) := by rw [R,w_choose]; exact ht.2
  have e : coin r s v (idx (m r s v)) = 1 := by
    unfold coin
    rw [ite_eq_left ⟨he,hr,hs,ha⟩]
  change 1 ≤ P (P (coin r s v)) h
  have le (f : ℕ → ℕ) (i : ℕ) (hi : i ≤ h) : f i ≤ P f h :=
    single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  exact e.ge.trans ((le (coin r s v) _ ht.1).trans (le _ h le_rfl))

theorem budget [IsTrans (Fin n) r] [Std.Irrefl r] [IsTrans (Fin n) s] [Std.Irrefl s]
    (L : Lines r s 2) (f : Fin n → ℕ)
    (hf : ∀ x y, x ≠ y → f x ≤ f y → r x y ∨ s x y) (h : ℕ) :
    (∑ v, H (m r s v) h) + (∑ v, bonus r s h v) ≤ 4 * w 6 h := by
  have c (i) : ∑ v, coin r s v i ≤ slack r s i := by
    by_cases hp : 0 < slack r s i
    · simp only [coin, hp, and_true, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      exact pay r s L f hf i hp _ (fun v hv => (mem_filter.mp hv).2)
    · simp [coin,hp]
  have le (i) : (∑ v, (R 2 i - m r s v)) + (∑ v, coin r s v i) ≤ 4*w 4 i :=
    (Nat.add_le_add_left (c i) _).trans_eq (slack_eq r s L i)
  have e := Pit_mono le 2 h
  rw [Pit_add, Pit_sum, Pit_sum, Pit_smul, Pit_w] at e
  simp only [H_eq, Heven, bonus]
  exact e

variable (π : Equiv.Perm (Fin n))

theorem pointwise (h : ℕ) (hh : 2 ≤ h ∧ h ≤ 4) (hn : 4*(h+4) ≤ n)
    (L : Lines (Red π) (Blue π) 2) (v : Fin n) :
    (h+4).choose 4 ≤ charge π h v +
      bonus (Red π) (Blue π) h v + bonus (Blue π) (fl (Red π)) h v +
      bonus (fl (Red π)) (fl (Blue π)) h v + bonus (Red π) (fl (Blue π)) h v := by
  by_cases hb : charge π h v < (h+4).choose 4
  · obtain ⟨loss,⟨pa,pb,pc,pd⟩,⟨ta,tb,tc,td⟩,_⟩ := classify hh hb
    rw [add_comm (pairs (fl (Blue π)) v) (pairs (Red π) v)] at td
    change (h+4).choose 4 ≤ charge π h v + 1 at loss
    rcases positive π hh hn L v hb with e|e|e|e
    · have := bonus_pos _ _ ta pa pb e
      omega
    · have := bonus_pos _ _ tb pb pc e
      omega
    · have := bonus_pos _ _ tc pc pd e
      omega
    · have := bonus_pos _ _ td pa pd e
      omega
  · omega

theorem exception (h : ℕ) (hh : 2 ≤ h ∧ h ≤ 4) (hn : 4*(h+4) ≤ n)
    (hL : Lines (Red π) (Blue π) 2) :
    n * w 5 h ≤ mono π 4 univ + 4^2 * w 6 h := by
  obtain ⟨L3,L4,L2⟩ := hL.dirs
  have e1 := budget _ _ hL (fun x => x.val) (by
    intro x y hxy e
    have := π.injective.ne hxy
    unfold Red Blue
    grind) h
  have e2 := budget _ _ L2 (fun x => n - (π x).val) (by
    intro x y hxy e
    have := π.injective.ne hxy
    unfold fl Red Blue
    grind) h
  have e3 := budget _ _ L3 (fun x => n - x.val) (by
    intro x y hxy e
    have := π.injective.ne hxy
    unfold fl Red Blue
    grind) h
  have e4 := budget _ _ L4 (fun x => (π x).val) (by
    intro x y hxy e
    have := π.injective.ne hxy
    unfold fl Red Blue
    grind) h
  have he := sum_le_sum (s := univ) (fun v _ => pointwise π h hh hn hL v)
  simp only [charge,cost, add_comm (pairs (fl (Blue π)) _) (pairs (Red π) _),
    sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  unfold m at e1 e2 e3 e4
  rw [w_choose 4 h, mono, ← tot_split (Red π) 2 2, ← tot_split (Blue π) 2 2]
  unfold pairs at he e1 e2 e3 e4
  omega

end Myers.K4
