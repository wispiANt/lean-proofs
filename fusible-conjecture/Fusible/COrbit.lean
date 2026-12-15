module
public import Fusible.CellLemma

@[expose] public section
namespace FusibleNumber.TheoremC
open GapA2 Cell
noncomputable section
open Classical

def base (v : ℚ) := Classical.epsilon (IsBase v)
def idx (v : ℚ) := Classical.epsilon (InIv (base v) (base v + gapOf (base v)) v)
def T (v : ℚ) := partner (base v) (base v + gapOf (base v)) v (idx v)

theorem base_spec {v : ℚ} (h : 1 ≤ v) : IsBase v (base v) :=
  Classical.epsilon_spec (exists_pred (t := v-1) (by linarith))
theorem strip_spec {v : ℚ} (h : 1 ≤ v) : InIv (base v) (base v + gapOf (base v)) v (idx v) :=
  Classical.epsilon_spec (cell_iv (base_spec h))
theorem T_lt {v : ℚ} (h : 1 ≤ v) : T v < v := (descent_value (strip_spec h)).2.2.2.2

def edge (x y : ℚ) (n : ℕ) := y+1-(y-x)/2^n
private theorem edge_mono {x y : ℚ} (h : x < y) : Monotone (edge x y) := by
  intro i j hij
  unfold edge
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_right₀ (by norm_num) hij)

theorem T_eq {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) : T q = partner x y q n := by
  obtain ⟨_, H, _, _, _, _, hH, hHe, _, hx0, _, _, hlo, hhi⟩ := iv_facts iv
  have hq : 1 ≤ q := by linarith
  have hb := base_spec hq
  have hbx : IsBase q x := by
    refine ⟨iv.1, by linarith, ?_⟩
    intro w hw hwq
    by_contra! h
    exact iv.2.2.2.1 w hw ⟨h, by linarith⟩
  have he : base q = x := le_antisymm (hbx.2.2 _ hb.1 hb.2.1) (hb.2.2 _ hbx.1 hbx.2.1)
  have hy : y = x + gapOf x := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
  have hc := strip_spec hq
  rw [he, ← hy] at hc
  have hm := edge_mono iv.2.2.1
  have hidx : idx q = n := by
    rcases lt_trichotomy (idx q) n with h | h | h
    · exact False.elim ((not_lt_of_ge ((hm h).trans iv.2.2.2.2.1)) hc.2.2.2.2.2)
    · exact h
    · exact False.elim ((not_lt_of_ge ((hm h).trans hc.2.2.2.2.1)) iv.2.2.2.2.2)
  simp only [T, he, ← hy, hidx]

/-- The orbit is used only up to the first terminal. -/
def orbit : ℕ → ℚ → ℚ
  | 0, v => v
  | n+1, v => orbit n (T v)
def Reaches (v : ℚ) := ∃ n, orbit n v < 2
def depth (v : ℚ) := if h : Reaches v then Nat.find h else 0
def weight (v : ℚ) := hmax (orbit (depth v) v)

theorem depth_low {v : ℚ} (hv : v < 2) : depth v = 0 := by
  have h : Reaches v := ⟨0,hv⟩
  rw [depth, dif_pos h]; exact Nat.le_zero.mp (Nat.find_min' h (m := 0) hv)

theorem depth_step {v : ℚ} (hv : 2 ≤ v) (ht : Reaches (T v)) : depth v = depth (T v) + 1 := by
  obtain ⟨k,hk⟩ := ht
  have ht : Reaches (T v) := ⟨k,hk⟩
  have h : Reaches v := ⟨k+1,hk⟩
  rw [depth, dif_pos h, depth, dif_pos ht]
  apply le_antisymm (Nat.find_min' h (m := Nat.find ht + 1) (Nat.find_spec ht))
  have hs := Nat.find_spec h
  cases e : Nat.find h with
  | zero => rw [e] at hs; exact False.elim ((not_lt_of_ge hv) hs)
  | succ n => rw [e] at hs; exact Nat.succ_le_succ (Nat.find_min' ht (m := n) hs)

/-- Every strictly smaller orbit terminates and telescopes. No `Good q` or depth hypothesis. -/
theorem smaller_orbit {q : ℚ} (ih : IH q) (v : ℚ) (hv : IsFusible v) (hlt : v < q) :
    Reaches v ∧ hmax v = depth v + weight v := by
  suffices key : ∀ s : {z : ℚ // IsFusible z}, s.val < q → Reaches s.val ∧ hmax s.val = depth s.val + weight s.val from key ⟨v,hv⟩ hlt
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro hsq
    by_cases h : s.val < 2
    · exact ⟨⟨0,h⟩, by simp [weight, depth_low h, orbit]⟩
    · have h1 : 1 ≤ s.val := by linarith
      have hs := strip_spec h1
      obtain ⟨hm,hh⟩ := ih _ s.property hsq _ _ _ hs
      change IsFusible (T s.val) at hm
      change hmax s.val = hmax (T s.val) + 1 at hh
      have lt := T_lt h1
      obtain ⟨ht,he⟩ := rec ⟨T s.val,hm⟩ lt (lt.trans hsq)
      change hmax (T s.val) = depth (T s.val) + weight (T s.val) at he
      have hd := depth_step (le_of_not_gt h) ht
      have hw : weight s.val = weight (T s.val) := by simp only [weight, hd, orbit]
      obtain ⟨k,hk⟩ := ht
      exact ⟨⟨k+1,hk⟩, by omega⟩

theorem orbit_bounds {q : ℚ} (ih : IH q) (i : ℕ) {v : ℚ} (hv : IsFusible v) (lt : v < q)
    (hi : i ≤ depth v) : IsFusible (orbit i v) ∧ orbit i v < q ∧
      depth (orbit i v) + i = depth v ∧ hmax (orbit i v) + i = hmax v := by
  induction i generalizing v with
  | zero => exact ⟨hv,lt,rfl,rfl⟩
  | succ i rec =>
    have h2 : 2 ≤ v := by
      by_contra! h
      rw [depth_low h] at hi; omega
    have h1 : 1 ≤ v := by linarith
    obtain ⟨hm,hh⟩ := ih v hv lt _ _ _ (strip_spec h1)
    change IsFusible (T v) at hm
    change hmax v = hmax (T v) + 1 at hh
    have tl := (T_lt h1).trans lt
    have hd := depth_step h2 (smaller_orbit ih _ hm tl).1
    obtain ⟨hF,hl,ds,hs⟩ := rec hm tl (by omega)
    exact ⟨hF,hl,by change depth (orbit i (T v)) + (i+1) = _; omega,
      by change hmax (orbit i (T v)) + (i+1) = _; omega⟩

end
end FusibleNumber.TheoremC
