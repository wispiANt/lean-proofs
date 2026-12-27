module

public import TransferPay

@[expose] public section

/-! Fixed denominator signed sums. All gains and losses in a scan have
one common scale, so an arbitrary prefix needs only a natural accumulator. -/
namespace TwoColours.Cells.Scan
open Reduced

structure Mass where
  gain : ℕ
  loss : ℕ

def step (K : Fr) (a : Mass) (s : ℕ) :=
  s + K.num*a.gain - K.den*a.loss

def run (K : Fr) (a : ℕ → Mass) : ℕ → ℕ
  | 0 => 0
  | i+1 => step K (a i) (run K a i)

/-- A partial final cell can contribute zero even if its full cost is negative. -/
def need (K : Fr) (a : ℕ → Mass) (n : ℕ) :=
  run K a n + step K (a n) 0

noncomputable def cost (K : Fr) (scale : ℕ) (a : Mass) : ℝ :=
  (K.val*a.gain-a.loss)/scale

variable {scale n : ℕ} {K : Fr} {a : ℕ → Mass}

private lemma step_val (hs : 0 < scale) (v : Mass) (s : ℕ) :
    (step K v s : ℝ) / (K.den * (scale:ℝ)) =
      max 0 ((s:ℝ)/(K.den * (scale:ℝ)) + cost K scale v) := by
  have hd := K.den_pos
  have ht : 0 < (scale:ℝ) := by exact_mod_cast hs
  have he : (s:ℝ)/(K.den * (scale:ℝ)) + cost K scale v =
      (s+K.num*(v.gain:ℝ)-K.den*(v.loss:ℝ))/(K.den * (scale:ℝ)) := by
    unfold cost Fr.val
    field_simp
    ring
  rw [he,step]
  rcases le_total (K.den*v.loss) (s+K.num*v.gain) with h|h
  · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,max_eq_right]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by positivity)
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,max_eq_left]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h)) (by positivity)

lemma run_val (hs : 0 < scale) :
    (run K a n : ℝ) / (K.den * (scale:ℝ)) =
      backlog (fun i => cost K scale (a i)) n := by
  induction n with
  | zero => simp [run,backlog]
  | succ i ih => rw [run,step_val hs,ih,backlog]

theorem need_val (hs : 0 < scale) :
    (need K a n : ℝ) / (K.den * (scale:ℝ)) =
      backlog (fun i => cost K scale (a i)) n + max 0 (cost K scale (a n)) := by
  rw [need,Nat.cast_add,add_div,run_val hs,step_val hs,Nat.cast_zero,zero_div,zero_add]

/-- Two one-sided approximations work for all nonnegative K. -/
def Mass.Covers (v : Mass) (scale : ℕ) (row : TransferRow) (α width : ℝ) : Prop :=
  row.T * row.dhi * width ≤ v.gain / (scale:ℝ) ∧
    v.loss / (scale:ℝ) ≤ (α-row.D) * row.dlo * width

lemma Mass.upper {v : Mass} {row : TransferRow} {α width : ℝ}
    (h : v.Covers scale row α width) (K : Fr) :
    row.rate α K.val * width ≤ cost K scale v := by
  unfold TransferRow.rate cost
  rw [sub_div,mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left h.1 K.nn,h.2]

def accept (scale : ℕ) (K Z U : Fr) (a : ℕ → Mass) (n : ℕ) (xs : List (Fr × Fr)) :=
  let b := Z.mul (U.mul (Quad.amount (Fr.nat 0) xs))
  decide (need K a n * b.den ≤ b.num * (K.den * scale))

open Set
theorem early {r j d prec : ℕ} {C : Clock r} {R dh dy m : ℝ → ℝ}
    {u : Prices} {p α : ℝ} {Z U t b : Fr} {xs : List (Fr × Fr)}
    (prop : Proposals u) (s : SmoothClock C dh dy m)
    (strict : StrictMonoOn C.h (Icc 0 1)) (hj : 1 ≤ j)
    (hp : p ∈ Ioo (0:ℝ) 1)
    (hm : ∀ v ∈ Ioo (0:ℝ) 1, singleM C m j v ≤ α)
    (anti : AntitoneOn (eta C) (Ico 0 1))
    (nn : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ R p)
    (x : ℕ → ℝ) (row : ℕ → TransferRow)
    (h0 : 0 ≤ x 0) (hi : Monotone x) (hx : p ∈ Icc (x n) (x (n+1)))
    (hz : R p * singleW C j p ≤ Z.val) (hk : singleW C j p + Z.val ≤ K.val)
    (tiny : ∀ v ∈ Ioo 0 (x 0), singleM C m j v +
      R p * singleW C j p * singleT C dh m j v ≤ α)
    (cover : ∀ i ≤ n, (row i).D ≤ α ∧
      ∀ v ∈ Ioo (x i) (x (i+1)), v < p → (row i).covers C dh m j v)
    (mass : ∀ i ≤ n, (a i).Covers scale (row i) α (x (i+1)-x i))
    (hd : 1 ≤ d) (hdr : d ≤ r-1-j) (hs : 0 < scale)
    (ht : (1-C.h p)/C.h p ≤ t.val) (hu : u j p = b.val)
    (hl : U.val ≤ Quad.unit r j (C.h p))
    (grid : Quad.check d (j-1) prec t b (Fr.nat 0) xs = true)
    (ok : accept scale K Z U a n xs = true) :
    EarlyTest C R (cuts C u) dh m j p α := by
  refine early_scan prop s strict (by omega) hp hm anti nn x row h0 hi hx hz hk tiny cover
    (fun i => cost K scale (a i)) (fun i h => Mass.upper (mass i h) K)
    (Quad.paid hj hd hdr hp Z.nn ht hu grid ?_)
  rw [← need_val hs]
  let L : Fr := ⟨need K a n,K.den*scale,Nat.mul_pos K.pos hs⟩
  have hL : L.val ≤ (Z.mul (U.mul (Quad.amount (Fr.nat 0) xs))).val := by
    rw [← Fr.vle]
    exact ok
  rw [Fr.vmul,Fr.vmul] at hL
  have he : L.val = (need K a n : ℝ) / (K.den * (scale:ℝ)) := by
    simp [L,Fr.val]
  rw [← he]
  exact hL.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (Fr.nn _)) Z.nn)

end TwoColours.Cells.Scan
