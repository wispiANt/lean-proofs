module

public import Four.DerivEval
public import UI4.Certificates

@[expose] public section

open Finset UI4.Gram
namespace UI4.Deriv
noncomputable section

def sBlocks (n : ℕ) : List Block := (List.range n).flatMap fun b =>
  [(n+1, if b == 0 then 1 else 0, sym (b+1)),
   (n+1, if b == 0 then 0 else 1, combine (sym 0) (sym (b+1)) (-1))]
def sRows (n : ℕ) : List Row := (List.range n).map fun b =>
  (n+1, fun j => diff (sym (b+1) 0 j) (sym 0 (b+1) j))
def sTriples (n : ℕ) : Form :=
  (List.range n).flatMap fun a => (List.range n).flatMap fun b =>
    (List.range n).flatMap fun c =>
      scale (-Gram.numerator n a b c false) (sym (b+1) (a+1) (c+1))
def sTarget (n : ℕ) : Form :=
  scale ((n-1)*(n-2)*(n-3) : ℕ) (sym 0 0 0) ++ sTriples n

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
-- Replay with the triples in summation order.
lemma checked (n : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 6) :
    verify sandData[n-4]! (sBlocks n) (sRows n) (sTarget n) = true := by
  have h : n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases h with rfl|rfl|rfl <;> decide +kernel

def sValues (g : RMat) (x : ℕ → RMat) := encode (fun i => Nat.casesOn (motive := fun _ => RMat) i g x)

lemma sG (g : RMat) (x : ℕ → RMat) (hg : Symm g) (i j : ℕ) (hi : i < 10) (hj : j < 10) :
    eval (sValues g x) (sym 0 i j) = g i j :=
  decode (fun i => Nat.casesOn (motive := fun _ => RMat) i g x) 0 hg i j hi hj

lemma sX (g : RMat) (x : ℕ → RMat) (b : ℕ) (hx : Symm (x b))
    (i j : ℕ) (hi : i < 10) (hj : j < 10) :
    eval (sValues g x) (sym (b+1) i j) = x b i j :=
  decode (fun i => Nat.casesOn (motive := fun _ => RMat) i g x) (b+1) hx i j hi hj

theorem small (n : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 6) (g : RMat) (x : ℕ → RMat)
    (hg : Symm g) (hx : ∀ b < n, Symm (x b))
    (hp : ∀ b < n, PSD (n+1) (x b))
    (hq : ∀ b < n, PSD (n+1) (fun i j => g i j - x b i j))
    (row : ∀ b < n, ∀ j < n+1, x b 0 j = g (b+1) j) :
    ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range n,
      (Gram.numerator n a b c false : ℝ) * x b (a+1) (c+1) ≤
    (((n-1)*(n-2)*(n-3) : ℕ) : ℝ) * g 0 0 := by
  have r : zeroRows (sValues g x) (sRows n) := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    replace hb := List.mem_range.mp hb
    intro j hj
    change j < n+1 at hj
    dsimp only
    rw [eval_diff,sX g x b (hx b hb) _ _ (by omega) (by omega),
      sG g x hg _ _ (by omega) (by omega),row b hb j hj,sub_self]
  have p : valid (sValues g x) (sBlocks n) := by
    intro z hz
    obtain ⟨b,hb,hz⟩ := List.mem_flatMap.mp hz
    replace hb := List.mem_range.mp hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · apply (hp b hb).congr
      exact fun i hi j hj => (sX g x b (hx b hb) i j (by omega) (by omega)).symm
    · apply (hq b hb).congr
      intro i hi j hj
      dsimp only [decoded]
      rw [eval_combine,sX g x b (hx b hb) _ _ (by omega) (by omega),
        sG g x hg _ _ (by omega) (by omega)]
      simp [sub_eq_add_neg]
  have h := (verify_sound _ r p (checked n hn hn')).1
  rw [sTarget,eval_append,eval_scale,sG g x hg _ _ (by decide) (by decide)] at h
  have e : eval (sValues g x) (sTriples n) =
      -(∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range n,
        (Gram.numerator n a b c false : ℝ) * x b (a+1) (c+1)) := by
    simp only [sTriples,eval_range,← sum_neg_distrib]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun c hc => ?_
    rw [eval_scale,sX g x b (hx b (mem_range.mp hb)) _ _
      (by have := mem_range.mp ha; omega) (by have := mem_range.mp hc; omega),
      Int.cast_neg,neg_mul]
  rw [e,Int.cast_natCast,← sub_eq_add_neg] at h
  exact sub_nonneg.mp h
