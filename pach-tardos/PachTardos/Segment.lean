module

public import PachTardos.CorePrice

@[expose] public section

namespace PT.Height
open Finset PT.Rank
variable {α : Type*} [DecidableEq α] {I J T : Finset α} {w : α → ℝ} {A : ℝ}
  {K k : ℤ} {f g : Face α} {p q : Finset α → ℝ}
  {P M Q N : Finset (Finset α)} {r B W : ℕ}

/-- J consists of tail positions before the last point. T instead
omits the first tail position. The core is I minus J. -/
theorem segment_obstruction
    (ha : 1 ≤ A) (hab : A ≤ (B : ℝ)) (hB : 2 ≤ B)
    (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ B)
    (hs : J ⊆ I) (hd : 2 ≤ J.card)
    (hW : (∑ i ∈ I \ J, w i) = W) (hK : 0 ≤ K) (hr : (r:ℤ) = K + J.card + 1)
    (h : Pair I r P M Q N) (ho : BestPair w B I r P M Q N)
    (hm : below P M) (hn : below Q N)
    (hz : 0 < mass₂ w B P M) (hz' : 0 < mass₂ w B Q N)
    (hne : (P \ M).Nonempty)
    (hg : Good T K ((I \ J).card : ℤ) f g) (hsh : Shift T f g)
    (hmax : Maximal w (I \ J) T A p q K (I \ J).card f g)
    (hk : K-(I \ J).card < k) (hl : k < (I \ J).card)
    (hp : ∀ Z ⊆ T, 0 < p Z) (hq : ∀ Z ⊆ T, 0 < q Z)
    (hf : ∃ Z ⊆ T, flat f g k Z)
    (hx : 0 < massL w (I \ J) T A p f g) (hy : 0 < massR w (I \ J) T A q K f g)
    (hact : ∃ Z ⊆ T, f Z ≠ g Z)
    (hab1 : (1+A)*absent w (I \ J) T A p f ≤ massL w (I \ J) T A p f g)
    (hab2 : (1+A)*absent w (I \ J) T A q (fun Z => K-g Z) ≤
      massR w (I \ J) T A q K f g) : False := by
  obtain ⟨u,v,huv,hv,he,hprice⟩ := price hg hsh hmax hk hl
    (fun i hi => hw i (mem_sdiff.mp hi).1) hp hq hf hK ha hx hy hact hab1 hab2
  exact no_priced_segment ha hab hB hw hb hs hd (by omega) huv hv.le hW
    hprice h ho hm hn hz hz' hne

/-- A single remaining tail point cannot be active with the required
section bound in the dual row. -/
lemma short_tail {X Y : ℝ} (ha : 1 ≤ A) (hab : A ≤ (B : ℝ)) (hB : 2 ≤ B)
    (hx : 0 < X) (hy : X ≤ (1+A)*Y) (hact : (B : ℝ)^2*Y ≤ X) : False := by
  have hb : 2 ≤ (B : ℝ) := by exact_mod_cast hB
  have h1 : 1+A < (B : ℝ)^2 := by nlinarith
  have h2 : 0 < Y := pos_of_mul_pos_right (hx.trans_le hy) (by linarith)
  exact (not_lt_of_ge (hact.trans hy)) (mul_lt_mul_of_pos_right h1 h2)
end PT.Height
