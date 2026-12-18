module

public import EF.WeightedExhaust

@[expose] public section
/-! The three-family budget argument adapted from ThreeWise.Budget and Gap.
Only the layer ratios and increment bound depend on the weight. -/
open Finset
noncomputable section
namespace ThreeWise.Weighted
open EF.Weighted (rel rel_nn)
variable {q : ℝ} {n u d a b c m r : ℕ} {E F G : Family n} {p : Fin n}
private theorem univ_three : (univ : Finset (Fin 3)) = {0,1,2} := by decide

private def triple {α : Type} (a b c : α) (i : Fin 3) :=
  if i = 0 then a else if i = 1 then b else c

private theorem three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have : i ∈ ({0,1,2} : Finset (Fin 3)) := by rw [← univ_three]; simp
  simpa using this

private theorem sum_triple (a b c : ℕ) : (∑ i, triple a b c i) = a+b+c := by
  simp [univ_three,triple,add_assoc]

private theorem prod_three (f : Fin 3 → ℝ) : (∏ i, f i) = f 0 * f 1 * f 2 := by
  simp [univ_three,mul_assoc]


def Rare (q : ℝ) (E : Family n) (p : Fin n) : Prop :=
  EF.Weighted.deg q E p < 191/1000 * EF.weight q E

def Big (q : ℝ) (u : ℕ) (E F G : Family n) : Prop :=
  EF.Weighted.M q 3 n (n-u) ≤ EF.weight q E * EF.weight q F * EF.weight q G

theorem budget (hw : 1 ≤ q) (hu : u < n) (hs : a+b+c < u) (hm : m = min a (min b c))
    (hp : Big q u E F G) :
    1-z n m ≤ z n (m+1)*rel q E a*rel q F b*rel q G c := by
  have hb : EF.Weighted.M q 3 n (n-u) ≤ EF.Weighted.N q (triple E F G) := by
    rw [EF.Weighted.N,prod_three]; exact hp
  have h := EF.Weighted.budget_increment (K := triple a b c) hw (by decide)
    (by rw [sum_triple,Nat.sub_sub_self hu.le];exact hs) hb
  obtain ⟨j,hj⟩ : ∃ j, triple a b c j = m := by
    rcases (show a = m ∨ b = m ∨ c = m by omega) with e|e|e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    exact ⟨2,e⟩
  specialize h j
  rw [hj,prod_three,← mul_assoc,← mul_assoc] at h
  exact h

structure Small (q : ℝ) (E : Family n) (p : Fin n) (d a : ℕ) : Prop where
  right : Right E
  rare : Rare q E p
  cap : Cap E d a
  valid : d ≤ 4
  rank : d*a < n
  hw : 1 ≤ q

theorem Small.bound (h : Small q E p d a) (hp : ∀ i, i ≤ p) (hm : m ≤ a) :
    rel q E a ≤ W d (z n m) := by
  have hw := h.hw
  have hq : 0 < q := by linarith
  have hn := Nat.zero_lt_of_lt p.isLt
  have hd : (d:ℝ) ≤ 4 := by exact_mod_cast h.valid
  apply le_trans _ (W_anti h.valid (z_mono hn hm))
  unfold W
  rw [le_div_iff₀ (by linarith),mul_comm]
  exact (EF.Weighted.shadow_bound hq h.right hp h.cap h.rank h.rare.le).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (EF.Weighted.z_compare hw hn a)
      (Nat.cast_nonneg _)) _)

theorem Small.zero (h : Small q E p d 0) (hp : ∀ i, i ≤ p) : rel q E 0 ≤ 1 := by
  have hw := h.hw
  have hq : 0 < q := by linarith
  have ht := h.bound hp (le_refl 0)
  have hd : (d:ℝ) ≤ 4 := by exact_mod_cast h.valid
  have le : EF.weight q E ≤ 1/(1-d*(191/1000:ℝ)) := by
    simpa [rel,W,EF.S] using ht
  have hs : EF.weight q E < 5 := le.trans_lt ((div_lt_iff₀ (by linarith)).mpr (by linarith))
  have lt : EF.Weighted.deg q E p < 1 := by linarith only [hs,show EF.Weighted.deg q E p < 191/1000 * EF.weight q E from h.rare]
  have hz : degree E p = 0 := by
    by_contra! hh
    obtain ⟨A,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hh)
    have b := single_le_sum (f := fun X : Finset (Fin n) => q^X.card)
      (fun _ _ => by positivity) ha
    exact lt.not_ge ((one_le_pow₀ hw).trans b)
  have sub : E ⊆ {∅} := by
    intro X hx
    have hh := total_degree h.right hp
    rw [hz,mul_zero] at hh
    rw [mem_singleton,← card_eq_zero]
    exact Nat.eq_zero_of_le_zero ((single_le_sum (f := Finset.card)
      (fun _ _ => Nat.zero_le _) hx).trans hh)
  simpa [rel,EF.S,EF.weight] using EF.Weighted.mono hq sub

theorem makeSmall (hw : 1 ≤ q) (h : Peak E d a) (he : Right E) (hl : Rare q E p)
    (hd : d ≤ 4) : Small q E p d a := by
  obtain ⟨X,hx,rfl,hs⟩ := h.attained
  exact ⟨he,hl,h.cap,hd,sparse_rank (Nat.zero_lt_of_lt p.isLt) hs,hw⟩

private theorem Small.at_one (h : Small q E p d a) (hp : ∀ i, i ≤ p) :
    rel q E a ≤ max 1 (W d (z n 1)) := by
  obtain _|a := a
  · exact (h.zero hp).trans (le_max_left _ _)
  exact (h.bound hp (by omega)).trans (le_max_right _ _)

theorem budget_pos (hu : u < n) (hs : a+b+c < u)
    (hE : Small q E p d a) (hd : d = 3 ∨ d = 4) (hF : Small q F p 3 b) (hG : Small q G p 3 c)
    (hmax : ∀ i, i ≤ p) (hp : Big q u E F G) :
    0 < min a (min b c) := by
  have hw := hE.hw
  have hq0 : 0 < q := by linarith
  by_contra! hz
  have h := budget hw hu hs (show 0 = min a (min b c) by omega) hp
  rw [z_zero,sub_zero] at h
  have he := hE.at_one hmax
  have hf := hF.at_one hmax
  have hg := hG.at_one hmax
  have hm := prod_le (x := 0) (z_nonneg _ _) (rel_nn hq0 _ _) (rel_nn hq0 _ _)
    (rel_nn hq0 _ _) (by rw [sub_zero]; exact h) he hf hg
  rw [sub_zero] at hm
  by_cases h1 : z n 1 ≤ 191/1000
  · have ha : max 1 (W d (z n 1)) ≤ W 4 (z n 1) := by
      rcases hd with rfl|rfl <;> apply max_le <;> unfold W <;> norm_num <;> linarith
    have hb : max 1 (W 3 (z n 1)) = W 3 (z n 1) := by
      apply max_eq_right; unfold W; norm_num; linarith
    rw [hb] at hm
    have hh := hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (z_nonneg _ _)) (sq_nonneg _))
    linarith only [hh,scalar43 (z n 1),z_nonneg n 1]
  · have ha : max 1 (W d (z n 1)) = 1 := by
      rcases hd with rfl|rfl <;> apply max_eq_left <;> unfold W <;> norm_num <;> linarith
    have hb : max 1 (W 3 (z n 1)) = 1 := by
      apply max_eq_left; unfold W; norm_num; linarith
    rw [ha,hb,one_pow,mul_one,mul_one] at hm
    exact (z_lt (show 1 < n by omega)).not_ge hm

private theorem improved (hf : Peak F 3 b) (hg : Peak G 3 c)
    (hc : Prefix (a+b+c) E F G) (ha : a ≤ 3) : Cap E 2 a := by
  obtain ⟨Y,hy,rfl,sy⟩ := hf.attained
  obtain ⟨Z,hz,rfl,sz⟩ := hg.attained
  intro X hx sx
  obtain ⟨h,hn,ht⟩ := hc X hx Y hy Z hz
  by_cases hp : 0 < h
  · have := sx h hp hn
    have := sy h hp hn
    have := sz h hp hn
    have := card_sdiff_add_card_inter X (suffix n h)
    have := card_sdiff_add_card_inter Y (suffix n h)
    have := card_sdiff_add_card_inter Z (suffix n h)
    omega
  have hh := card_eq_zero.mp ((card_suffix hn).trans (by omega : h = 0))
  rw [hh] at ht
  simp only [sdiff_empty] at ht
  omega

private theorem step_factor (hm : 0 < m) (hn : m < n) : z n (m+1) ≤ 2*z n m := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  apply le_of_mul_le_mul_right _ (by linarith : 0 < (m:ℝ))
  linarith only [z_step (by omega) hn,mul_nonneg (z_nonneg n m) (sub_nonneg.mpr h1)]

private theorem complete_three (hu : u < n)
    (he : Small q E p 3 a) (hf : Small q F p 3 b) (hg : Small q G p 3 c)
    (hmax : ∀ i, i ≤ p) (hp : Big q u E F G) : u ≤ a+b+c := by
  have hw := he.hw
  have hq0 : 0 < q := by linarith
  by_contra! hs
  let m := min a (min b c)
  have hm : 0 < m := budget_pos hu hs he (Or.inl rfl) hf hg hmax hp
  have ht := prod_le (z_nonneg _ _) (rel_nn hq0 _ _) (rel_nn hq0 _ _) (rel_nn hq0 _ _)
    (budget hw hu hs (m := m) rfl hp) (he.bound hmax (m := m) (by unfold m; omega))
    (hf.bound hmax (m := m) (by unfold m; omega)) (hg.bound hmax (by unfold m; omega))
  have hnn := (rel_nn hq0 _ _).trans (he.bound hmax (m := m) (by unfold m; omega))
  have hq := step_factor hm (show m < n by unfold m; omega)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hnn) (sq_nonneg (W 3 (z n m)))
  exact (scalar33 _).not_ge (ht.trans hh)

private theorem tight (hu : u < n) (hs : r+b+c = u)
    (he : Small q E p 4 a) (hf : Small q F p 3 b) (hg : Small q G p 3 c)
    (h2 : b ≤ 3 → Cap F 2 b) (h3 : c ≤ 3 → Cap G 2 c)
    (hmax : ∀ i, i ≤ p) (hp : Big q u E F G) : r ≤ a := by
  have hw := he.hw
  have hq0 : 0 < q := by linarith
  by_contra! hr
  have hsum : a+b+c < u := by omega
  let m := min a (min b c)
  have hm : 0 < m := budget_pos hu hsum he (Or.inr rfl) hf hg hmax hp
  have ha : m ≤ a := by unfold m; omega
  have hb : m ≤ b := by unfold m; omega
  have hc : m ≤ c := by unfold m; omega
  have hn : m < n := by omega
  have hA := he.bound hmax ha
  have hnn := (rel_nn hq0 _ _).trans hA
  have hq := step_factor hm hn
  have h (Q : ℝ) (f : rel q F b ≤ Q) (g : rel q G c ≤ Q) :=
    prod_le (z_nonneg _ _) (rel_nn hq0 _ _) (rel_nn hq0 _ _) (rel_nn hq0 _ _)
      (budget hw hu hsum (m := m) rfl hp) hA f g
  by_cases hm4 : 4 ≤ m
  · have h4 : (4:ℝ) ≤ m := by exact_mod_cast hm4
    have hq' : z n (m+1) ≤ 5/4*z n m := by
      apply le_of_mul_le_mul_right _ (by linarith : 0 < (m:ℝ))
      linarith only [z_step (by omega) hn,mul_nonneg (z_nonneg n m) (sub_nonneg.mpr h4)]
    have hh := h _ (hf.bound hmax hb) (hg.bound hmax hc)
    exact (scalar43 _).not_ge (hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hq' hnn) (sq_nonneg _)))
  have bound {D : Family n} {i : ℕ} (hi : m ≤ i) (hd : Small q D p 3 i)
      (ht : i ≤ 3 → Cap D 2 i) :
      rel q D i ≤ max (W 2 (z n m)) (W 3 (z n (m+1))) := by
    by_cases hle : i ≤ 3
    · have hh : Small q D p 2 i := ⟨hd.right,hd.rare,ht hle,by decide,by have := hd.rank; omega,hw⟩
      exact (hh.bound hmax hi).trans (le_max_left _ _)
    exact (hd.bound hmax (by omega)).trans (le_max_right _ _)
  have hh := h _ (bound hb hf h2) (bound hc hg h3)
  rcases le_total (W 2 (z n m)) (W 3 (z n (m+1))) with heq|heq
  · rw [max_eq_right heq] at hh
    exact (scalar_shift (z_nonneg _ _) hq (z_lt hn)).not_ge hh
  rw [max_eq_left heq] at hh
  exact (scalar42 _).not_ge (hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq hnn) (sq_nonneg _)))


theorem close_gap (hw : 1 ≤ q) (hu : u < n) (hc : Cross u E F G)
    (he : Right E) (hf : Right F) (hg : Right G)
    (le : Rare q E p) (lf : Rare q F p) (lg : Rare q G p)
    (hmax : ∀ i, i ≤ p) (hp : Big q u E F G)
    (pe : Peak E 3 a) (pf : Peak F 3 b) (pg : Peak G 3 c)
    (qe : Peak E 4 r) : a = r := by
  have hE := makeSmall hw pe he le (by decide)
  have hF := makeSmall hw pf hf lf (by decide)
  have hG := makeSmall hw pg hg lg (by decide)
  have eq := le_antisymm (peak_sum pe pf pg (prefix_of_right he hf hg hc))
    (complete_three hu hE hF hG hmax hp)
  have eq' : b+c+a = u := by omega
  have eq'' : c+a+b = u := by omega
  refine le_antisymm (tight hu eq (makeSmall hw qe he le (by decide)) hF hG ?_ ?_ hmax hp)
    (qe.mono pe)
  · exact improved pg pe (prefix_of_right hf hg he (eq'.symm ▸ hc.rotate))
  · exact improved pe pf (prefix_of_right hg he hf (eq''.symm ▸ hc.rotate.rotate))

theorem exhaust (hw : 1 ≤ q) (hu : u < n) (hc : Cross u E F G)
    (he : Right E) (hf : Right F) (hg : Right G)
    (e0 : ∅ ∈ E) (f0 : ∅ ∈ F) (g0 : ∅ ∈ G)
    (le : Rare q E p) (lf : Rare q F p) (lg : Rare q G p)
    (hmax : ∀ i, i ≤ p) (hp : Big q u E F G)
    (qe : Peak E 4 a) (qf : Peak F 4 b) (qg : Peak G 4 c) : a+b+c = u := by
  obtain ⟨i,pe⟩ := peak_exists e0 3
  obtain ⟨j,pf⟩ := peak_exists f0 3
  obtain ⟨k,pg⟩ := peak_exists g0 3
  have ea := close_gap hw hu hc he hf hg le lf lg hmax hp pe pf pg qe
  have eb := close_gap hw hu hc.rotate hf hg he lf lg le hmax
    (by simpa [Big,mul_comm,mul_left_comm,mul_assoc] using hp) pf pg pe qf
  have ec := close_gap hw hu hc.rotate.rotate hg he hf lg le lf hmax
    (by simpa [Big,mul_comm,mul_left_comm,mul_assoc] using hp) pg pe pf qg
  have hs := le_antisymm (peak_sum pe pf pg (prefix_of_right he hf hg hc))
    (complete_three hu (makeSmall hw pe he le (by decide)) (makeSmall hw pf hf lf (by decide))
      (makeSmall hw pg hg lg (by decide)) hmax hp)
  omega
end ThreeWise.Weighted

namespace EF.Weighted
open ThreeWise.General (width)
theorem exhaust (q : ℝ) (hw : 1 ≤ q) {r n t : ℕ} (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    {G : Fin r → Family (n+1)} {K : Fin r → ℕ}
    (hu : UnionBound (n+1-t) G) (hs : ∀ i, Right (G i))
    (hb : M q r (n+1) t ≤ N q G) (hf : ∀ i, Small r q (freq q (G i)))
    (he : ∀ i, (G i).Nonempty) (hd : ∀ i, Downward (G i))
    (hk : ∀ i, ThreeWise.Peak (G i) (width r) (K i)) : (∑ i, K i) = n+1-t := by
  rcases hr.eq_or_lt with e|h
  · subst r
    have hq : 0 < q := by linarith
    have rare (i) : ThreeWise.Weighted.Rare q (G i) (Fin.last n) := by
      unfold ThreeWise.Weighted.Rare
      rw [deg_last]
      exact (div_lt_iff₀ (positive hq (he i))).mp (hf i).1.1
    have empty (i) : ∅ ∈ G i := by
      obtain ⟨X,hx⟩ := he i
      exact hd i _ hx _ (empty_subset _)
    have e3 : (univ : Finset (Fin 3)) = {0,1,2} := by decide
    have b : ThreeWise.Weighted.Big q (n+1-t) (G 0) (G 1) (G 2) := by
      unfold ThreeWise.Weighted.Big
      rw [Nat.sub_sub_self (by omega)]
      simpa [N,e3,mul_assoc] using hb
    have := ThreeWise.Weighted.exhaust hw (by omega) (union_three hu) (hs 0) (hs 1)
      (hs 2) (empty 0) (empty 1) (empty 2) (rare 0) (rare 1) (rare 2) Fin.le_last b
      (hk 0) (hk 1) (hk 2)
    simpa [e3,add_assoc] using this
  exact exhaust_four hw h hu hs hb hf he hk
end EF.Weighted
