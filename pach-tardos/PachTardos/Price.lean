module

public import PachTardos.Active

@[expose] public section

noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I J : Finset α} {w v : α → ℝ} {n : ℕ} {c : ℝ}

omit [DecidableEq α] in
lemma growth_congr (he : ∀ i ∈ I, w i = v i) :
    growth w I c n = growth v I c n := by
  have h (j : ℕ) : F w I j = F v I j :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ ht =>
      prod_congr rfl fun i hi => he i ((mem_powersetCard.mp ht).1 hi)
  rw [growth,growth,h,h]

lemma raise_one (hw : ∀ i ∈ I, 0 ≤ w i) {x : α} (hx : x ∈ I)
    (hle : w x ≤ v x) (he : ∀ i ∈ I.erase x, w i = v i)
    (hg : 0 ≤ growth w I c (n+1)) : 0 ≤ growth v I c (n+1) := by
  have hp := growth_remove hw hx hg
  have h1 := growth_insert (w := w) (notMem_erase x I) c n
  have h2 := growth_insert (w := v) (notMem_erase x I) c n
  rw [insert_erase hx] at h1 h2
  rw [h2,← growth_congr he,← growth_congr he]
  rw [h1] at hg
  exact hg.trans (add_le_add_right (mul_le_mul_of_nonneg_right hle hp) _)

lemma raise_tail (hw : ∀ i ∈ I, 0 ≤ w i) (hs : J ⊆ I)
    (hle : ∀ i ∈ J, w i ≤ v i) (he : ∀ i ∈ I \ J, w i = v i)
    (hg : 0 ≤ growth w I c (n+1)) : 0 ≤ growth v I c (n+1) := by
  induction J using Finset.induction_on generalizing v with
  | empty =>
    rw [← growth_congr (show ∀ i ∈ I, w i = v i by simpa using he)]
    exact hg
  | @insert x J hx ih =>
    let u := fun i => if i = x then w x else v i
    have hx' := hs (mem_insert_self _ _)
    have h0 (i) (hi : i ∈ J) : w i ≤ u i := by
      have hn : i ≠ x := fun h => hx (h ▸ hi)
      simpa [u,hn] using hle i (mem_insert_of_mem hi)
    have h1 (i) (hi : i ∈ I \ J) : w i = u i := by
      by_cases e : i = x
      · simp [u,e]
      · have h := he i (by simp [e,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2])
        simp [u,e,h]
    have h2 := ih (fun _ hi => hs (mem_insert_of_mem hi)) h0 h1
    have hu (i) (hi : i ∈ I) : 0 ≤ u i := by
      by_cases h : i ∈ J
      · exact (hw i hi).trans (h0 i h)
      · rw [← h1 i (mem_sdiff.mpr ⟨hi,h⟩)]
        exact hw i hi
    exact raise_one hu hx' (by simpa [u] using hle x (mem_insert_self _ _))
      (fun i hi => by simp [u,(mem_erase.mp hi).1]) h2

lemma S_lower (hw : ∀ i ∈ I, 1 ≤ w i) {B : ℝ} (hb : ∀ i ∈ I, w i ≤ B)
    (hn : n ≤ I.card) : (∑ i ∈ I, w i) - B*n ≤ S w I n := by
  induction n with
  | zero =>
    rw [S,← count]
    simp [outside,wt]
  | succ n ih =>
    have h := (drops hw hb (show n < I.card from hn)).2
    have h' := ih (by omega)
    push_cast
    linarith

def ratio (w : α → ℝ) (I : Finset α) (u : ℕ) :=
  total w I (u+1) / total w I u

lemma price_bound {A B : ℝ} (ha : 1 ≤ A) (hab : A ≤ B)
    (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ B)
    {u v : ℕ} (hu : u ≤ I.card) (hv : v ≤ I.card)
    (hp : (ratio w I u - 1) * ratio w I v < A*(A+1)) :
    (∑ i ∈ I, w i) < B*(u+v+1)+u+1 := by
  by_contra! hn
  have h (j : ℕ) (hj : j ≤ I.card) :
      (∑ i ∈ I, w i) - B*j ≤ (j+1 : ℝ) * ratio w I j := by
    simpa only [S,ratio,Nat.cast_add,Nat.cast_one,mul_div_assoc] using S_lower hw hb hj
  have h1 : B*(v+1 : ℝ) ≤ (u+1 : ℝ)*(ratio w I u - 1) := by linarith only [hn,h u hu]
  have h2 : (B+1)*(u+1 : ℝ) ≤ (v+1 : ℝ)*ratio w I v := by linarith only [hn,h v hv]
  have hB : 0 < B := by linarith
  have h3 := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
  have h4 : A*(A+1) ≤ B*(B+1) :=
    mul_le_mul hab (by linarith) (by linarith) hB.le
  have h5 := mul_lt_mul_of_pos_right (hp.trans_le h4)
    (show 0 < (u+1 : ℝ)*(v+1 : ℝ) by positivity)
  linarith only [h3,h5]

/-- A tail of at least two entries makes the core price and the terminal
rank requirement incompatible. Here u,v are one below those in informal-proof.md, Section 5. -/
theorem incompatible {A : ℝ} {B W u v : ℕ}
    (ha : 1 ≤ A) (hab : A ≤ (B : ℝ)) (hB : 2 ≤ B)
    (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ B)
    (hs : J ⊆ I) (hd : 2 ≤ J.card)
    (hlen : u+v+J.card ≤ 2*n+1) (huv : u ≤ v)
    (hv : v ≤ (I \ J).card) (hW : (∑ i ∈ I \ J, w i) = W)
    (hp : (ratio w (I \ J) u - 1) * ratio w (I \ J) v < A*(A+1))
    (hl : ((B : ℝ)^2-1)*F w I (n+1) ≤ total w I (n+1)) : False := by
  have hc := price_bound ha hab (I := I \ J) (w := w)
    (fun i hi => hw i (mem_sdiff.mp hi).1) (fun i hi => hb i (mem_sdiff.mp hi).1)
    (huv.trans hv) hv hp
  rw [hW] at hc
  have hc' : W < B*(u+v+1)+u+1 := by exact_mod_cast hc
  have hlen' : u+v+1+J.card ≤ 2*(n+1) := by omega
  have hz : W + J.card*B + 2 ≤ (2*B+1)*(n+1) := by
    have hu : u+2 ≤ n+1 := by omega
    have hh := Nat.mul_le_mul_left B hlen'
    nlinarith
  let w' : α → ℝ := fun i => if i ∈ J then B else w i
  have hsum : ∑ i ∈ I, w' i = (W : ℝ) + J.card*B := by
    rw [← sum_sdiff hs]
    congr 1
    · rw [← hW]
      exact sum_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
    · rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun i hi => if_pos hi
  have hz' : (∑ i ∈ I, w' i) ≤ (2*(B : ℝ)+1)*↑(n+1 : ℕ)-2 := by
    rw [hsum,le_sub_iff_add_le]
    exact_mod_cast hz
  have hg : 0 ≤ growth w I ((B : ℝ)^2) (n+1) := by
    rw [growth,F_succ (n+1)]
    linarith
  have hg' := raise_tail (v := w') (fun i hi => zero_le_one.trans (hw i hi)) hs
    (fun i hi => by simpa [w',hi] using hb i (hs hi))
    (fun i hi => by simp [w',(mem_sdiff.mp hi).2]) hg
  rw [growth,F_succ (n+1)] at hg'
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hd
  have hw' (i) (hi : i ∈ I) : 1 ≤ w' i := by
    unfold w'
    split
    · exact_mod_cast (show 1 ≤ B by omega)
    · exact hw i hi
  exact active_contradiction hw' (B := B) (by exact_mod_cast hB) (by omega)
    (hs hx) (hs hy) hxy (if_pos hx) (if_pos hy) hz' (by linarith)
end PT.Rank
