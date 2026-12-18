module
public import EK.Packing
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

/-! A cardinality proof of exponential separation in a product of blocks.
On splitting one block, two opposite cross terms each cost at most 6/5.
Their product is at most the product of the diagonal bounds. Averaging
the two orders therefore costs only (6/5 + 5/6)/2 = 61/60. -/

open Finset
namespace EK
namespace Separation

theorem pair {x y M : ℕ} (hx : 5*x ≤ 6*M) (hy : 5*y ≤ 6*M)
    (hp : x*y ≤ M*M) : 30*(x+y) ≤ 61*M := by
  by_cases hz : M = 0
  · omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hx
  have h := Nat.mul_le_mul_left a hy
  have h₁ : 30*(M*y) = 25*(x*y) + a*(5*y) := by
    calc
      _ = (6*M)*(5*y) := (Nat.mul_mul_mul_comm 6 5 M y)
      _ = _ := by rw [ha,Nat.add_mul,Nat.mul_mul_mul_comm 5 x 5 y]
  have h₂ : 36*(M*M) = 30*(M*x) + a*(6*M) := by
    calc
      _ = (6*M)*(6*M) := (Nat.mul_mul_mul_comm 6 6 M M)
      _ = _ := by
                  conv => lhs; lhs; rw [ha]
                  rw [Nat.add_mul,Nat.mul_mul_mul_comm 5 x 6 M,Nat.mul_comm x M]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  rw [Nat.mul_left_comm M 30,Nat.mul_add,Nat.mul_left_comm M 61]
  omega

variable {V : Type*} [DecidableEq V] {r : ℕ}

def part (A : Finset (Finset V)) (W x : Finset V) :=
  (A.filter fun X => X ∩ W = x).image fun X => X \ W

theorem part_mem {A : Finset (Finset V)} {W x Z : Finset V}
    (h : Z ∈ part A W x) : ∃ X ∈ A, X ∩ W = x ∧ X \ W = Z := by
  obtain ⟨X,hX,rfl⟩ := mem_image.mp h
  exact ⟨X,(mem_filter.mp hX).1,(mem_filter.mp hX).2,rfl⟩

theorem part_sub {A : Finset (Finset V)} {W x U : Finset V} (ha : A ⊆ U.powerset) :
    part A W x ⊆ (U \ W).powerset := by
  intro Z hz
  obtain ⟨X,hX,_,rfl⟩ := part_mem hz
  exact mem_powerset.mpr fun _ h => mem_sdiff.mpr
    ⟨mem_powerset.mp (ha hX) (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩

theorem parts (A : Finset (Finset V)) (W : Finset V) :
    ∑ x ∈ W.powerset, (part A W x).card = A.card := by
  have ht : ∀ X ∈ A, X ∩ W ∈ W.powerset :=
    fun _ _ => mem_powerset.mpr inter_subset_right
  have h := sum_fiberwise_of_maps_to (g := fun X => X ∩ W) ht (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro x _
  apply card_image_of_injOn
  intro X hx Y hy e
  have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  ext i
  have a := Finset.ext_iff.mp he i
  have b := Finset.ext_iff.mp (show X \ W = Y \ W from e) i
  simp only [mem_inter,mem_sdiff] at a b
  tauto

theorem average {ι : Type*} (s : Finset ι) (a b : ι → ℕ) (L M : ℕ)
    (diag : ∀ i ∈ s, L * (a i * b i) ≤ M)
    (cross : ∀ i ∈ s, ∀ j ∈ s, 5 * (L * (a i * b j)) ≤ 6*M) :
    60 * (L * ((∑ i ∈ s, a i) * ∑ j ∈ s, b j)) ≤ 61 * M * (s.card * s.card) := by
  have h : ∑ i ∈ s, ∑ j ∈ s, 30 * (L * (a i * b j) + L * (a j * b i)) ≤
      ∑ _i ∈ s, ∑ _j ∈ s, 61 * M := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => pair
      (cross i hi j hj) (cross j hj i hi) ?_
    calc
      _ = (L * (a i * b i)) * (L * (a j * b j)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (diag i hi) (diag j hj)
  simp only [← mul_sum,sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  rw [show 61 * (s.card * (s.card * M)) = 61*M*(s.card*s.card) by ac_rfl] at h
  omega

variable [Fintype V]

def gap (P : Blocks V r) (s : Finset (Fin r)) (X Y : Finset V) :=
  (s.filter fun i => count P X i ≠ count P Y i).card

theorem gap_step (P : Blocks V r) {s : Finset (Fin r)} {i : Fin r} (hi : i ∉ s)
    (X Y : Finset V) :
    gap P (insert i s) X Y = gap P s (X \ P.B i) (Y \ P.B i) +
      if count P X i = count P Y i then 0 else 1 := by
  have he (T : Finset V) (k : Fin r) (hk : k ∈ s) :
      count P (T \ P.B i) k = count P T k := by
    unfold count
    congr 1
    ext x
    have ha : x ∈ P.B k → x ∉ P.B i := fun hx =>
      disjoint_left.mp (P.sep (show k ≠ i from fun e => hi (e ▸ hk))) hx
    simp only [mem_inter,mem_sdiff]
    tauto
  unfold gap
  rw [filter_insert,filter_congr (s := s) (p := fun k => count P (X \ P.B i) k ≠
    count P (Y \ P.B i) k) (q := fun k => count P X k ≠ count P Y k)
    (fun k hk => by rw [he X k hk,he Y k hk])]
  by_cases h : count P X i = count P Y i
  · simp [h]
  · simp [h,card_insert_of_notMem (show i ∉ s.filter (fun k => count P X k ≠ count P Y k)
      from fun hm => hi (mem_filter.mp hm).1)]

theorem separated (P : Blocks V r) (s : Finset (Fin r)) (U : Finset V)
    (hs : ∀ i ∈ s, P.B i ⊆ U) (A B : Finset (Finset V)) (ha : A ⊆ U.powerset)
    (hb : B ⊆ U.powerset) (d : ℕ) (hd : ∀ X ∈ A, ∀ Y ∈ B, d ≤ gap P s X Y) :
    6^d * 60^s.card * (A.card * B.card) ≤
      5^d * 61^s.card * (U.powerset.card * U.powerset.card) := by
  induction s using Finset.induction_on generalizing U A B d with
  | empty =>
    cases d with
    | zero => simpa using Nat.mul_le_mul (card_le_card ha) (card_le_card hb)
    | succ k =>
      by_cases he : A.Nonempty
      · obtain ⟨X,hx⟩ := he
        have h : B = ∅ := eq_empty_iff_forall_notMem.mpr fun Y hy => by
          simpa [gap] using hd X hx Y hy
        simp [h]
      · simp [not_nonempty_iff_eq_empty.mp he]
  | @insert i s hi ih =>
    let W := P.B i
    have hw : W ⊆ U := hs i (mem_insert_self _ _)
    have htail : ∀ k ∈ s, P.B k ⊆ U \ W := by
      intro k hk x hx
      exact mem_sdiff.mpr ⟨hs k (mem_insert_of_mem hk) hx,
        disjoint_left.mp (P.sep (show k ≠ i from fun e => hi (e ▸ hk))) hx⟩
    let a := fun x => (part A W x).card
    let b := fun x => (part B W x).card
    let L := 6^d * 60^s.card
    let N := (U \ W).powerset.card
    let M := 5^d * 61^s.card * (N*N)
    have diag (x : Finset V) (_ : x ∈ W.powerset) : L * (a x * b x) ≤ M := by
      apply ih _ htail _ _ (part_sub ha) (part_sub hb) d
      intro Z hz T ht
      obtain ⟨X,hx,h₁,rfl⟩ := part_mem hz
      obtain ⟨Y,hy,h₂,rfl⟩ := part_mem ht
      have he : count P X i = count P Y i := congrArg Finset.card (h₁.trans h₂.symm)
      have hh := hd X hx Y hy
      rw [gap_step P hi,if_pos he,Nat.add_zero] at hh
      exact hh
    have cross (x : Finset V) (_ : x ∈ W.powerset) (y : Finset V) (_ : y ∈ W.powerset) :
        5 * (L * (a x * b y)) ≤ 6 * M := by
      have h := ih _ htail (part A W x) (part B W y) (part_sub ha) (part_sub hb) (d-1)
        (by
          intro Z hz T ht
          obtain ⟨X,hx,_,rfl⟩ := part_mem hz
          obtain ⟨Y,hy,_,rfl⟩ := part_mem ht
          have hh := hd X hx Y hy
          rw [gap_step P hi] at hh
          unfold W
          split at hh <;> omega)
      change 6^(d-1)*60^s.card*(a x*b y) ≤ 5^(d-1)*61^s.card*(N*N) at h
      unfold L M
      cases d with
      | zero => simpa using Nat.mul_le_mul (show 5 ≤ 6 by decide) h
      | succ k =>
        simp only [Nat.succ_sub_one] at h
        rw [pow_succ,pow_succ]
        calc
          _ = 30 * (6^k * 60^s.card * (a x*b y)) := by
            change _ = (5*6) * _
            ac_rfl
          _ ≤ 30 * (5^k * 61^s.card * (N*N)) := Nat.mul_le_mul_left _ h
          _ = _ := by
            change (6*5) * _ = _
            ac_rfl
    have h := average W.powerset a b L M diag cross
    have he : U.powerset.card = N * W.powerset.card := by
      unfold N
      rw [card_powerset,card_powerset,card_powerset,← pow_add,card_sdiff_add_card_eq_card hw]
    unfold a b L M at h
    rw [parts,parts] at h
    rw [card_insert_of_notMem hi,pow_succ 60,pow_succ 61,he]
    exact le_trans (le_of_eq (by ac_rfl : _ = 60*(6^d*60^s.card*(A.card*B.card)))) (h.trans (le_of_eq (by ac_rfl)))

theorem rate (k m : ℕ) (hm : m ≤ 110*k) :
    2^k * (5^(15*k) * 61^m) ≤ 6^(15*k) * 60^m := by
  have h := Nat.pow_le_pow_left (show 2*(5^15*61^110) ≤ 6^15*60^110 by decide) k
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul] at h
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hm
  rw [hl,pow_add 61,pow_add 60] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 60^l from Nat.pow_pos (by decide))
  calc
    _ ≤ 2^k * (5^(15*k) * 61^m) * 61^l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2^k * (5^(15*k) * (61^m * 61^l)) := by ac_rfl
    _ ≤ _ := h.trans (le_of_eq (by ac_rfl))

end Separation

open Separation in
theorem concentration1000 : ∀ r ≥ 1000, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (P : Blocks V r) (j : Fin r) (A B : Finset (Finset V)),
    A ⊆ slice P j → B ⊆ slice P j → (slice P j).card ≤ 2 * B.card →
    (∀ X ∈ A, ∀ Y ∈ B, r ≤ 6 * (univ.filter fun i => count P X i ≠ count P Y i).card) →
    2^(r/1000) * A.card ≤ (slice P j).card := by
  intro r hr V _ _ P j A B ha hb hbig hfar
  let s := (univ : Finset (Fin r)).erase j
  let k := r/100
  let U := (univ : Finset V) \ P.B j
  have hs : ∀ i ∈ s, P.B i ⊆ U := by
    intro i hi x hx
    exact mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (P.sep (mem_erase.mp hi).1) hx⟩
  have hd : ∀ X ∈ A, ∀ Y ∈ B, 15*k ≤ gap P s X Y := by
    intro X hx Y hy
    have h : r ≤ 6 * gap P (insert j s) X Y := by
      simpa [s,gap] using hfar X hx Y hy
    have hh : gap P (insert j s) X Y ≤ gap P s X Y + 1 := by
      unfold gap
      rw [filter_insert]
      split
      · exact card_insert_le _ _
      · omega
    unfold k
    omega
  have hm : s.card ≤ 110*k := by
    have he : s.card ≤ r := by simpa using card_le_univ s
    unfold k
    omega
  have h := separated P s U hs A B ha hb (15*k) hd
  have hn : 0 < (slice P j).card := card_pos.mpr ⟨∅,mem_slice.mpr (by simp)⟩
  have hc : 2^k * (A.card * B.card) ≤ (slice P j).card * (slice P j).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 5^(15*k) * 61^s.card from
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    rw [← Nat.mul_assoc,Nat.mul_comm _ (2^k)]
    exact (Nat.mul_le_mul_right _ (rate k s.card hm)).trans h
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ ≤ 2^(r/1000) * A.card * (2 * B.card) := Nat.mul_le_mul_left _ hbig
    _ = 2^(r/1000+1) * (A.card * B.card) := by rw [pow_succ]; ac_rfl
    _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show r/1000+1 ≤ k by unfold k; omega))).trans hc

theorem concentration : ∃ C R : ℕ, 1 ≤ C ∧ ∀ r ≥ R, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (P : Blocks V r) (j : Fin r) (A B : Finset (Finset V)),
    A ⊆ slice P j → B ⊆ slice P j → (slice P j).card ≤ 2 * B.card →
    (∀ X ∈ A, ∀ Y ∈ B, r ≤ 6 * (univ.filter fun i => count P X i ≠ count P Y i).card) →
    2^(r/C) * A.card ≤ (slice P j).card :=
  ⟨1000,1000,by decide,concentration1000⟩

end EK
