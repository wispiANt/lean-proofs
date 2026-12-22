module

-- Adapted from EF.Restricted under Apache-2.0. Local dependencies.
public import Many.Ratios
public import Many.Sampling

@[expose] public section

open EF (suffix mem_suffix suffix_mono card_suffix Right)

/-! U §5. Work in the original order by intersecting each suffix with W.
Adapt the last-label double count of ThreeWise.Frequency to this order. -/
open Finset EMC
namespace ThreeWise.General
variable {n r u k d : ℕ} {E : Family n} {p : Fin n} {W : Finset (Fin n)}
private def shift (i p : Fin n) (X : Finset (Fin n)) :=
  if p ∈ X then X else insert p (X.erase i)

private theorem shift_inj (i p : Fin n) (X : Finset (Fin n)) (hi : i ∈ X) :
    shift p i (shift i p X) = X := by
  by_cases h : p ∈ X
  · simp [shift,h,hi]
  have hne : i ≠ p := by rintro rfl; contradiction
  have he : i ∉ insert p (X.erase i) := by simp [hne]
  simp [shift,h,he,erase_insert (show p ∉ X.erase i by simp [h]),insert_erase hi]

private theorem degree_le (i : Fin n)
    (h : ∀ X ∈ E, i ∈ X → shift i p X ∈ E) : degree E i ≤ degree E p := by
  apply card_le_card_of_injOn (shift i p)
  · intro X hx
    obtain ⟨he,hi⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨h X he hi,?_⟩
    unfold shift
    split <;> simp_all only [mem_insert_self]
  · intro X hx Y hy he
    have e := congrArg (shift p i) he
    rwa [shift_inj i p X (mem_filter.mp hx).2,shift_inj i p Y (mem_filter.mp hy).2] at e

private theorem avg_degree (W : Finset (Fin n))
    (h : ∀ i ∈ W, degree E i ≤ degree E p) :
    ∑ X ∈ E, (X ∩ W).card ≤ W.card * degree E p := by
  have eq : ∑ X ∈ E, (X ∩ W).card = ∑ i ∈ W, degree E i := by
    unfold degree
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun X _ => ?_
    rw [← card_filter]
    congr 1
    ext i
    simp [and_comm]
  rw [eq,← smul_eq_mul,← sum_const]
  exact sum_le_sum h

private theorem shift_count {X : Finset (Fin n)} {i : Fin n} {W : Finset (Fin n)}
    (hi : i ∈ X) (hw : i ∈ W) (hp : p ∈ W) :
    (shift i p X ∩ W).card = (X ∩ W).card := by
  unfold shift
  split
  · rfl
  · next hh =>
    have e : insert p (X.erase i) ∩ W = insert p ((X ∩ W).erase i) := by
      ext
      simp only [mem_insert,mem_erase,mem_inter]
      grind
    rw [e,card_insert_of_notMem (by simp [hh]),card_erase_of_mem (mem_inter.mpr ⟨hi,hw⟩)]
    have := card_pos.mpr (show (X ∩ W).Nonempty from ⟨i,mem_inter.mpr ⟨hi,hw⟩⟩)
    omega

def fits (W : Finset (Fin n)) (d : ℕ) (X : Finset (Fin n)) :=
  ∀ h ≤ n, d*(X ∩ suffix n h).card ≤ (W ∩ suffix n h).card

private def bad (W : Finset (Fin n)) (d : ℕ) (X : Finset (Fin n)) :=
  (range (n+1)).filter fun h => (W ∩ suffix n h).card < d*(X ∩ suffix n h).card

private def window (W : Finset (Fin n)) (d : ℕ) (X : Finset (Fin n)) :=
  (bad W d X).sup id

private theorem window_bad {X : Finset (Fin n)} (h : ¬ fits W d X) :
    window W d X ∈ bad W d X := by
  unfold fits at h
  push Not at h
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨j,hj,hj'⟩ := exists_mem_eq_sup (bad W d X)
    ⟨i,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hi),he⟩⟩ id
  rwa [window,hj']

private theorem stable {X : Finset (Fin n)} {i : Fin n} (hip : i ≤ p) (hn : ¬fits W d X)
    (hi : i ∈ X) (hw : i ∈ suffix n (window W d X)) :
    window W d (shift i p X) = window W d X := by
  have equiv (h : ℕ) (hl : window W d X ≤ h) :
      h ∈ bad W d (shift i p X) ↔ h ∈ bad W d X := by
    have hit := suffix_mono hl hw
    have hp : p ∈ suffix n h := by rw [mem_suffix] at hit ⊢;omega
    simp only [bad,mem_filter,shift_count hi hit hp]
  apply le_antisymm
  · apply Finset.sup_le
    intro h hh
    rcases le_total h (window W d X) with he|he
    · exact he
    exact le_sup (f := id) ((equiv h he).mp hh)
  exact le_sup (f := id) ((equiv _ le_rfl).mpr (window_bad hn))

private theorem restricted_degree (hr : Right E) (hp : p ∈ W) (hmax : ∀ i ∈ W, i ≤ p)
    (hn : ∀ X ∈ layer k W ∩ E, ¬fits W d X) :
    (layer k W ∩ E).card ≤ d*degree (layer k W ∩ E) p := by
  let F := layer k W ∩ E
  let I := F.image (window W d)
  let C := fun l => F.filter fun X => window W d X = l
  have hdegree : degree F p = ∑ l ∈ I, degree (C l) p := by
    unfold degree C
    have e : Set.MapsTo (window W d) (↑(F.filter fun X => p ∈ X) : Set _) I :=
      fun X hx => mem_image_of_mem _ (mem_filter.mp hx).1
    refine (card_eq_sum_card_fiberwise e).trans (sum_congr rfl fun l _ => ?_)
    simp [filter_filter,and_comm]
  change F.card ≤ d*degree F p
  rw [hdegree,mul_sum,card_eq_sum_card_image (window W d) F]
  refine sum_le_sum fun l hl => ?_
  let V := W ∩ suffix n l
  have deg (i) (hi : i ∈ V) : degree (C l) i ≤ degree (C l) p := by
    obtain ⟨hw,hc⟩ := mem_inter.mp hi
    apply degree_le
    intro A ha hia
    obtain ⟨hf,he⟩ := mem_filter.mp ha
    have hst := stable (hmax i hw) (hn A hf) hia (by rw [he];exact hc)
    refine mem_filter.mpr ⟨?_,hst.trans he⟩
    obtain ⟨ha,hE⟩ := mem_inter.mp hf
    obtain ⟨sub,ca⟩ := mem_powersetCard.mp ha
    unfold shift
    split
    · exact mem_inter.mpr ⟨mem_powersetCard.mpr ⟨sub,ca⟩,hE⟩
    · rename_i hno
      have ne : i ≠ p := by rintro rfl;contradiction
      exact mem_inter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hp ((erase_subset _ _).trans sub),
        by rw [card_insert_of_notMem (fun h => hno (mem_erase.mp h).2),card_erase_add_one hia,ca]⟩,
        hr _ hE _ hia _ (lt_of_le_of_ne (hmax i hw) ne) hno⟩
  obtain ⟨X,hx,he⟩ := mem_image.mp hl
  have pos : (C l).Nonempty := ⟨X,mem_filter.mpr ⟨hx,he⟩⟩
  have lt : (C l).card * V.card < d * ∑ A ∈ C l, (A ∩ V).card := by
    rw [← smul_eq_mul,← sum_const,mul_sum]
    refine sum_lt_sum_of_nonempty pos fun A ha => ?_
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    have sub := (mem_powersetCard.mp (mem_inter.mp ha).1).1
    have eq : A ∩ V = A ∩ suffix n l := by rw [show V = W ∩ suffix n l from rfl,← inter_assoc,inter_eq_left.mpr sub]
    rw [eq]
    have hh := (mem_filter.mp (window_bad (hn A ha))).2
    rwa [he] at hh
  have step := lt.trans_le (Nat.mul_le_mul_left d (avg_degree V deg))
  rw [mul_left_comm, mul_comm (C l).card] at step
  exact (lt_of_mul_lt_mul_left step (Nat.zero_le _)).le

theorem density_loss (hr : Right E) (hw : 0 < W.card) (hk : k ≤ W.card)
    (hn : ∀ X ∈ layer k W ∩ E, ¬fits W d X) :
    avg (layer k W) (ind E) * W.card ≤ (d:ℝ)*k := by
  obtain ⟨p,hp,hmax⟩ := exists_max_image W id (card_pos.mp hw)
  have h := restricted_degree hr hp hmax hn
  let L := layer k W
  have le : degree (L ∩ E) p ≤ degree L p := card_le_card fun A ha =>
    mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
  have hh (i) (hi : i ∈ W) : degree L p ≤ degree L i := by
    apply degree_le
    intro A ha hpa
    unfold shift
    split
    · exact ha
    · rename_i hn
      obtain ⟨sub,ca⟩ := mem_powersetCard.mp ha
      exact mem_powersetCard.mpr ⟨insert_subset hi ((erase_subset _ _).trans sub),
        by rw [card_insert_of_notMem (fun h => hn (mem_erase.mp h).2),card_erase_add_one hpa,ca]⟩
  have eq : ∑ i ∈ W, degree L i = L.card * k := by
    unfold degree
    simp_rw [card_filter]
    rw [sum_comm,← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro A ha
    obtain ⟨sub,ca⟩ := mem_powersetCard.mp ha
    rw [← card_filter,show W.filter (fun i => i ∈ A) = A by ext; simp; exact fun h => sub h,ca]
  have step : W.card * degree L p ≤ L.card * k := by
    rw [← eq,← smul_eq_mul,← sum_const]
    exact sum_le_sum hh
  have bound : (L ∩ E).card * W.card ≤ d*k*L.card := by
    calc
      _ ≤ d*degree L p * W.card := Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_left d le))
      _ = d*(W.card*degree L p) := by ac_rfl
      _ ≤ d*(L.card*k) := Nat.mul_le_mul_left d step
      _ = _ := by ac_rfl
  have pos : (0:ℝ) < L.card := by exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr hk)
  have e : L.filter (fun X => X ∈ E) = L ∩ E := by ext; simp
  change avg L (ind E) * W.card ≤ _
  unfold avg ind
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,mul_one,div_mul_eq_mul_div,div_le_iff₀ pos]
  exact_mod_cast bound

variable {G : Fin r → Family n} {K : Fin r → ℕ} {i : Fin r}

theorem no_fit (hr : 4 ≤ r) (hu : EF.UnionBound (∑ j, K j) G)
    (hs : ∀ j, EF.Right (G j)) {H : Finset (Fin n)} (hH : H ∈ G i) (hx : K i < H.card) :
    ∃ j ∈ univ.erase i, ∀ X ∈ layer (K j) (univ \ H) ∩ G j, ¬fits (univ \ H) (r-1) X := by
  by_contra! all
  let J := (univ : Finset (Fin r)).erase i
  let W := univ \ H
  have chooseX (j) : ∃ X ∈ G j, (j = i → X = H) ∧
      (j ∈ J → X.card = K j ∧ fits W (r-1) X) := by
    by_cases he : j = i
    · subst j;exact ⟨H,hH,fun _ => rfl,by simp [J]⟩
    obtain ⟨X,hX,hf⟩ := all j (by simp [he])
    obtain ⟨hl,hg⟩ := mem_inter.mp hX
    exact ⟨X,hg,fun e => (he e).elim,fun _ => ⟨(mem_powersetCard.mp hl).2,hf⟩⟩
  choose X hX he hf using chooseX
  obtain ⟨h,hn,hc⟩ := EF.prefix_of_right hs hu X hX
  let V := suffix n h
  have bound : (∑ j ∈ J, (X j ∩ V).card) ≤ (W ∩ V).card := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < r-1)
    rw [mul_sum]
    have sum := sum_le_sum (s := J) fun j hj => (hf j hj).2 h hn
    simpa only [sum_const,smul_eq_mul,show J.card = r-1 by simp [J]] using sum
  have eq : (H ∩ V).card + (W ∩ V).card = h := by
    have e : W ∩ V = V \ H := by ext; simp [W,mem_sdiff,and_comm]
    rw [e,inter_comm,card_inter_add_card_sdiff]
    exact card_suffix hn
  have hle : (∑ j, (X j ∩ V).card) ≤ h := by
    rw [← add_sum_erase _ _ (mem_univ i),he i rfl,← eq]
    exact Nat.add_le_add_left bound _
  have total : (∑ j, (X j).card) ≤ ∑ j, K j := by
    have sum : (∑ j, (X j \ V).card) + ∑ j, (X j ∩ V).card = ∑ j, (X j).card := by
      rw [← sum_add_distrib]
      simp_rw [card_sdiff_add_card_inter]
    rw [← sum,add_comm]
    exact (Nat.add_le_add_right hle _).trans hc
  rw [← add_sum_erase _ (fun j => (X j).card) (mem_univ i),he i rfl,
    ← add_sum_erase _ K (mem_univ i)] at total
  have e : (∑ j ∈ J, (X j).card) = ∑ j ∈ J, K j := sum_congr rfl fun j hj => (hf j hj).1
  rw [e] at total
  exact hx.not_ge (Nat.le_of_add_le_add_right total)
end ThreeWise.General
