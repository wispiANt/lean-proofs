module

public import ThreeWise.Rank

@[expose] public section

open Finset EMC
namespace ThreeWise
variable {n d k l : ℕ} {E : Family n} {p : Fin n}

def degree (E : Family n) (i : Fin n) := (E.filter (fun X => i ∈ X)).card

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

private theorem shift_mem (hr : Right E) (hp : ∀ i, i ≤ p) (i : Fin n)
    (X : Finset (Fin n)) (hx : X ∈ E) (hi : i ∈ X) : shift i p X ∈ E := by
  unfold shift
  split
  · exact hx
  · next hh =>
    exact hr X hx i hi p (lt_of_le_of_ne (hp i) (by rintro rfl; contradiction)) hh

theorem total_degree (hr : Right E) (hp : ∀ i, i ≤ p) :
    ∑ X ∈ E, X.card ≤ n * degree E p := by
  simpa using avg_degree univ (fun i _ => degree_le i (shift_mem hr hp i))

theorem light_of_degree (hr : Right E) (hp : ∀ i, i ≤ p)
    (h : 1000*degree E p < 191*E.card) : Light E := by
  have hh : (∑ X ∈ E, (X.card:ℝ)) ≤ (n:ℝ)*degree E p := by
    exact_mod_cast total_degree hr hp
  have h1 : 1000*(degree E p:ℝ) < 191*E.card := by exact_mod_cast h
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt p.isLt
  unfold Light
  linarith only [hh,mul_lt_mul_of_pos_left h1 hn]

private def window (d : ℕ) (X : Finset (Fin n)) :=
  ((range (n+1)).filter fun l => l ≤ (X ∩ suffix n (d*l)).card).sup id

private theorem window_spec (d : ℕ) (X : Finset (Fin n)) :
    window d X ≤ (X ∩ suffix n (d*window d X)).card := by
  unfold window
  obtain ⟨l,h,e⟩ := exists_mem_eq_sup
    ((range (n+1)).filter fun l => l ≤ (X ∩ suffix n (d*l)).card) ⟨0,by simp⟩ id
  rw [e]
  exact (mem_filter.mp h).2

private theorem le_window {X : Finset (Fin n)} (h : l ≤ (X ∩ suffix n (d*l)).card) :
    l ≤ window d X :=
  le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_iff.mpr (h.trans (card_finset_fin_le _))),h⟩)

private theorem window_pos {X : Finset (Fin n)} (h : ¬Sparse d X) : 0 < window d X := by
  unfold Sparse at h
  push Not at h
  obtain ⟨i,hp,_,he⟩ := h
  have h0 : 0 < (X ∩ suffix n i).card := Nat.pos_of_ne_zero (by
    intro e
    rw [e,mul_zero] at he
    omega)
  exact h0.trans_le (le_window (card_le_card (inter_subset_inter
    (Subset.refl _) (suffix_mono he))))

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

private theorem stable (hp : ∀ i, i ≤ p) {X : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ X) (hw : i ∈ suffix n (d*window d X)) : window d (shift i p X) = window d X := by
  have eq (l : ℕ) (hl : window d X ≤ l) :
      (shift i p X ∩ suffix n (d*l)).card = (X ∩ suffix n (d*l)).card := by
    have hit := suffix_mono (Nat.mul_le_mul_left d hl) hw
    refine shift_count hi hit ?_
    rw [mem_suffix] at hit ⊢
    have := hp i
    omega
  have hle : window d X ≤ window d (shift i p X) := by
    apply le_window
    rw [eq _ le_rfl]
    exact window_spec _ _
  apply le_antisymm _ hle
  apply le_window
  rw [← eq _ hle]
  exact window_spec _ _

theorem nonsparse_degree (hr : Right E) (hp : ∀ i, i ≤ p)
    (hs : ∀ X ∈ E, ¬Sparse d X) : E.card ≤ d*degree E p := by
  let I := E.image (window d)
  let C := fun l => E.filter fun X => window d X = l
  have hdegree : degree E p = ∑ l ∈ I, degree (C l) p := by
    unfold degree C
    have e : Set.MapsTo (window d) (↑(E.filter fun X => p ∈ X) : Set _) I :=
      fun X hx => mem_image_of_mem _ (mem_filter.mp hx).1
    refine (card_eq_sum_card_fiberwise e).trans (sum_congr rfl fun l _ => ?_)
    simp [filter_filter,and_comm]
  rw [hdegree,mul_sum,card_eq_sum_card_image (window d) E]
  refine sum_le_sum fun l hl => ?_
  obtain ⟨X,hx,hxl⟩ := mem_image.mp hl
  have h0 := window_pos (hs X hx)
  rw [hxl] at h0
  let W := suffix n (d*l)
  have le : (C l).card*l ≤ ∑ X ∈ C l, (X ∩ W).card := by
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun A ha => ?_
    have eq := (mem_filter.mp ha).2
    unfold W
    rw [← eq]
    exact window_spec _ _
  have hW : W.card ≤ d*l := by
    by_cases h : d*l ≤ n
    · exact (card_suffix h).le
    exact (card_finset_fin_le _).trans (by omega)
  have hh := avg_degree (E := C l) (p := p) W (by
    intro i hi
    refine degree_le i fun A ha hia => ?_
    obtain ⟨he,e⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨shift_mem hr hp i A he hia,(stable (d := d) hp hia
      (by rw [e]; exact hi)).trans e⟩)
  apply le_of_mul_le_mul_right _ h0
  exact (le.trans hh).trans ((Nat.mul_le_mul_right _ hW).trans_eq (by ring))

theorem rank_right (hr : Right E) (P : ℕ → Prop) [DecidablePred P] :
    Right (E.filter fun X => P X.card) := by
  intro X hx i hi j hij hj
  obtain ⟨he,h⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hr X he i hi j hij hj,?_⟩
  have eq : (insert j (X.erase i)).card = X.card := by
    rw [card_insert_of_notMem (by simp [hj]),card_erase_of_mem hi]
    have := card_pos.mpr ⟨i,hi⟩
    omega
  rwa [eq]

theorem layer_right (hr : Right E) (i : ℕ) : Right (layer i univ ∩ E) := by
  rw [show layer i univ ∩ E = E.filter (fun X => X.card = i) by ext; simp [layer,and_comm]]
  exact rank_right hr (· = i)

theorem degree_layers (E : Family n) (p : Fin n) (hk : n ≤ k) :
    degree E p = ∑ i ∈ range (k+1), degree (layer i univ ∩ E) p := by
  unfold degree
  rw [size_layers _ hk]
  refine sum_congr rfl fun i _ => ?_
  unfold count
  congr 1
  ext
  simp [and_assoc]

def Rare (E : Family n) (p : Fin n) : Prop := 1000*degree E p < 191*E.card

def Cap (E : Family n) (d k : ℕ) : Prop := ∀ X ∈ E, Sparse d X → X.card ≤ k

noncomputable def z (n k : ℕ) : ℝ := moment n k 1 / ((n:ℝ)*S n k)
noncomputable def W (d : ℕ) (x : ℝ) := (1-d*x)/(1-d*(191/1000:ℝ))

theorem shadow (hr : Right E) (hp : ∀ i, i ≤ p) (hl : Rare E p)
    (hc : Cap E d k) (hd : d ≤ 4) (hk : d*k < n) :
    relative E k ≤ W d (z n k) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hS : 0 < (S n k:ℝ) := by exact_mod_cast S_positive _ _
  have hD : (d:ℝ) ≤ 4 := by exact_mod_cast hd
  have h1 (i : ℕ) (hi : i ≤ k) :
      (n:ℝ)*(count E i - (d:ℝ)*degree (layer i univ ∩ E) p) ≤
        bin n i * (n-(d:ℝ)*i) := by
    have h := total_degree (layer_right hr i) hp
    rw [sum_const_nat (m := i) (fun X hx => (mem_powersetCard.mp (mem_inter.mp hx).1).2)] at h
    have h0 : (count E i:ℝ)*i ≤ (n:ℝ)*degree (layer i univ ∩ E) p := by
      exact_mod_cast h
    have h2 : 0 ≤ (n:ℝ)-d*i := sub_nonneg.mpr
      (by exact_mod_cast (Nat.mul_le_mul_left d hi).trans hk.le)
    linarith only [mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_right (count_le E i) h2]
  have h2 (i : ℕ) (hi : k < i) :
      (count E i:ℝ) - d*degree (layer i univ ∩ E) p ≤ 0 := by
    apply sub_nonpos.mpr
    have he := nonsparse_degree (d := d) (layer_right hr i) hp (by
      intro X hx hs
      obtain ⟨h,hx⟩ := mem_inter.mp hx
      have := hc X hx hs
      rw [(mem_powersetCard.mp h).2] at this
      omega)
    exact_mod_cast he
  have hh : (n:ℝ)*(E.card-d*(degree E p:ℝ)) ≤ n*(S n k:ℝ)-d*moment n k 1 := by
    rw [size_layers E (show n ≤ k+n by omega),degree_layers E p (show n ≤ k+n by omega),
      Nat.cast_sum,Nat.cast_sum,mul_sum,← sum_sub_distrib,mul_sum,
      show range (k+n+1) = range (k+1+n) by rw [show k+n+1 = k+1+n by omega],
      sum_range_add]
    refine add_le_of_le_of_nonpos ?_ (sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos hn.le (h2 _ (by omega)))
    unfold S moment
    rw [Nat.cast_sum,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun i hi => (h1 i (by rw [mem_range] at hi; omega)).trans_eq ?_
    unfold bin
    ring
  have hh' : (degree E p:ℝ) ≤ 191/1000*E.card := by
    have : 1000*(degree E p:ℝ) < 191*E.card := by exact_mod_cast hl
    linarith
  have hpos : 0 < 1-d*(191/1000:ℝ) := by linarith
  unfold relative W z
  field_simp
  rw [le_div_iff₀ (by linarith)]
  linarith only [hh,mul_le_mul_of_nonneg_left hh'
    (mul_nonneg hn.le (Nat.cast_nonneg (α := ℝ) d))]

end ThreeWise
