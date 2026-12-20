module
public import Multipartite.SampleBuckets
@[expose] public section
namespace Gap.Outer
open Finset Real Law
open scoped Classical
noncomputable section
variable {P F I : Type} [Fintype P] [Fintype F] [Field F]
abbrev Point (P F : Type) := P × F × F

def col (z : Point P F) := (z.1,z.2.1)
def intercept (d : P → F) (z : Point P F) := z.2.2 - d z.1 * z.2.1

def word (S : Finset P) (d f : P → F) : Finset (Point P F) :=
  univ.filter fun z => z.1 ∈ S ∧ intercept d z = f z.1

@[simp] theorem mem_word {S : Finset P} {d f : P → F} {z : Point P F} :
    z ∈ word S d f ↔ z.1 ∈ S ∧ intercept d z = f z.1 := by simp [word]

theorem col_inj (S : Finset P) (d f : P → F) : Set.InjOn (col (P := P) (F := F)) ↑(word S d f) := by
  rintro ⟨i,x,y⟩ ha ⟨j,u,v⟩ hb he
  simp only [col,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  simp only [mem_coe,mem_word,intercept] at ha hb
  simp
  exact sub_left_inj.mp (ha.2.trans hb.2.symm)

theorem size (S : Finset P) (d f : P → F) :
    (word S d f).card = S.card * Fintype.card F := by
  have he : (word S d f).image col = S ×ˢ (univ : Finset F) := by
    ext ⟨i,x⟩
    simp only [mem_image,mem_product,mem_univ,and_true]
    constructor
    · rintro ⟨z,hz,h⟩
      rw [← show z.1 = i from congrArg Prod.fst h]
      exact (mem_word.mp hz).1
    · intro hi
      exact ⟨(i,x,f i+d i*x),mem_word.mpr ⟨hi,add_sub_cancel_right _ _⟩,rfl⟩
  rw [← card_image_of_injOn (col_inj S d f), he,card_product,card_univ]

theorem overlap (S T : Finset P) (d e f g : P → F) :
    S.card + T.card ≤ Fintype.card P + (univ.filter fun i => d i = e i).card +
      (word S d f ∩ word T e g).card := by
  let U := word S d f ∩ word T e g
  have hs : S ∩ T ⊆ (univ.filter fun i => d i = e i) ∪ U.image Prod.fst := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_inter.mp hi
    by_cases h : d i = e i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hn := sub_ne_zero.mpr h
    let x := (g i - f i)/(d i - e i)
    refine mem_union_right _ (mem_image.mpr ⟨(i,x,f i + d i*x),mem_inter.mpr
      ⟨mem_word.mpr ⟨ha,add_sub_cancel_right _ _⟩,mem_word.mpr ⟨hb,?_⟩⟩,rfl⟩)
    simp only [intercept,x]
    field_simp
    ring
  have hc := (card_le_card hs).trans (card_union_le _ _)
  have hj := card_image_le (f := Prod.fst) (s := U)
  have hk := card_union_add_card_inter S T
  have hl := card_le_univ (S ∪ T)
  unfold U at *
  omega

def test (S : Finset P) (y : F) := word S (fun _ => 0) (fun _ => y)

@[simp] theorem mem_test {S : Finset P} {y : F} {z : Point P F} :
    z ∈ test S y ↔ z.1 ∈ S ∧ z.2.2 = y := by simp [test,intercept]

theorem test_disjoint (S : Finset P) {y v : F} (hy : y ≠ v) :
    Disjoint (test S y) (test S v) := by
  apply disjoint_left.mpr
  intro z h k
  exact hy ((mem_test.mp h).2.symm.trans (mem_test.mp k).2)

theorem test_overlap (S T : Finset P) (d f : P → F) (y : F) (hd : ∀ i, d i ≠ 0) :
    S.card + T.card ≤ Fintype.card P + (word S d f ∩ test T y).card := by
  simpa [test,hd] using overlap S T d (fun _ => 0) f (fun _ => y)


def fiber (B : Finset (Point P F)) (i : P) := B.filter fun z => z.1 = i
def free (B : Finset (Point P F)) (d : P → F) (i : P) :=
  univ \ (fiber B i).image (intercept d)

theorem free_count (B : Finset (Point P F)) (S : Finset P) (d f : P → F) (i : P) :
    Fintype.card F ≤ (free B d i).card + (fiber (B \ word S d f) i).card + 1 := by
  have hs : (fiber B i).image (intercept d) ⊆
      insert (f i) ((fiber (B \ word S d f) i).image (intercept d)) := by
    intro a h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hz,hi⟩ := mem_filter.mp hz
    by_cases hw : z ∈ word S d f
    · exact mem_insert.mpr (.inl ((mem_word.mp hw).2.trans (congrArg f hi)))
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨z,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hz,hw⟩,hi⟩,rfl⟩))
  have hc := (card_le_card hs).trans (card_insert_le _ _)
  have he := card_sdiff_add_card_inter (univ : Finset F) ((fiber B i).image (intercept d))
  rw [univ_inter,card_univ] at he
  have hj := card_image_le (s := fiber (B \ word S d f) i) (f := intercept d)
  unfold free
  omega

omit [Fintype F] [Field F] in
theorem fiber_sum (B : Finset (Point P F)) :
    ∑ i, (fiber B i).card = B.card := by
  exact (card_eq_sum_card_fiberwise (f := Prod.fst) (s := B)
    (t := univ) (fun _ _ => mem_univ _)).symm

theorem good_support (B : Finset (Point P F)) (S : Finset P) (d f : P → F)
    {e : ℝ} (he : 0 < e) (he' : e < 1/2) (hq : 1 ≤ e*Fintype.card F)
    (hn : (2-e)*S.card < (Fintype.card P : ℝ)+1)

    (hb : (B.card : ℝ) ≤ (2-4*e)*S.card*Fintype.card F)
    (hw : ((word S d f \ B).card : ℝ) ≤ e*S.card*Fintype.card F) :
    ∃ T : Finset P, T.card = S.card ∧ ∀ i ∈ T, e*Fintype.card F ≤ (free B d i).card := by
  let Q := (Fintype.card F : ℝ)
  let G := univ.filter fun i => e*Q ≤ (free B d i).card
  let D := univ \ G
  let R := B \ word S d f
  have hR : (R.card : ℝ) ≤ (1-3*e)*S.card*Q := by
    have h₁ := card_sdiff_add_card_inter (word S d f) B
    rw [inter_comm, size] at h₁
    have h₂ := card_sdiff_add_card_inter B (word S d f)
    have heq : R.card + S.card * Fintype.card F = B.card + (word S d f \ B).card := by
      unfold R; omega
    have heq' : (R.card : ℝ) + S.card * Q = B.card + ((word S d f \ B).card : ℝ) := by
      unfold Q; exact_mod_cast heq
    unfold Q at *
    linarith
  have hl : D.card * ((1-2*e)*Q) ≤ (R.card : ℝ) := by
    have hu : (∑ _i ∈ D, (1-2*e)*Q) ≤ ∑ i ∈ D, ((fiber R i).card : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have hlt : ((free B d i).card : ℝ) < e*Q :=
        lt_of_not_ge fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
      have hc : Q ≤ ((free B d i).card : ℝ) + (fiber R i).card + 1 := by
        unfold R Q; exact_mod_cast free_count B S d f i
      change 1 ≤ e*Q at hq
      linarith
    have hv := hu.trans (sum_le_sum_of_subset_of_nonneg (subset_univ D)
      (fun _ _ _ => by positivity))
    simpa only [sum_const,nsmul_eq_mul,← Nat.cast_sum,fiber_sum] using hv
  have hg : S.card ≤ G.card := by
    by_contra! h
    have hd : Fintype.card P + 1 ≤ D.card + S.card := by
      have h₁ := card_sdiff_add_card_inter (univ : Finset P) G
      rw [univ_inter,card_univ] at h₁
      unfold D; omega
    have hd' : (Fintype.card P : ℝ) + 1 ≤ (D.card : ℝ) + S.card := by exact_mod_cast hd
    have hx : (1-e)*S.card < (D.card : ℝ) := by linarith
    have hq' : 0 < Q := by unfold Q; positivity
    have ht := mul_lt_mul_of_pos_right hx (mul_pos (by linarith : 0 < 1-2*e) hq')
    have hz : 0 ≤ e^2*S.card*Q := by positivity
    linarith
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hg
  exact ⟨T,hc,fun i hi => (mem_filter.mp (ht hi)).2⟩

def trials (P F : Type) [Fintype P] [Fintype F] [Nonempty F] : Law (P → F) :=
  independent (β := fun _ : P => F) (fun _ => uniform F)

theorem avoid_bound (B : Finset (Point P F)) (d : P → F) (T : Finset P)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1)
    (h : ∀ i ∈ T, e*Fintype.card F ≤ (free B d i).card) :
    e^(Fintype.card P) ≤ (trials P F).prob (fun f => Disjoint B (word T d f)) := by
  let A (i : P) (a : F) := i ∈ T → a ∈ free B d i
  have ha (i : P) : e ≤ (uniform F).prob (A i) := by
    by_cases hi : i ∈ T
    · have hx : e ≤ ((free B d i).card : ℝ) / Fintype.card F :=
        (le_div_iff₀ (by positivity)).mpr (h i hi)
      rw [← uniform_mem] at hx
      simpa [A,hi] using hx
    · simpa [prob,A,hi,(uniform F).total] using he'
  refine le_trans ?_ (prob_mono _ (P := fun f => ∀ i, A i (f i)) ?_)
  · unfold trials
    rw [prob_all _ A]
    simpa using prod_le_prod₀ (s := univ) (fun _ _ => he.le) (fun i _ => ha i)
  · intro f hf
    refine disjoint_left.mpr fun z hz hw => ?_
    obtain ⟨hi,heq⟩ := mem_word.mp hw
    exact (mem_sdiff.mp (hf _ hi)).2 (mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩,heq⟩)

theorem rare_bound (S T : Finset P) (d : P → F) (hd : ∀ i, d i ≠ 0)
    (y : F) (H : Finset (Point P F)) (hh : H ⊆ test T y)
    (x t : ℝ) (ht : 0 ≤ t) :
    (trials P F).prob (fun f => x ≤ ((word S d f ∩ H).card : ℝ)) ≤
      exp ((H.card : ℝ) / Fintype.card F * (exp t - 1) - t*x) := by
  let C (i : P) := (fiber H i).image (intercept d)
  let A (i : P) (a : F) := a ∈ C i
  have hm : mean (β := fun _ : P => F) (fun _ => uniform F) A ≤
      (H.card : ℝ) / Fintype.card F := by
    have hi (i : P) : (uniform F).prob (A i) ≤ ((fiber H i).card : ℝ) / Fintype.card F := by
      unfold A
      rw [uniform_mem]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr card_image_le) (by positivity)
    simpa only [mean, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, fiber_sum] using
      sum_le_sum (s := univ) (fun i _ => hi i)
  have hhits (f : P → F) : ((word S d f ∩ H).card : ℝ) ≤
      hits (β := fun _ : P => F) A f := by
    have hinj : Set.InjOn (Prod.fst : Point P F → P) ↑(word S d f ∩ H) := by
      rintro ⟨i,u,w⟩ ha ⟨j,v,z⟩ hb hij
      change i = j at hij
      subst j
      obtain ⟨ha,ha'⟩ := mem_inter.mp ha
      obtain ⟨hb,hb'⟩ := mem_inter.mp hb
      have hw : w = y := (mem_test.mp (hh ha')).2
      have hz : z = y := (mem_test.mp (hh hb')).2
      subst w z
      simp only [mem_word,intercept] at ha hb
      have hu := mul_left_cancel₀ (hd i) (sub_right_inj.mp (ha.2.trans hb.2.symm))
      rw [hu]
    let U := (word S d f ∩ H).image Prod.fst
    have hsum : (∑ _i ∈ U, (1:ℝ)) = ((word S d f ∩ H).card : ℝ) := by
      simp [U,card_image_of_injOn hinj]
    rw [← hsum,hits]
    let g (i : P) := @ite ℝ (A i (f i)) (Classical.propDecidable _) 1 0
    refine le_trans (sum_le_sum (g := g) ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun _ _ _ => by unfold g; split <;> simp))
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨hw,hz⟩ := mem_inter.mp hz
    have ha : A z.1 (f z.1) :=
      mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩,(mem_word.mp hw).2⟩
    simp [g,ha]
  exact (prob_mono _ (fun f h => le_trans h (hhits f))).trans
    ((chernoff _ A x ht).trans (exp_le_exp.mpr (sub_le_sub
      (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (one_le_exp ht))) le_rfl)))

abbrev Supports (P : Type) [Fintype P] (m : ℕ) := ↥((univ : Finset P).powersetCard m)
abbrev Index (I P : Type) [Fintype P] (m N : ℕ) := (I × Supports P m) × Fin N

variable [Fintype I]
def ordinary {m N : ℕ} (d : I → P → F)
    (f : Index I P m N → P → F) (i : Index I P m N) :=
  word i.1.2.val (d i.1.1) (f i)

omit [Fintype I] in
theorem ordinary_size {m N : ℕ} (d : I → P → F)
    (f : Index I P m N → P → F) (i : Index I P m N) :
    (ordinary d f i).card = m * Fintype.card F := by
  rw [ordinary,size,(mem_powersetCard.mp i.1.2.property).2]

theorem sample {m : ℕ} (N L : ℕ) (d : I → P → F) (hd : ∀ i a, d i a ≠ 0)
    (Y : Supports P m)
    {e : ℝ} (he : 0 < e) (he' : e < 1/2) (hq : 1 ≤ e*Fintype.card F)
    (hn : (2-e)*m < (Fintype.card P : ℝ)+1)
    {t : ℝ} (ht : 0 ≤ t) (p : ℝ)
    (hp : exp ((2*m : ℝ) / Fintype.card F * (exp t - 1) - t*(e*m/2)) ≤ p)
    (budget : (Fintype.card ((I × Supports P m) × Finset (Point P F)) : ℝ) *
        exp (-(N * e^Fintype.card P)) +
      Fintype.card (Finset (Point P F)) * ((Fintype.card (Index I P m N) : ℝ)^L * p^L) < 1) :
    ∃ f : Index I P m N → P → F,
      (∀ B : Finset (Point P F), (B.card : ℝ) ≤ (2-4*e)*m*Fintype.card F →
        (∀ i, ¬ Disjoint B (ordinary d f i)) →
        ∀ i, e*m*Fintype.card F < ((ordinary d f i \ B).card : ℝ)) ∧
      (∀ y : F, ∀ H ⊆ test Y.val y, H.card ≤ 2*m →
        (univ.filter (fun i => e*m/2 ≤ ((ordinary d f i ∩ H).card : ℝ))).card < L) := by
  let J := (I × Supports P m) × Finset (Point P F)
  let good (j : J) := ∀ a ∈ j.1.2.val, e*Fintype.card F ≤ (free j.2 (d j.1.1) a).card
  let A (j : J) (i : Index I P m N) (g : P → F) :=
    i.1 = j.1 ∧ (good j → Disjoint j.2 (word j.1.2.val (d j.1.1) g))
  let E (H : Finset (Point P F)) (i : Index I P m N) (g : P → F) :=
    (∃ y, H ⊆ test Y.val y) ∧ H.card ≤ 2*m ∧
    e*m/2 ≤ ((word i.1.2.val (d i.1.1) g ∩ H).card : ℝ)
  let D := fun _ : Index I P m N => trials P F
  have ha (j : J) : N * e^Fintype.card P ≤
      mean (β := fun _ : Index I P m N => P → F) D (A j) := by
    unfold mean
    rw [Fintype.sum_prod_type]
    have hl := single_le_sum (f := fun a : I × Supports P m =>
      ∑ b : Fin N, (trials P F).prob (A j (a,b)))
      (fun _ _ => sum_nonneg (fun _ _ => prob_nonneg _ _)) (mem_univ j.1)
    refine le_trans ?_ hl
    have hb (b : Fin N) : e^Fintype.card P ≤ (trials P F).prob (A j (j.1,b)) := by
      by_cases h : good j
      · exact (avoid_bound _ _ _ he (by linarith) h).trans
          (prob_mono _ fun _ hd' => ⟨rfl,fun _ => hd'⟩)
      · have hu : e^Fintype.card P ≤ 1 := pow_le_one₀ he.le (by linarith)
        simpa [prob,A,h,(trials P F).total] using hu
    simpa using sum_le_sum (s := univ) (fun b _ => hb b)
  have hb (H : Finset (Point P F)) (i : Index I P m N) : (D i).prob (E H i) ≤ p := by
    by_cases h : (∃ y, H ⊆ test Y.val y) ∧ H.card ≤ 2*m
    · obtain ⟨⟨y,hy⟩,hh⟩ := h
      have hh' : (H.card : ℝ) ≤ 2*m := by exact_mod_cast hh
      refine (prob_mono _ (fun _ h' => h'.2.2)).trans
        ((rare_bound i.1.2.val Y.val (d i.1.1) (hd _) y H hy (e*m/2) t ht).trans ?_)
      exact le_trans (exp_le_exp.mpr (sub_le_sub
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh' (by positivity))
          (sub_nonneg.mpr (one_le_exp ht))) le_rfl)) hp
    · have heq (g : P → F) : ¬E H i g := fun h' => h ⟨h'.1,h'.2.1⟩
      simpa [prob,heq] using (exp_pos _).le.trans hp
  obtain ⟨f,hA,hE⟩ := sparse_sample (β := fun _ : Index I P m N => P → F)
    D A E L ((exp_pos _).le.trans hp) ha hb budget
  refine ⟨f,?_,?_⟩
  · intro B hB hall i
    by_contra! hi
    have hc := (mem_powersetCard.mp i.1.2.property).2
    obtain ⟨T,hT,ht'⟩ := good_support B i.1.2.val (d i.1.1) (f i) he he' hq
      (by rwa [hc]) (by rwa [hc]) (by rw [hc]; exact hi)
    let s : Supports P m := ⟨T,mem_powersetCard.mpr ⟨subset_univ _,hT.trans hc⟩⟩
    obtain ⟨j,hj,hj'⟩ := hA ((i.1.1,s),B)
    apply hall j
    unfold ordinary
    rw [hj]
    exact hj' ht'
  · intro y H hy hH
    have hmem (U : Index I P m N → Prop) (i : Index I P m N) (h : U i) :
        i ∈ univ.filter U := mem_filter.mpr ⟨mem_univ _,h⟩
    refine lt_of_le_of_lt (card_le_card ?_) (hE H)
    intro i hi
    exact hmem (fun a => E H a (f a)) i ⟨⟨y,hy⟩,hH,(mem_filter.mp hi).2⟩

end
end Gap.Outer
