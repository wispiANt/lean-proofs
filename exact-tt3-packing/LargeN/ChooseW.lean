module

public import LargeN.CoverDefs
public import LargeN.Bern

@[expose] public section

/-! # Step 3, the choice of `W` -/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type}

/-! ## Union bounds -/

/-- Few unlikely events leave a set outside all of them. -/
lemma wr_pick {α : Type} {p : ℝ} {S : Finset α} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (l : List ((Finset α → Prop) × ℝ)) (hl : ∀ E ∈ l, bern p S (fun R => ¬ E.1 R) ≤ E.2)
    (hs : (l.map Prod.snd).sum < 1) : ∃ R ⊆ S, ∀ E ∈ l, E.1 R := by
  have key : bern p S (fun R => ∃ E ∈ l, ¬ E.1 R) ≤ (l.map Prod.snd).sum := by
    clear hs
    induction l with
    | nil => simp [bern]
    | cons E l ih =>
      have a := hl E (by simp)
      have b := ih fun E' h => hl E' (by simp [h])
      have c := bern_or_le (S := S) h0 h1 (fun R => ¬ E.1 R) (fun R => ∃ E ∈ l, ¬ E.1 R)
      have d := bern_mono (S := S) h0 h1 (E := fun R => ∃ E' ∈ E :: l, ¬ E'.1 R)
        (E' := fun R => ¬ E.1 R ∨ ∃ E ∈ l, ¬ E.1 R) (by intro R _ h; simpa using h)
      rw [List.map_cons, List.sum_cons]; linarith
  by_contra hc
  push Not at hc
  have := bern_mono (S := S) h0 h1 (E := fun _ => True) (E' := fun R => ∃ E ∈ l, ¬ E.1 R)
    fun R hR _ => hc R hR
  rw [bern_univ] at this; linarith

/-- First half of `ConcStmt` for one block size. -/
def WRc1 (m₀ : ℕ) : Prop :=
  ∀ (α β ι : Type) (S : Finset α) (p : ℝ) (m : ℕ) (𝓐 : Finset ι) (I : ι → Finset β)
    (Q : ι → β → Finset α) (k : ℕ), m₀ ≤ m → (m : ℝ) ^ (-2 * ea) ≤ p → p ≤ 1 → #𝓐 ≤ m ^ 6 →
    (∀ A ∈ 𝓐, ∀ b ∈ I A, Q A b ⊆ S) →
    (∀ A ∈ 𝓐, ∀ b ∈ I A, ∀ b' ∈ I A, b ≠ b' → Disjoint (Q A b) (Q A b')) → k ≤ 2 →
    (∀ A ∈ 𝓐, ∀ b ∈ I A, #(Q A b) = k) →
      bern p S (fun R => ¬ ∀ A ∈ 𝓐, |(#{b ∈ I A | Q A b ⊆ R} : ℝ) - p ^ k * #(I A)| ≤
        (m : ℝ) ^ (-(1 / 10) : ℝ) * p ^ k * max (#(I A) : ℝ) ((m : ℝ) ^ (2 / 5 : ℝ))) ≤ 1 / 8

/-- Second half of `ConcStmt` for one block size. -/
def WRc2 (m₀ : ℕ) : Prop :=
  ∀ (α β ι : Type) (S : Finset α) (p : ℝ) (m : ℕ) (𝓐 : Finset ι) (I : ι → Finset β)
    (Q : ι → β → Finset α) (k : ℕ) (g : ι → β → ℝ), m₀ ≤ m → (m : ℝ) ^ (-2 * ea) ≤ p → p ≤ 1 →
    #𝓐 ≤ m ^ 6 → (∀ A ∈ 𝓐, ∀ b ∈ I A, Q A b ⊆ S) →
    (∀ A ∈ 𝓐, ∀ b ∈ I A, ∀ b' ∈ I A, b ≠ b' → Disjoint (Q A b) (Q A b')) →
    (∀ A ∈ 𝓐, ∀ b ∈ I A, #(Q A b) = k) →
    (∀ A ∈ 𝓐, ∀ b ∈ I A, 0 ≤ g A b ∧ g A b ≤ 3 / (m : ℝ) ^ (1 / 8 : ℝ)) →
    (∀ A ∈ 𝓐, ∑ b ∈ I A, g A b ≤ 1) →
      bern p S (fun R => ¬ ∀ A ∈ 𝓐,
        |∑ b ∈ I A with Disjoint (Q A b) R, g A b - (1 - p) ^ k * ∑ b ∈ I A, g A b| ≤
          (m : ℝ) ^ (-(1 / 20) : ℝ)) ≤ 1 / 8

lemma wr_c1 (hC : ConcStmt) : ∃ m₀, WRc1 m₀ ∧ WRc2 m₀ := by
  obtain ⟨m₀, h⟩ := hC
  refine ⟨m₀, ?_, ?_⟩
  · intro α β ι S p m 𝓐 I Q k hm hp hp1 hA hQ hd hk hc
    have := (h α β ι S p m 𝓐 I Q hm hp hp1 hA hQ hd).1 (fun _ => k) fun A a => ⟨hk, hc A a⟩
    simpa only [not_forall, not_le, exists_prop] using this
  · intro α β ι S p m 𝓐 I Q k g hm hp hp1 hA hQ hd hc hg hg1
    have := (h α β ι S p m 𝓐 I Q hm hp hp1 hA hQ hd).2 g hg hg1
    refine le_trans (le_of_eq ?_) this
    congr 1; funext R
    simp only [not_forall, not_le, exists_prop, eq_iff_iff]
    refine exists_congr fun A => and_congr_right fun a => ?_
    have e : ∑ b ∈ I A, (1 - p) ^ #(Q A b) * g A b = (1 - p) ^ k * ∑ b ∈ I A, g A b := by
      rw [mul_sum]; exact sum_congr rfl fun b hb => by rw [hc A a b hb]
    rw [e]

/-! ## Powers of `m` -/

lemma wr_ev (c A : ℝ) (hc : 0 < c) : ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    (m : ℝ) ^ (-(1 / 10) : ℝ) ≤ 1 / 100 ∧ A ≤ (m : ℝ) ^ (2 / 5 : ℝ) ∧
      (m : ℝ) ^ (2 / 5 : ℝ) ≤ c * rho m * (m : ℝ) ^ (0.48 : ℝ) := by
  have t : ∀ y : ℝ, 0 < y → ∀ B : ℝ, ∀ᶠ m : ℕ in Filter.atTop, B ≤ (m : ℝ) ^ y := fun y hy B =>
    ((tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (((t (1 / 10) (by norm_num) 100).and
    (t (2 / 5) (by norm_num) A)).and ((t (0.08 - ea) (by norm_num [ea]) (1 / c)).and
      (Filter.eventually_ge_atTop 1)))
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hM m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h4
  refine ⟨?_, h2, ?_⟩
  · rw [Real.rpow_neg hm0.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h1
  · have e : rho m * (m : ℝ) ^ (0.48 : ℝ) = (m : ℝ) ^ (0.08 - ea) * (m : ℝ) ^ (2 / 5 : ℝ) := by
      rw [rho, ← Real.rpow_add hm0, ← Real.rpow_add hm0]; congr 1; norm_num; ring
    rw [mul_assoc, e, ← mul_assoc]
    have : 1 ≤ c * (m : ℝ) ^ (0.08 - ea) := by
      rw [div_le_iff₀ hc] at h3; linarith
    exact le_mul_of_one_le_left (by positivity) this

lemma wr_rho {m : ℕ} (hm : 1 ≤ m) : 0 < rho m ∧ rho m ≤ 1 ∧ 0 < rr m ∧ rr m ≤ 1 ∧
    (m : ℝ) ^ (-2 * ea) ≤ rho m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨by unfold rho; positivity, Real.rpow_le_one_of_one_le_of_nonpos hm1 (by norm_num [ea]),
    by unfold rr; positivity, Real.rpow_le_one_of_one_le_of_nonpos hm1 (by norm_num [ea]),
    Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num [ea])⟩

/-- Consequences of a deviation bound. -/
lemma wr_dev {c q n η t : ℝ} (h : |c - q * n| ≤ η * q * max n t) (hq : 0 ≤ q) (h0 : 0 ≤ η)
    (hη : η ≤ 1 / 100) (hn : 0 ≤ n) :
    (∀ y, n ≤ y → t ≤ y → c ≤ 1.01 * (q * y)) ∧ (t ≤ n → 0.99 * (q * n) ≤ c) := by
  rw [abs_le] at h
  have key : ∀ y, 0 ≤ y → max n t ≤ y → η * q * max n t ≤ 1 / 100 * (q * y) := fun y hy a =>
    calc _ ≤ η * q * y := by gcongr
      _ = η * (q * y) := by ring
      _ ≤ _ := by gcongr
  constructor
  · intro y h1 h2
    have := key y (hn.trans h1) (max_le h1 h2)
    have : q * n ≤ q * y := by gcongr
    linarith
  · intro ht
    have := key n hn (max_le le_rfl ht)
    linarith

/-! ## Loads -/

lemma wr_ld {adj : V → V → Prop} {U : Finset V} {G : V → V → Prop} {x : Finset V → ℝ} {K B : ℝ}
    (ht : IsTour adj) (hx : XOK adj U G x K B) {u v : V} (hu : u ∈ U) (hv : v ∈ U) (n : u ≠ v) :
    ∑ w ∈ U, x {u, v, w} = ldU U x u v := by
  have c3 : ∀ w, x {u, v, w} ≠ 0 → w ≠ u ∧ w ≠ v := fun w hw => by
    have h3 := ht.card_tr (hx.supp _ hw).2.1
    constructor <;> rintro rfl
    · have : ({w, v, w} : Finset V) = {w, v} := by ext; simp; tauto
      rw [this] at h3; have := card_le_two (a := w) (b := v); omega
    · have : ({u, w, w} : Finset V) = {u, w} := by ext; simp
      rw [this] at h3; have := card_le_two (a := u) (b := w); omega
  unfold ldU
  refine sum_bij_ne_zero (fun w _ _ => {u, v, w}) ?_ ?_ ?_ ?_
  · intro w hw _
    simp [insert_subset_iff, hu, hv, hw]
  · intro w _ h w' _ h' e
    have : w ∈ ({u, v, w'} : Finset V) := by rw [← e]; simp
    have := c3 w h
    simp_all
  · intro T hT h
    have h3 := ht.card_tr (hx.supp _ h).2.1
    rw [mem_filter, mem_powerset] at hT
    obtain ⟨hTU, a, b⟩ := hT
    have : 0 < #((T.erase u).erase v) := by
      rw [card_erase_of_mem (mem_erase.2 ⟨n.symm, b⟩), card_erase_of_mem a]; omega
    obtain ⟨w, hw⟩ := card_pos.1 this
    simp only [mem_erase] at hw
    have e : {u, v, w} = T := by
      refine eq_of_subset_of_card_le (by simp [insert_subset_iff, a, b, hw.2.2]) ?_
      rw [h3, card_eq_three.2 ⟨u, v, w, n, Ne.symm hw.2.1, Ne.symm hw.1, rfl⟩]
    exact ⟨w, hTU hw.2.2, by rw [e]; exact h, e⟩
  · intros; rfl

/-! ## Stage W -/

lemma wr_stageW {m₀ : ℕ} (h1 : WRc1 m₀) (h2 : WRc2 m₀) {adj : V → V → Prop} {U : Finset V}
    {G : V → V → Prop} {x : Finset V → ℝ} {B : ℝ} {E : Finset V → Prop} (ht : IsTour adj)
    (hx : XOK adj U G x ((#U : ℝ) ^ (1 / 8 : ℝ)) B) (hG : ∀ x y, G x y → x ∈ U ∧ y ∈ U ∧ x ≠ y)
    (hm : m₀ ≤ #U) (hm3 : 3 ≤ #U) (hE : bern (rho #U) U E ≤ 1 / 4)
    (F : Fin 6 → Bool → V → V → V → Finset V) (hF : ∀ i s u v w, F i s u v w ⊆ U) :
    ∃ W ⊆ U, ¬ E W ∧ (∀ i s, ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U,
      |(#(F i s u v w ∩ W) : ℝ) - rho #U * #(F i s u v w)| ≤
        (#U : ℝ) ^ (-(1 / 10) : ℝ) * rho #U * max (#(F i s u v w) : ℝ) ((#U : ℝ) ^ (2 / 5 : ℝ))) ∧
      ∀ u ∈ U, ∀ v ∈ U, G u v →
        |∑ w ∈ U \ W, x {u, v, w} - (1 - rho #U) * ldU U x u v| ≤ (#U : ℝ) ^ (-(1 / 20) : ℝ) := by
  obtain ⟨r0, r1, -, -, r2⟩ := wr_rho (m := #U) (by omega)
  have a1 := h1 V V (Fin 6 × Bool × V × V × V) U (rho #U) #U (univ ×ˢ univ ×ˢ U ×ˢ U ×ˢ U)
    (fun A => F A.1 A.2.1 A.2.2.1 A.2.2.2.1 A.2.2.2.2) (fun _ b => {b}) 1 hm r2 r1
    (by
      simp only [card_product, card_univ, Fintype.card_fin, Fintype.card_bool]
      have : 27 ≤ #U ^ 3 := by calc 27 = 3 ^ 3 := by norm_num
                                _ ≤ _ := Nat.pow_le_pow_left hm3 3
      nlinarith [Nat.zero_le (#U ^ 3)])
    (fun A _ b hb => singleton_subset_iff.2 (hF _ _ _ _ _ hb))
    (fun A _ b _ b' _ n => disjoint_singleton.2 n) (by norm_num) (fun _ _ _ _ => card_singleton _)
  have a2 := h2 V V (V × V) U (rho #U) #U {q ∈ U ×ˢ U | G q.1 q.2} (fun _ => U) (fun _ b => {b}) 1
    (fun A w => x {A.1, A.2, w}) hm r2 r1
    ((card_filter_le _ _).trans (by
      rw [card_product, ← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)))
    (fun A _ b hb => singleton_subset_iff.2 hb)
    (fun A _ b _ b' _ n => disjoint_singleton.2 n) (fun _ _ _ _ => card_singleton _)
    (fun A _ b _ => hx.bd _) (fun A hA => by
      have := (mem_filter.1 hA).2
      obtain ⟨a, b, c⟩ := hG _ _ this
      rw [wr_ld ht hx a b c]; exact hx.load _ _ this)
  obtain ⟨W, hW, h⟩ := wr_pick r0.le r1 [(fun W => ¬ E W, 1 / 4), (_, 1 / 8), (_, 1 / 8)]
    (by
      intro E' hE'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hE'
      rcases hE' with rfl | rfl | rfl
      · simpa using hE
      · exact a1
      · exact a2) (by norm_num)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨b0, b1, b2⟩ := h
  refine ⟨W, hW, b0, fun i s u hu v hv w hw => ?_, fun u hu v hv g => ?_⟩
  · have := b1 (i, s, u, v, w) (by simp [hu, hv, hw])
    simpa only [singleton_subset_iff, filter_mem_eq_inter, pow_one] using this
  · have := b2 (u, v) (by simp [hu, hv, g])
    simp only [pow_one, disjoint_singleton_left] at this
    rwa [wr_ld ht hx hu hv (hG _ _ g).2.2, ← sdiff_eq_filter] at this

end LargeN
