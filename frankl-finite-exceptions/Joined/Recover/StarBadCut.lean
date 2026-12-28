module

public import Joined.Recover.StarLinks
public import Joined.Recover.StarSparseLink

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- The missing indicator is increasing under upward exchanges when the
passing family is closed under downward exchanges. -/
theorem star_missing_inc {V : Finset ℕ} {G : Finset ℕ → Prop}
    (hshift : ∀ A ⊆ V, G A → ∀ x ∈ A, ∀ y ∈ V, y < x → y ∉ A →
      G (insert y (A.erase x))) :
    Inc V (ms (fun _ : Unit => G) ()) := by
  intro A hA x hx y hy hyA hxy
  by_cases h : G (insert y (A.erase x))
  · have hy' : y ∉ A.erase x := fun e => hyA (mem_of_mem_erase e)
    have hs := hshift _ (insert_subset hy ((erase_subset _ _).trans hA)) h
      y (mem_insert_self _ _) x (hA hx) hxy
      (fun hh => (mem_insert.mp hh).elim hxy.ne (notMem_erase _ _))
    rw [erase_insert hy', insert_erase hx] at hs
    rw [ms_of hs]
    exact ms_nonneg _ _
  · have hh := ms_not (D := fun _ : Unit => G) (i := ()) h
    rw [hh]
    exact ms_le _ _

/-- The quantitative restriction estimate from first45's `avg_subset`. -/
theorem star_avg_subset {U V : Finset ℕ} {a : ℕ} {f : Finset ℕ → ℝ}
    (hU : U ⊆ V) (ha : a ≤ U.card) (hf : ∀ A, 0 ≤ f A) :
    (1 - ((V.card - U.card : ℕ) : ℝ) * a / V.card) * avg U a f ≤ avg V a f := by
  have hc := card_le_card hU
  have h1 := First45.choose_avoid V.card a (V.card - U.card) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hc] at h1
  have hV := choose_pos' (ha.trans hc)
  have hU' := choose_pos' ha
  have h2 : ∑ A ∈ U.powersetCard a, f A ≤ ∑ A ∈ V.powersetCard a, f A :=
    sum_le_sum_of_subset_of_nonneg (powersetCard_mono hU) fun A _ _ => hf A
  have h3 : 0 ≤ ∑ A ∈ U.powersetCard a, f A := sum_nonneg fun A _ => hf A
  unfold avg
  rw [← mul_div_assoc, div_le_div_iff₀ hU' hV]
  calc
    _ = ((1 - ((V.card - U.card : ℕ) : ℝ) * a / V.card) * V.card.choose a) *
        ∑ A ∈ U.powersetCard a, f A := by ring
    _ ≤ U.card.choose a * ∑ A ∈ U.powersetCard a, f A := mul_le_mul_of_nonneg_right h1 h3
    _ ≤ U.card.choose a * ∑ A ∈ V.powersetCard a, f A := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 900000 in
/-- The exact cutoff and link bounds for the first deletion in §8, in the
descending natural labels used by first45. -/
theorem star_bad_cut (P₀ d : ℕ) (hd : 1 ≤ d) (hP₀ : 2*d ≤ P₀)
    (G : Finset ℕ → Prop) (hinc : Inc (range P₀) (ms (fun _ : Unit => G) ()))
    (δ ε : ℝ) (hδ : 0 ≤ δ) (hsmall : ε + δ ≤ 1/4) (hδ' : δ ≤ 1/8)
    (hmean : avg (range P₀) d (ms (fun _ : Unit => G) ()) ≤ δ) :
    ∃ P b : ℕ, P+b=P₀ ∧ d ≤ P ∧ 3*P₀ ≤ 4*P ∧ (b : ℝ)*d/P₀ ≤ 2*δ ∧
      avg (range P) d (ms (fun _ : Unit => G) ()) ≤ 2*δ ∧
      (∀ y < P, avg ((range P).erase y) (d-1)
        (fun A => ms (fun _ : Unit => G) () (insert y A)) ≤ 1-ε+3*δ) ∧
      (0 < b → avg (range P) (d-1) (fun A => passRow G (insert P A)) ≤ 2*ε) := by
  classical
  let f := ms (fun _ : Unit => G) ()
  let L (y : ℕ) := avg ((range P₀).erase y) (d-1) (fun A => f (insert y A))
  have hd0 : d-1+1=d := Nat.sub_add_cancel hd
  have hmono {x y : ℕ} (hxy : x < y) (hy : y < P₀) : L x ≤ L y :=
    deg_mono hinc (mem_range.mpr (hxy.trans hy)) (mem_range.mpr hy) hxy
      (by rw [card_range]; omega)
  let Z := (range P₀).filter (fun y => 1-ε < L y)
  let P := (insert P₀ Z).min' ⟨P₀, mem_insert_self _ _⟩
  have hPmem : P ∈ insert P₀ Z := min'_mem _ _
  have hPle : P ≤ P₀ := min'_le _ _ (mem_insert_self _ _)
  have hlow {y : ℕ} (hy : y < P) : L y ≤ 1-ε := by
    by_contra! hn
    have hyZ : y ∈ Z := mem_filter.mpr ⟨mem_range.mpr (hy.trans_le hPle),hn⟩
    exact (not_le_of_gt hy) (min'_le _ _ (mem_insert_of_mem hyZ))
  have hPbad : P < P₀ → 1-ε < L P := by
    intro h
    exact (mem_filter.mp ((mem_insert.mp hPmem).resolve_left h.ne)).2
  have hZ : Z = Ico P P₀ := by
    ext y
    constructor
    · intro hy
      exact mem_Ico.mpr ⟨min'_le _ _ (mem_insert_of_mem hy),mem_range.mp (mem_filter.mp hy).1⟩
    · intro hy
      obtain ⟨hyP,hy₀⟩ := mem_Ico.mp hy
      refine mem_filter.mpr ⟨mem_range.mpr hy₀, (hPbad (hyP.trans_lt hy₀)).trans_le ?_⟩
      rcases hyP.eq_or_lt with rfl | hh
      · rfl
      · exact hmono hh hy₀
  let b := P₀-P
  have hPb : P+b=P₀ := by dsimp [b]; omega
  have hZb : Z.card=b := by rw [hZ,Nat.card_Ico]
  have hbμ : (b : ℝ)*d/P₀ ≤ 2*δ := by
    have hh := star_bad_labels (range P₀) Z (d-1) (filter_subset _ _)
      (by rw [card_range,hd0]; omega) f (fun A => ms_nonneg (D := fun _ : Unit => G) () A)
      (fun A => ms_le (D := fun _ : Unit => G) () A) δ ε hsmall
      (by simpa only [hd0] using hmean)
      (fun y hy => (mem_filter.mp hy).2.le)
    have hdR : ((d-1 : ℕ) : ℝ)+1=d := by exact_mod_cast hd0
    simpa only [hZb,card_range,hdR,mul_comm] using hh
  have hP₀' : (0 : ℝ) < P₀ := by exact_mod_cast (by omega : 0 < P₀)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hPbr : (P : ℝ) + b = P₀ := by exact_mod_cast hPb
  have hb₄ : (b : ℝ) ≤ P₀/4 := by
    have hh := (div_le_iff₀ hP₀').mp hbμ
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (sub_nonneg.mpr hd'),
      mul_nonneg (show (0 : ℝ) ≤ 1/8-δ by linarith) hP₀'.le]
  have hdP : d ≤ P := by
    have hh : (2 : ℝ)*d ≤ P₀ := by exact_mod_cast hP₀
    exact_mod_cast (show (d : ℝ) ≤ P by linarith)
  have hmean' : avg (range P) d f ≤ 2*δ := by
    have hh := star_avg_subset (range_mono hPle) (by simpa using hdP : d ≤ (range P).card)
      (ms_nonneg (D := fun _ : Unit => G) ())
    rw [card_range,card_range,show P₀-P=b by rfl] at hh
    have hcoef : (1 : ℝ)/2 ≤ 1 - (b : ℝ)*d/P₀ := by linarith
    have hf := avg_nonneg (V := range P) (a := d)
      (fun X _ _ => ms_nonneg (D := fun _ : Unit => G) () X)
    -- The surviving fraction is at least 1-2δ, which is at least 3/4.
    have hthree : (3 : ℝ)/4 ≤ 1 - (b : ℝ)*d/P₀ := by linarith
    have := (mul_le_mul_of_nonneg_right hthree hf).trans (hh.trans hmean)
    linarith
  have hlink_rate : (b : ℝ)*(d-1 : ℕ)/(P₀-1 : ℕ) ≤ 2*δ := by
    have hp : (0 : ℝ) < (P₀-1 : ℕ) := by exact_mod_cast (by omega : 0 < P₀-1)
    refine le_trans ?_ hbμ
    rw [div_le_div_iff₀ hp hP₀', Nat.cast_sub hd, Nat.cast_sub (by omega : 1 ≤ P₀)]
    have hq : (d : ℝ) ≤ P₀ := by exact_mod_cast (by omega : d ≤ P₀)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (sub_nonneg.mpr hq)]
  have hremain : 3*P₀ ≤ 4*P := by
    exact_mod_cast (show (3 : ℝ)*P₀ ≤ 4*P by linarith)
  refine ⟨P,b,hPb,hdP,hremain,hbμ,hmean',?_,?_⟩
  · intro y hy
    have hy₀ := hy.trans_le hPle
    have hsub : (range P).erase y ⊆ (range P₀).erase y := fun x hx =>
      mem_erase.mpr ⟨(mem_erase.mp hx).1,range_mono hPle (mem_of_mem_erase hx)⟩
    have hke : d-1 ≤ ((range P).erase y).card := by
      rw [card_erase_of_mem (mem_range.mpr hy),card_range]; omega
    have hh := star_avg_subset hsub hke
      (fun A => ms_nonneg (D := fun _ : Unit => G) () (insert y A))
    rw [card_erase_of_mem (mem_range.mpr hy),card_erase_of_mem (mem_range.mpr hy₀),
      card_range,card_range,show P₀-1-(P-1)=b by omega] at hh
    have hf0 : 0 ≤ avg ((range P).erase y) (d-1) (fun A => f (insert y A)) :=
      avg_nonneg (fun A _ _ => ms_nonneg _ _)
    have hf1 : avg ((range P).erase y) (d-1) (fun A => f (insert y A)) ≤ 1 :=
      avg_le hke (fun A _ _ => ms_le _ _)
    have ht := hh.trans (hlow hy)
    have hR := mul_le_mul_of_nonneg_right
      (show 1-2*δ ≤ 1-(b:ℝ)*(d-1 : ℕ)/(P₀-1 : ℕ) by linarith) hf0
    change avg ((range P).erase y) (d-1) (fun A => f (insert y A)) ≤ _
    have hmul : (1-2*δ) * avg ((range P).erase y) (d-1) (fun A => f (insert y A)) ≤ 1-ε :=
      hR.trans ht
    nlinarith only [hmul, hδ, mul_nonneg hδ (sub_nonneg.mpr hf1)]
  · intro hb
    have hP₀P : P < P₀ := by omega
    have hsub : range P ⊆ (range P₀).erase P := fun x hx =>
      let hx' := mem_range.mp hx
      mem_erase.mpr ⟨hx'.ne, mem_range.mpr (hx'.trans hP₀P)⟩
    have hke : d-1 ≤ (range P).card := by rw [card_range]; omega
    have hh := star_avg_subset (f := fun A => passRow G (insert P A)) hsub hke
      (fun A => by by_cases h : G (insert P A) <;> simp [passRow,h])
    rw [card_erase_of_mem (mem_range.mpr hP₀P),card_range,card_range,
      show P₀-1-P=b-1 by omega] at hh
    have hsmall' : ((b-1 : ℕ) : ℝ)*(d-1 : ℕ)/(P₀-1 : ℕ) ≤ 2*δ := by
      refine le_trans ?_ hlink_rate
      gcongr
      exact Nat.sub_le _ _
    have hpass : avg ((range P₀).erase P) (d-1) (fun A => passRow G (insert P A)) ≤ ε := by
      simp_rw [passRow_compl]
      rw [avg_sub,avg_const (by rw [card_erase_of_mem (mem_range.mpr hP₀P),card_range]; omega)]
      have hi := (hPbad hP₀P).le
      change 1 - ε ≤ avg ((range P₀).erase P) (d-1) (fun A => f (insert P A)) at hi
      linarith
    have hcoef : (1 : ℝ)/2 ≤ 1 - ((b-1 : ℕ) : ℝ)*(d-1 : ℕ)/(P₀-1 : ℕ) := by linarith
    have hg0 := avg_nonneg (V := range P) (a := d-1)
      (f := fun A => passRow G (insert P A)) (fun A _ _ => by
        by_cases h : G (insert P A) <;> simp [passRow,h])
    have := (mul_le_mul_of_nonneg_right hcoef hg0).trans (hh.trans hpass)
    linarith

end Window.Recover
