module

public import Recursion
public import Trace

@[expose] public section

/- Adapted from {Balance,Trace}. The two targets need
   separate bounds, but the same sum of squared losses controls both. -/
namespace AllColours
open Finset TwoColours

variable {a b : ℝ}

def Hubs (r : ℕ) (a b : ℝ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (H : Family X) (D : Finset X),
    (∀ e ∈ H, e.card = r) → (∀ e ∈ H, ¬ e ⊆ D) →
    ∃ x : X → ℝ, valid x ∧ (∀ i ∈ D, x i = 0 ∨ x i = 1) ∧
      load H x ≤ a^r * H.card ∧ load H (blue x) ≤ b^r * H.card

theorem of_hubs {r : ℕ} (hr : 1 ≤ r) (pa : 0 < a) (pb : 0 < b) (hb : Hubs r a b) : Split r a b := by
  intro ε hε
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let δ := (ε/2)^2 / (2*r)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((r:ℝ) / δ)
  obtain ⟨M,hM⟩ := exists_nat_gt ((2:ℝ)^n / (ε/2))
  refine ⟨M, ?_⟩
  intro X _ _ H hm he
  have hbudget : (2:ℝ)^n ≤ ε/2 * H.card := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε/2)).mp
      (hM.le.trans (Nat.cast_le.mpr hm))
  have hm' : 0 < (H.card : ℝ) := lt_of_le_of_ne (by positivity) (by
    intro h
    rw [← h, mul_zero] at hbudget
    exact not_lt_of_ge hbudget (by positivity))
  let D := univ.filter fun i => δ * H.card < deg H i
  have hc : D.card ≤ n := by
    have ht : (D.card:ℝ) * (δ * H.card) ≤ r * (H.card:ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum fun i hi => (mem_filter.mp hi).2.le).trans (total_deg H he D)
    rw [← mul_assoc] at ht
    exact Nat.cast_le (α := ℝ) |>.mp ((le_div_iff₀ hd).mpr
      ((mul_le_mul_iff_left₀ hm').mp ht) |>.trans hn.le)
  let G := H.filter fun e => ¬ e ⊆ D
  obtain ⟨x,hx,hi,ha,hb'⟩ := hb X G D
    (fun e h => he e (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have hv : ∑ i ∈ Dᶜ, 2 * deg H i ^ 2 ≤ (ε/2 * H.card)^2 := by
    calc
      _ ≤ ∑ i ∈ Dᶜ, 2 * (δ * H.card) * deg H i := by
        refine sum_le_sum fun i h => ?_
        have hi' : deg H i ≤ δ * H.card := le_of_not_gt fun h' =>
          mem_compl.mp h (mem_filter.mpr ⟨mem_univ _, h'⟩)
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by gcongr) (by unfold deg; positivity)
      _ ≤ 2 * (δ * H.card) * (r * (H.card:ℝ)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (total_deg H he _) (by positivity)
      _ = _ := by unfold δ; field_simp
  obtain ⟨y,hy,hy'⟩ := round H (load H x) (load H (blue x)) Dᶜ x hx
    (fun i h => hi i (by simpa using h))
  simp only [loss, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add] at hy'
  have hsq := hy'.trans hv
  have hbound (z : X → ℝ) (hz : valid z) (a c : ℝ) (pc : 0 < c)
      (hg : load G z ≤ c^r * G.card)
      (ha' : (a - load H z)^2 ≤ (ε/2 * H.card)^2) :
      a ≤ (c^r + ε) * H.card := by
    have h1 : a - load H z ≤ ε/2 * H.card :=
      le_of_sq_le_sq ha' (by positivity)
    have h2 : (2:ℝ)^D.card ≤ 2^n := pow_le_pow_right₀ (by norm_num) hc
    have h3 : c^r * G.card ≤ c^r * H.card :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)
    have h4 : load H z ≤ load G z + (2:ℝ)^D.card := load_restore H D hz
    linarith only [h1,h2,h3,h4,hg,hbudget]
  let A := univ.filter fun i => y i = 1
  have eqA : (fun i => if i ∈ A then (1:ℝ) else 0) = y := by
    funext i
    rcases hy i with h | h <;> simp [A,h]
  have eqB : (fun i => if i ∈ Aᶜ then (1:ℝ) else 0) = blue y := by
    funext i
    rcases hy i with h | h <;> simp [A,h,blue]
  refine ⟨A, ?_, ?_⟩
  · rw [← integral_load, eqA]
    exact hbound x hx _ _ pa ha ((le_add_of_nonneg_right (sq_nonneg _)).trans hsq)
  · rw [← integral_load, eqB]
    exact hbound _ (flip_valid hx) _ _ pb hb' ((le_add_of_nonneg_left (sq_nonneg _)).trans hsq)

def Traces (r : ℕ) (a b : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Family V) (w : Finset V → ℝ),
    (∀ S ∈ T, S.card < r) → (∀ S ∈ T, 0 ≤ w S) →
    ∃ (x : V → ℝ) (p : ℝ), (∀ i, x i = 0 ∨ x i = 1) ∧ p ∈ Set.Icc (0:ℝ) 1 ∧
      traceLoad r T w x p ≤ a^r * ∑ S ∈ T, w S ∧
      traceLoad r T w (blue x) (1-p) ≤ b^r * ∑ S ∈ T, w S

theorem of_common {r : ℕ} (hr : 1 ≤ r) (pa : 0 < a) (pb : 0 < b) (h : Traces r a b) : Split r a b := by
  apply of_hubs hr pa pb
  intro V _ _ H D he ho
  let f := fun e : Finset V => e ∩ D
  let T := H.image f
  let w := fun S => ((H.filter fun e => f e = S).card : ℝ)
  have total (g : Finset V → ℝ) :
      ∑ S ∈ T, w S * g S = ∑ e ∈ H, g (f e) := by
    rw [← sum_fiberwise_of_maps_to (g := f) (t := T)
      (fun e he => mem_image_of_mem f he) (fun e => g (f e))]
    refine sum_congr rfl fun S _ => ?_
    unfold w
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun e he => congrArg g (mem_filter.mp he).2.symm
  have hw : ∑ S ∈ T, w S = H.card := by simpa using total (fun _ => 1)
  have ht : ∀ S ∈ T, S.card < r := by
    intro S hS
    obtain ⟨e,hh,rfl⟩ := mem_image.mp hS
    rw [← he e hh]
    exact card_lt_card ⟨inter_subset_left, fun h' => ho e hh (h'.trans inter_subset_right)⟩
  obtain ⟨x,p,hx,hp,ha,hb⟩ := h V T w ht (fun _ _ => by unfold w; positivity)
  rw [hw] at ha hb
  have eq (z : V → ℝ) (q : ℝ) :
      load H (fun i => if i ∈ D then z i else q) = traceLoad r T w z q := by
    unfold traceLoad load
    rw [total]
    refine sum_congr rfl fun e hh => ?_
    rw [← prod_inter_mul_prod_sdiff e D]
    refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ite_eq_left (mem_inter.mp hi).2) ?_
    have hc : (e \ D).card = r - (f e).card := by
      rw [card_sdiff, he e hh, inter_comm]
    rw [← hc, ← prod_const]
    exact prod_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp hi).2
  refine ⟨fun i => if i ∈ D then x i else p, ?_, ?_, (eq x p).le.trans ha, ?_⟩
  · intro i
    dsimp only
    split
    · rcases hx i with h | h <;> simp [h]
    · exact hp
  · intro i hi
    simpa [hi] using hx i
  · have hb' := (eq (blue x) (1-p)).le.trans hb
    convert hb' using 2
    funext i
    by_cases hi : i ∈ D <;> simp [blue,hi]


theorem rank_one (pa : 0 < a) (pb : 0 < b) (s : a+b = 1) : Split 1 a b := by
  apply of_hubs le_rfl pa pb
  intro X _ _ H D hr ho
  let x : X → ℝ := fun i => if i ∈ D then 0 else a
  refine ⟨x, fun i => by unfold x; split <;> simp; constructor <;> linarith,
    fun i hi => Or.inl (ite_eq_left hi), ?_, ?_⟩
  all_goals
    unfold load
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun e he => ?_
    obtain ⟨i, rfl⟩ := card_eq_one.mp (hr e he)
    have hi : i ∉ D := by simpa using ho _ he
    simp [blue, x, hi]
  linarith

end AllColours
