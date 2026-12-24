module

public import OddHulls.A.Tile
public import OddHulls.D.Visit
public import OddHulls.D.Run12
public import OddHulls.D.Run13
public import OddHulls.D.Run14
public import Mathlib.NumberTheory.Real.GoldenRatio

/-! Every arrangement of 4 to 14 pentagons has a doubled hull of at most `T(n)`. Trees and paths are not needed.
A cell with two neighbours is put at the origin. If some cell has two neighbours next to each other in the cyclic
order, the search starts with those three cells (`near`), otherwise the arrangement is `Thin` (`far`). -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open MeasureTheory Real Set Relation
open Chains (ang rad)
open EvenHulls (det)
open Search

/-! ### Positions determine cells -/

theorem φ_irr {u v : ℤ} (h : (u : ℝ) + v * φ = 0) : u = 0 ∧ v = 0 := by
  have hv : v = 0 := by
    by_contra hv
    have hg : φ = Real.goldenRatio := by rw [φ, t, cos_pi_div_five, Real.goldenRatio]; ring
    have := (Real.goldenRatio_irrational.intCast_mul hv).intCast_add u
    rw [← hg, h] at this
    exact this ⟨0, by simp⟩
  subst hv
  exact ⟨by simpa using h, rfl⟩

theorem pt_inj {h : ℤ} {c d : Cell} (hp : pt h c = pt h d) (hu : c.up = d.up) : c = d := by
  have key : ∀ a, dA (dir a) (c.sub d) = 0 ∧ dB (dir a) (c.sub d) = 0 := fun a => by
    have e := det_pt h (dir a) (c.sub d)
    rw [pt_sub, hp, sub_self] at e
    have : ((dA (dir a) (c.sub d) : ℝ) + dB (dir a) (c.sub d) * φ) = 0 := by
      have := s1_pos.ne'
      simpa [det, this] using e.symm
    exact φ_irr this
  have k0 := key 0; have k1 := key 1; have k2 := key 2
  simp only [dA, dB, dir, Cell.sub] at k0 k1 k2
  obtain ⟨a', b', c', d', u'⟩ := d
  obtain ⟨a, b, c, d, u⟩ := c
  simp only at *
  simp only [Cell.mk.injEq, hu, and_true]; omega

/-! ### The cells of an animal -/

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

variable {n : ℕ} {P : Fin n → Point} {σ : Fin n → ℤ}

/-- `c` is the cell of number `i` in the frame with origin `p₀` and rotation `h`. -/
def Is (P : Fin n → Point) (σ : Fin n → ℤ) (p₀ : Point) (h : ℤ) (i : Fin n) (c : Cell) : Prop :=
  P i = p₀ + pt h c ∧ (σ i - h - c.z) % 2 = 0

theorem z_cases (c : Cell) : c.z = 0 ∧ c.up = false ∨ c.z = 1 ∧ c.up = true := by
  unfold Cell.z; cases c.up <;> simp

theorem Is.unique {p₀ : Point} {h : ℤ} {i : Fin n} {c d : Cell} (hc : Is P σ p₀ h i c) (hd : Is P σ p₀ h i d) : c = d := by
  refine pt_inj (h := h) (add_left_cancel (hc.1.symm.trans hd.1)) ?_
  have := hc.2; have := hd.2
  rcases z_cases c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases z_cases d with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h2, h4] <;> first | rfl | (exfalso; omega)

theorem Is.step {p₀ : Point} {h h' : ℤ} {i j : Fin n} {c : Cell} (hc : Is P σ p₀ h i c) (hs : Step 5 P σ i h' j) (b : Fin 5)
    (hb : (2 * b.val + c.z - (h' - h)) % 10 = 0) : Is P σ p₀ h j (nb c b) := by
  obtain ⟨s1, s2, s3⟩ := hs
  refine ⟨?_, ?_⟩
  · rw [s3, hc.1, pt_nb, add_assoc, E_mod10 h (2 * _ + _), show (2 * (b.val : ℤ) + c.z) % 10 = (h' - h) % 10 by omega, ← E_mod10,
      E_eq, add_sub_cancel]
  · have := hc.2
    have hz := nb_z c b
    rcases z_cases c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases z_cases (nb c b) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h2, h4] at hz <;>
      simp at hz <;> omega

theorem Is.exists_step {p₀ : Point} {h h' : ℤ} {i j : Fin n} {c : Cell} (hc : Is P σ p₀ h i c) (hs : Step 5 P σ i h' j) :
    ∃ b : Fin 5, (2 * b.val + c.z - (h' - h)) % 10 = 0 ∧ Is P σ p₀ h j (nb c b) := by
  have h1 := hs.1
  have h2 := hc.2
  have hz := z_cases c
  have hi : (((h' - h - c.z) % 10 / 2).toNat) < 5 := by omega
  refine ⟨⟨_, hi⟩, ?_, hc.step hs ⟨_, hi⟩ ?_⟩ <;> simp only <;> omega

/-- Neighbouring cells are neighbours in the animal. -/
theorem Is.back {p₀ : Point} {h : ℤ} {i j : Fin n} {c : Cell} {b : Fin 5} (hc : Is P σ p₀ h i c) (hd : Is P σ p₀ h j (nb c b))
    {h' : ℤ} (hh : (2 * b.val + c.z - (h' - h)) % 10 = 0) : Step 5 P σ i h' j := by
  have h1 := hc.2; have h2 := hd.2
  have hz := nb_z c b
  refine ⟨by omega, ?_, ?_⟩
  · rcases z_cases c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases z_cases (nb c b) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h2, h4] at hz <;>
      simp at hz <;> omega
  · rw [hd.1, hc.1, pt_nb, add_assoc, E_mod10 h (2 * _ + _), show (2 * (b.val : ℤ) + c.z) % 10 = (h' - h) % 10 by omega, ← E_mod10,
      E_eq, add_sub_cancel]

/-- The start of a search: the three cells, the open ones, and why the open ones are complete. -/
structure Start (thin : Bool) (K todo : List Cell) : Prop where
  small : ∀ c ∈ todo ++ K, Small 2 c
  ne : K ≠ []
  three : K.length = 3
  nodup : K.Nodup ∧ todo.Nodup
  apart : ∀ c ∈ todo, c ∉ K
  full : ∀ c ∈ K, ∀ i, nb c i ∈ todo ++ K ∨ thin = true ∧ (nb c (i - 1) ∈ K ∨ nb c (i + 1) ∈ K)

/-- An animal of `n` cells in which the cells `K` occur, with a search that covers it. -/
theorem animal_bound (A : Animal 5 P σ) {T : ℕ × ℕ} (hT : T.2 ≤ 1000) (h3 : 3 ≤ n) (h14 : n ≤ 14) {thin : Bool}
    {K todo : List Cell} (hs : Start thin K todo) (S : visit thin (L T.1 T.2) (n - 3) (K.map code) (K.map code)
      (todo.map code) ((todo ++ K).map code) = true)
    (i₀ : Fin n) (h : ℤ) (h0 : (h - σ i₀) % 2 = 0) (hK : ∀ c ∈ K, ∃ i, Is P σ (P i₀) h i c)
    (ht : thin = true → ¬ ∃ i h j j', Step 5 P σ i h j ∧ Step 5 P σ i (h + 2) j') : hull2 5 P σ ≤ val T := by
  have start : Is P σ (P i₀) h i₀ ⟨0, 0, 0, 0, false⟩ := ⟨by simp [pt], by simp [Cell.z]; omega⟩
  have ex : ∀ i, ∃ c, Is P σ (P i₀) h i c := fun i => by
    induction A.linked i₀ i with
    | refl => exact ⟨_, start⟩
    | tail _ hs ih =>
      obtain ⟨h', hs⟩ := hs
      obtain ⟨c, hc⟩ := ih
      obtain ⟨b, -, hb⟩ := hc.exists_step hs
      exact ⟨_, hb⟩
  choose f hf using ex
  have finj : Function.Injective f := fun i j hij => OddHulls.A.Animal.inj (by norm_num) A (by rw [(hf i).1, (hf j).1, hij])
  classical
  set X : Finset Cell := Finset.univ.image f
  have hXc : X.card = n := by rw [Finset.card_image_of_injective _ finj, Finset.card_univ, Fintype.card_fin]
  have memX : ∀ {c}, c ∈ X ↔ ∃ i, Is P σ (P i₀) h i c := fun {c} => by
    simp only [X, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi ▸ hf i⟩, fun ⟨i, hi⟩ => ⟨i, (hf i).unique hi⟩⟩
  have conn : Conn X := by
    intro S hSX hne hcl
    refine le_antisymm hSX fun d hd => ?_
    obtain ⟨c, hc⟩ := hne
    obtain ⟨i, hi⟩ := memX.1 (hSX hc)
    obtain ⟨j, hj⟩ := memX.1 hd
    have : ∀ j, f j ∈ S := fun j => by
      induction A.linked i j with
      | refl => rwa [(hf i).unique hi]
      | tail _ hs ih =>
        obtain ⟨h', hs⟩ := hs
        obtain ⟨b, -, hb⟩ := (hf _).exists_step hs
        rw [(hf _).unique hb]
        exact hcl _ ih b (memX.2 ⟨_, hb⟩)
    rw [← (hf j).unique hj]; exact this j
  have thinX : thin = true → Thin X := by
    intro hth c hc b hb hb'
    obtain ⟨i, hi⟩ := memX.1 hc
    obtain ⟨j, hj⟩ := memX.1 hb
    obtain ⟨j', hj'⟩ := memX.1 hb'
    refine ht hth ⟨i, h + (2 * b.val + c.z), j, j', hi.back hj (by ring_nf; simp), hi.back hj' ?_⟩
    have : ((b + 1 : Fin 5).val : ℤ) = (b.val + 1) % 5 := by rw [Fin.val_add]; simp
    omega
  have hKX : ∀ c ∈ K, c ∈ X := fun c hc => memX.2 (hK c hc)
  have hcov := visit_sound hT conn thinX h (n - 3) K K todo (todo ++ K) S (by omega)
    (fun c hc => (hs.small c (by simp [hc])).mono (by omega)) (fun c hc => (hs.small c (by simp [hc])).mono (by omega))
    (fun c hc => (hs.small c hc).mono (by omega)) hs.ne hs.nodup.1 (by rw [hs.three, hXc]; omega) hKX hs.nodup.2
    (fun c hc => ⟨hs.apart c hc, by simp [hc]⟩) (fun c hc => by simp [hc])
    (fun c _ hc => (List.mem_append.1 hc).symm) (fun c hc i hi => by
      rcases hs.full c hc i with h | ⟨hth, h | h⟩
      · exact h
      · have := thinX hth c (hKX c hc) (i - 1) (hKX _ h)
        rw [sub_add_cancel] at this; exact absurd hi this
      · exact absurd (hKX _ h) (thinX hth c (hKX c hc) i hi))
  refine le_trans ?_ hcov
  have sub : hull 5 P σ ⊆ (fun x => P i₀ + x) '' shape h (X : Set Cell) := by
    refine convexHull_min (iUnion_subset fun i => ?_) ((convex_convexHull ℝ _).translate _)
    refine convexHull_min ?_ ((convex_convexHull ℝ _).translate _)
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨pt h (f i) + rad 5 • unit (j * ang 5), subset_convexHull ℝ _ (mem_iUnion₂.2 ⟨f i, by simp [X], ?_⟩), ?_⟩
    · exact subset_convexHull ℝ _ ⟨j, by have := (hf i).2; omega, rfl⟩
    · simp only; rw [(hf i).1, add_assoc]
  have fin : volume ((fun x => P i₀ + x) '' shape h (X : Set Cell)) ≠ ⊤ := by
    rw [image_add_left, measure_preimage_add]
    have := (X.finite_toSet.image (pt h)).isCompact_convexHull ℝ
    exact ((measure_mono (shape_deca h X)).trans_lt (this.add (deca_basic h).1).measure_lt_top).ne
  have := measureReal_mono sub fin
  have e : volume.real ((fun x => P i₀ + x) '' shape h (X : Set Cell)) = volume.real (shape h (X : Set Cell)) := by
    rw [image_add_left, Measure.real, measure_preimage_add]; rfl
  unfold hull2; linarith

/-! ### The two starts -/

def nearK : List Cell := [⟨0, 0, 0, 0, false⟩, ⟨1, 0, 0, 0, true⟩, ⟨0, 0, 1, 0, true⟩]
def nearT : List Cell := [⟨-1, 1, -1, 1, true⟩, ⟨0, -1, 0, 0, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨1, 1, 0, 0, false⟩,
  ⟨1, 0, 0, 1, false⟩, ⟨1, 0, -1, 0, false⟩, ⟨2, -1, 1, -1, false⟩, ⟨0, 1, 1, 0, false⟩, ⟨0, 0, 1, 1, false⟩,
  ⟨-1, 0, 1, 0, false⟩, ⟨1, -1, 2, -1, false⟩]
def farK : List Cell := [⟨0, 0, 0, 0, false⟩, ⟨1, 0, 0, 0, true⟩, ⟨-1, 1, -1, 1, true⟩]
def farT : List Cell := [⟨1, 1, 0, 0, false⟩, ⟨2, -1, 1, -1, false⟩, ⟨-1, 1, -1, 2, false⟩, ⟨-2, 1, -1, 1, false⟩]

theorem near_start : Start false nearK nearT :=
  ⟨by unfold Small; decide, by decide, by decide, by decide, by decide, by decide⟩
theorem far_start : Start true farK farT :=
  ⟨by unfold Small; decide, by decide, by decide, by decide, by decide, by decide⟩

theorem runs {n : ℕ} (h4 : 4 ≤ n) (h14 : n ≤ 14) :
    visit false (L (T n).1 (T n).2) (n - 3) (nearK.map code) (nearK.map code) (nearT.map code) ((nearT ++ nearK).map code) = true ∧
    visit true (L (T n).1 (T n).2) (n - 3) (farK.map code) (farK.map code) (farT.map code) ((farT ++ farK).map code) = true := by
  have e1 : nearK.map code = near := by decide
  have e2 : nearT.map code = nearTodo := by decide
  have e3 : farK.map code = far := by decide
  have e4 : farT.map code = farTodo := by decide
  rw [List.map_append, List.map_append, e1, e2, e3, e4]
  have key : ∀ thin, run thin n = true → visit thin (L (T n).1 (T n).2) (n - 3) (cond thin far near) (cond thin far near)
      (cond thin farTodo nearTodo) (cond thin farTodo nearTodo ++ cond thin far near) = true := fun thin H => by
    simpa only [run, force_eq, app_eq, List.append_nil, Nat.sub_eq] using H
  interval_cases n
  exacts [⟨key _ near4, key _ far4⟩, ⟨key _ near5, key _ far5⟩, ⟨key _ near6, key _ far6⟩, ⟨key _ near7, key _ far7⟩,
    ⟨key _ near8, key _ far8⟩, ⟨key _ near9, key _ far9⟩, ⟨key _ near10, key _ far10⟩, ⟨key _ near11, key _ far11⟩,
    ⟨key _ near12, key _ far12⟩, ⟨key _ near13, key _ far13⟩, ⟨key _ near14, far14⟩]

theorem val_five {n : ℕ} (h4 : 4 ≤ n) (h14 : n ≤ 14) : val (T n) = five n := by
  have e : ∀ u v : ℕ, val (u, v) = ((u : ℤ) : ℝ) * sin (π / 5) + ((v : ℤ) : ℝ) * sin (2 * π / 5) := fun u v => by
    rw [show 2 * π / 5 = 2 * t by unfold t; ring, sin_two, val]; simp only [s1, t]; push_cast; ring
  interval_cases n <;> rw [T, e] <;> rfl

theorem step_mod {h h' : ℤ} {i j : Fin n} (H : Step 5 P σ i h j) (e : (h' - h) % 10 = 0) : Step 5 P σ i h' j := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨by omega, h2, ?_⟩
  have := E_mod10 0 h; have h4 := E_mod10 0 h'
  rw [show h' % 10 = h % 10 by omega, ← this, E_eq, E_eq, zero_add, zero_add] at h4
  rw [h3, h4]

/-- **All arrangements of 4 to 14 pentagons.** -/
theorem small_n (h4 : 4 ≤ n) (h14 : n ≤ 14) (A : Animal 5 P σ) : hull2 5 P σ ≤ five n := by
  have T2 : (T n).2 ≤ 1000 := by interval_cases n <;> decide
  rw [← val_five h4 h14]
  obtain ⟨r1, r2⟩ := runs h4 h14
  have start : ∀ {i h}, (h - σ i) % 2 = 0 → Is P σ (P i) h i ⟨0, 0, 0, 0, false⟩ := fun hh =>
    ⟨by simp [pt], by simp [Cell.z]; omega⟩
  by_cases hQ : ∃ i h j j', Step 5 P σ i h j ∧ Step 5 P σ i (h + 2) j'
  · obtain ⟨i, h, j, j', s1, s2⟩ := hQ
    have st := start s1.1
    refine animal_bound A T2 (by omega) h14 near_start r1 i h s1.1 ?_ (by simp)
    simp only [nearK, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl)
    · exact ⟨i, st⟩
    · exact ⟨j, st.step s1 0 (by simp [Cell.z])⟩
    · exact ⟨j', st.step s2 1 (by simp [Cell.z])⟩
  · have two : ∃ i h h' j j', Step 5 P σ i h j ∧ Step 5 P σ i h' j' ∧ j ≠ j' := by
      by_contra hcon
      push Not at hcon
      have o5 : Odd 5 := by decide
      let i : Fin n := ⟨0, by omega⟩
      have hi : ∃ h j, Step 5 P σ i h j := by
        rcases (A.linked i ⟨1, by omega⟩).cases_head with h | ⟨j, ⟨h, hs⟩, -⟩
        · simp [i] at h
        · exact ⟨h, j, hs⟩
      obtain ⟨h, j, hs⟩ := hi
      have all : ∀ l, l = i ∨ l = j := fun l => by
        induction A.linked i l with
        | refl => exact .inl rfl
        | tail _ hs' ih =>
          obtain ⟨h', hs'⟩ := hs'
          rcases ih with rfl | rfl
          · exact .inr (hcon _ _ _ _ _ hs' hs)
          · exact .inl (hcon _ _ _ _ _ hs' (OddHulls.A.Step.symm (by norm_num) o5 hs))
      have h0 := all ⟨0, by omega⟩; have h1 := all ⟨1, by omega⟩; have h2 := all ⟨2, by omega⟩
      simp only [i, Fin.ext_iff] at h0 h1 h2; omega
    have done : ∀ i h j j', Step 5 P σ i h j → Step 5 P σ i (h + 4) j' → hull2 5 P σ ≤ val (T n) := by
      intro i h j j' s1 s2
      have st := start s1.1
      refine animal_bound A T2 (by omega) h14 far_start r2 i h s1.1 ?_ (fun _ => hQ)
      simp only [farK, List.mem_cons, List.not_mem_nil, or_false]
      rintro c (rfl | rfl | rfl)
      · exact ⟨i, st⟩
      · exact ⟨j, st.step s1 0 (by simp [Cell.z])⟩
      · exact ⟨j', st.step s2 2 (by simp [Cell.z])⟩
    obtain ⟨i, h, h', j, j', s1, s2, hne⟩ := two
    have p1 := s1.1; have p2 := s2.1
    have cases : (h' - h) % 10 = 0 ∨ (h' - h) % 10 = 2 ∨ (h' - h) % 10 = 4 ∨ (h' - h) % 10 = 6 ∨ (h' - h) % 10 = 8 := by omega
    rcases cases with e | e | e | e | e
    · have := step_mod s1 e
      exact absurd (OddHulls.A.Animal.inj (by norm_num) A (by rw [this.2.2, s2.2.2])) hne
    · exact absurd ⟨i, h, j, j', s1, step_mod s2 (by omega)⟩ hQ
    · exact done i h j j' s1 (step_mod s2 (by omega))
    · exact done i h' j' j s2 (step_mod s1 (by omega))
    · exact absurd ⟨i, h', j', j, s2, step_mod s1 (by omega)⟩ hQ

end OddHulls.D
