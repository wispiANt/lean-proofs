module

public import SarvateZhang.Defs

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang
namespace GapPartition

/-- Unordered pair equality, on ordered representatives. -/
def Edge {V : Type*} (a b x y : V) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

instance {V : Type*} [DecidableEq V] (a b x y : V) : Decidable (Edge a b x y) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

structure Triangle (V : Type*) where
  a : V
  b : V
  c : V

def Triangle.Valid {V : Type*} (t : Triangle V) : Prop :=
  t.a ≠ t.b ∧ t.b ≠ t.c ∧ t.c ≠ t.a

def Triangle.Has {V : Type*} (t : Triangle V) (x y : V) : Prop :=
  Edge t.a t.b x y ∨ Edge t.b t.c x y ∨ Edge t.c t.a x y

instance {V : Type*} [DecidableEq V] (t : Triangle V) : Decidable t.Valid :=
  inferInstanceAs (Decidable ((_ ∧ _ ∧ _)))
instance {V : Type*} [DecidableEq V] (t : Triangle V) (x y : V) : Decidable (t.Has x y) :=
  inferInstanceAs (Decidable ((_ ∨ _ ∨ _)))

/-- Every noncenter vertex has a unique neighbor. The center has exactly the displayed
three distinct leaves, so all other vertices are paired among themselves. -/
def FactorAt {V : Type*} (F : V → V → Prop) (a b d e : V) : Prop :=
  (∀ x y, F x y → F y x) ∧ (∀ x, ¬ F x x) ∧
  b ≠ d ∧ d ≠ e ∧ e ≠ b ∧
  (∀ y, F a y ↔ y = b ∨ y = d ∨ y = e) ∧
  ∀ x, x ≠ a → ∃! y, F x y

def Factor {V : Type*} (F : V → V → Prop) : Prop :=
  ∃ a b d e, FactorAt F a b d e

instance {V : Type*} [Fintype V] [DecidableEq V] (F : V → V → Prop)
    [DecidableRel F] (a b d e : V) : Decidable (FactorAt F a b d e) := by
  unfold FactorAt ExistsUnique
  infer_instance

/-- Every pair has exactly one owner: a group factor or an indexed triangle. -/
def Covers {C T V : Type*} (F : C → V → V → Prop) (tri : T → Triangle V) : Prop :=
  ∀ x y, x ≠ y → ∃! i : C ⊕ T, Sum.elim (fun c => F c x y) (fun t => (tri t).Has x y) i

def NewPairs (C V : Type*) : Prop :=
  ∃ (q : ℕ) (F : C → V → V → Prop) (tri : Fin q → Triangle V),
    (∀ c, Factor (F c)) ∧ (∀ t, (tri t).Valid) ∧ Covers F tri

private lemma pack {C T V : Type*} [Fintype T] (F : C → V → V → Prop)
    (tri : T → Triangle V) (hf : ∀ c, Factor (F c))
    (ht : ∀ t, (tri t).Valid) (hc : Covers F tri) : NewPairs C V := by
  classical
  let e := (Fintype.equivFin T).symm
  refine ⟨_, F, tri ∘ e, hf, fun t => ht (e t), ?_⟩
  intro x y hxy
  let f := Equiv.sumCongr (Equiv.refl C) e
  obtain ⟨i, hi, hu⟩ := hc x y hxy
  have h (j) : Sum.elim (fun c => F c x y) (fun t => ((tri ∘ e) t).Has x y) j =
      Sum.elim (fun c => F c x y) (fun t => (tri t).Has x y) (f j) := by cases j <;> rfl
  refine ⟨f.symm i, ?_, fun j hj => f.injective ?_⟩
  · simpa only [h, Equiv.apply_symm_apply] using hi
  · rw [Equiv.apply_symm_apply]
    exact hu _ (Eq.mp (h j) hj)

section Reserve
variable {A : Type*} [AddCommGroup A]

/-- Midpoint factors on the finite points, with the seven holes joined to the extra labels. -/
def Base (a : Fin 7 → A) (c : A) : A ⊕ Fin 7 → A ⊕ Fin 7 → Prop
  | .inl x, .inl y => x + y = c + c ∧ ∀ i, x ≠ c + a i
  | .inl x, .inr i => x = c + a i
  | .inr i, .inl x => x = c + a i
  | .inr _, .inr _ => False

instance [DecidableEq A] (a : Fin 7 → A) (c : A) : DecidableRel (Base a c) := by
  intro x y
  cases x <;> cases y <;> unfold Base <;> infer_instance

lemma base_symm (a : Fin 7 → A) (ha : ∀ i, ∃ j, a j = -a i) (c : A)
    {x y} (h : Base a c x y) : Base a c y x := by
  cases x <;> cases y
  case inl.inl x y =>
    obtain ⟨hs, hn⟩ := h
    refine ⟨by rwa [add_comm y x], fun i hi => ?_⟩
    obtain ⟨j, hj⟩ := ha i
    apply hn j
    calc
      x = (x + y) - y := by abel
      _ = c + a j := by rw [hs, hi, hj]; abel
  all_goals exact h

/-- Each completed color is a perfect matching. -/
lemma base_matching (a : Fin 7 → A) (h0 : a 0 = 0) (ha : Function.Injective a)
    (hs : ∀ i, ∃ j, a j = -a i)
    (hd : Function.Injective (fun z : A => z + z)) (c : A) :
    (∀ x y, Base a c x y → Base a c y x) ∧
    (∀ x, ¬ Base a c x x) ∧ (∀ x, ∃! y, Base a c x y) := by
  classical
  refine ⟨fun _ _ => base_symm a hs c, ?_, ?_⟩
  · rintro (x | i) hx
    · obtain ⟨he, hn⟩ := hx
      exact hn 0 (by rw [h0, add_zero]; exact hd he)
    · exact hx
  · rintro (x | i)
    · by_cases h : ∃ i, x = c + a i
      · obtain ⟨i, hi⟩ := h
        refine ⟨.inr i, hi, ?_⟩
        rintro (y | j) hj
        · exact ((show _ ∧ _ from hj).2 i hi).elim
        · exact congrArg Sum.inr (ha (add_left_cancel ((show x = c + a j from hj).symm.trans hi)))
      · have hn : ∀ i, x ≠ c + a i := fun i hi => h ⟨i, hi⟩
        refine ⟨.inl (c + c - x), ⟨by abel, hn⟩, ?_⟩
        rintro (y | j) hj
        · have he : x + y = c + c := (show _ ∧ _ from hj).1
          exact congrArg Sum.inl (eq_sub_of_add_eq (by rwa [add_comm]))
        · exact (hn j hj).elim
    · refine ⟨.inl (c + a i), rfl, ?_⟩
      rintro (y | j) hj
      · exact congrArg Sum.inl (show y = c + a i from hj)
      · exact hj.elim

lemma base_extra (a : Fin 7 → A) (x : A) (i : Fin 7) :
    ∃! c, Base a c (.inl x) (.inr i) := by
  refine ⟨x - a i, (sub_add_cancel _ _).symm, fun c hc => ?_⟩
  exact eq_sub_of_add_eq (show x = c + a i from hc).symm

lemma base_finite (a : Fin 7 → A) (mid : A → A → A)
    (hm : ∀ x y, mid x y + mid x y = x + y)
    (hd : Function.Injective (fun z : A => z + z)) {x y c : A} :
    Base a c (.inl x) (.inl y) ↔ c = mid x y ∧ ∀ i, x - y ≠ a i + a i := by
  change (x + y = c + c ∧ ∀ i, x ≠ c + a i) ↔ _
  have he : x + y = c + c ↔ c = mid x y := by
    rw [← hm x y]; exact ⟨fun h => hd h.symm, fun h => by rw [h]⟩
  rw [he]
  refine and_congr_right fun hc => forall_congr' fun i => not_congr ?_
  have hmid : x + y = c + c := he.mpr hc
  constructor
  · intro hx
    have hy : y = c - a i := by
      apply add_left_cancel (a := x)
      conv_lhs => rw [hmid]
      rw [hx]; abel
    rw [hx, hy]; abel
  · intro h
    apply hd
    calc
      x + x = (x + y) + (x - y) := by abel
      _ = (c + a i) + (c + a i) := by rw [hmid, h]; abel

end Reserve

/-- Switch a shortcut into the two edges of its path. -/
def Switch {V : Type*} (M : V → V → Prop) (a b d x y : V) : Prop :=
  (M x y ∧ ¬ Edge b d x y) ∨ Edge a b x y ∨ Edge a d x y

instance {V : Type*} [DecidableEq V] (M : V → V → Prop) [DecidableRel M]
    (a b d : V) : DecidableRel (Switch M a b d) := by
  intro x y
  unfold Switch
  infer_instance

lemma switch_factor {V : Type*} (M : V → V → Prop)
    (hs : ∀ x y, M x y → M y x) (hl : ∀ x, ¬ M x x) (hu : ∀ x, ∃! y, M x y)
    {a b d : V} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hb : M b d) :
    Factor (Switch M a b d) := by
  obtain ⟨e, he, heu⟩ := hu a
  have hdb := hs _ _ hb
  have heb : e ≠ b := fun h => had ((hu b).unique (hs _ _ (h ▸ he)) hb)
  have hed : e ≠ d := fun h => hab ((hu d).unique (hs _ _ (h ▸ he)) hdb)
  refine ⟨a, b, d, e, ?_, ?_, hbd, hed.symm, heb, ?_, ?_⟩
  · unfold Switch Edge
    grind
  · unfold Switch Edge
    grind
  · intro y
    simp [Switch, Edge, hab, had]
    grind
  · intro x hxa
    by_cases hxb : x = b
    · subst x
      refine ⟨a, Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩)), ?_⟩
      have hbu : ∀ y, M b y → y = d := fun _ hy => (hu b).unique hy hb
      simp [Switch, Edge, hab.symm, hbd]
      grind
    by_cases hxd : x = d
    · subst x
      refine ⟨a, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
      have hdu : ∀ y, M d y → y = b := fun _ hy => (hu d).unique hy hdb
      simp [Switch, Edge, had.symm, hbd.symm]
      grind
    simpa [Switch, Edge, hxa, hxb, hxd] using hu x


lemma split_left {C T : Type*} {P : C → Prop} {Q : T → Prop}
    (hp : ∃! c, P c) (hq : ∀ t, ¬ Q t) : ∃! i, Sum.elim P Q i := by
  obtain ⟨c, hc, hu⟩ := hp
  exact ⟨.inl c, hc, fun i hi => by
    cases i with
    | inl j => exact congrArg Sum.inl (hu j hi)
    | inr j => exact (hq j hi).elim⟩

lemma split_right {C T : Type*} {P : C → Prop} {Q : T → Prop}
    (hp : ∀ c, ¬ P c) (hq : ∃! t, Q t) : ∃! i, Sum.elim P Q i := by
  obtain ⟨t, ht, hu⟩ := hq
  exact ⟨.inr t, ht, fun i hi => by
    cases i with
    | inl j => exact (hp j hi).elim
    | inr j => exact congrArg Sum.inr (hu j hi)⟩

/-- On an uncolored pair, only the added paths can contribute. On an initially colored
pair, the unique original owner survives unless its shortcut is the pair. -/
lemma simultaneous {C V : Type*} (M : C → V → V → Prop) (a b d : C → V)
    {x y : V}
    (hs : ∀ c, Edge (b c) (d c) x y → M c x y)
    (hu : ∀ i j, M i x y → M j x y → i = j) (c : C) :
    (Switch (M c) (a c) (b c) (d c) x y ↔
      (M c x y ∧ ¬ ∃ j, Edge (b j) (d j) x y) ∨
        Edge (a c) (b c) x y ∨ Edge (a c) (d c) x y) := by
  unfold Switch
  constructor
  · rintro (⟨hm, hn⟩ | h)
    · exact Or.inl ⟨hm, fun ⟨j, hj⟩ => hn (hu j c (hs j hj) hm ▸ hj)⟩
    · exact Or.inr h
  · rintro (⟨hm, hn⟩ | h)
    · exact Or.inl ⟨hm, fun hc => hn ⟨c, hc⟩⟩
    · exact Or.inr h

/-- The seven translates of the base triangle on the extra labels. -/
def fano (i : Fin 7) : Triangle (Fin 7) := ⟨i, i + 1, i + 3⟩

lemma fano_valid : ∀ i, (fano i).Valid := by decide +kernel

lemma fano_cover : ∀ x y : Fin 7, x ≠ y → ∃! t, (fano t).Has x y := by
  unfold ExistsUnique
  decide +kernel

private def a9 (i : Fin 7) : ZMod 9 := 5 * (![0, 1, 8, 2, 7, 4, 5] : Fin 7 → ZMod 9) i
private def center9 (c : ZMod 9) : ZMod 9 := ((c.val % 3 + 2) % 3 + 3 * (c.val / 3) : ℕ)
private def factor9 (c : ZMod 9) : ZMod 9 ⊕ Fin 7 → ZMod 9 ⊕ Fin 7 → Prop :=
  Switch (Base a9 c) (.inl (center9 c)) (.inl (c + 3)) (.inl (c + 6))
private instance (c : ZMod 9) : DecidableRel (factor9 c) :=
  inferInstanceAs (DecidableRel (Switch _ _ _ _))

private def tri9 (t : Fin 6 ⊕ Fin 7) : Triangle (ZMod 9 ⊕ Fin 7) :=
  match t with
  | .inl i =>
    if i.val < 3 then ⟨.inl i.val, .inl (i.val + 3), .inl (i.val + 6)⟩
    else ⟨.inl (3 * (i.val - 3)), .inl (3 * (i.val - 3) + 1), .inl (3 * (i.val - 3) + 2)⟩
  | .inr i => ⟨.inr (fano i).a, .inr (fano i).b, .inr (fano i).c⟩

private lemma factor9_at : ∀ c : ZMod 9,
    FactorAt (factor9 c) (.inl (center9 c)) (.inl (c + 3)) (.inl (c + 6))
      (.inr (if c.val % 3 = 0 then 5 else 4)) := by
  decide +kernel

private lemma tri9_valid : ∀ t, (tri9 t).Valid := by decide +kernel


private instance (x y : ZMod 9 ⊕ Fin 7) (i : ZMod 9 ⊕ (Fin 6 ⊕ Fin 7)) :
    Decidable (Sum.elim (fun c => factor9 c x y) (fun t => (tri9 t).Has x y) i) :=
  match i with
  | .inl _ => inferInstanceAs (Decidable (factor9 _ _ _))
  | .inr _ => inferInstanceAs (Decidable ((tri9 _).Has _ _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma cover9 : Covers factor9 tri9 := by
  unfold Covers ExistsUnique
  decide +kernel

/-- The nine explicitly listed residue-class switches and thirteen triangles. -/
theorem partition9 : NewPairs (ZMod 9) (ZMod 9 ⊕ Fin 7) :=
  pack factor9 tri9 (fun c => ⟨_, _, _, _, factor9_at c⟩) tri9_valid cover9


section Large

abbrev Cyc (h : ℕ) := ZMod (3 * h)

private def residue (h : ℕ) : Cyc h →+* ZMod 3 :=
  ZMod.castHom (dvd_mul_right 3 h) _

private lemma residue_cases {h : ℕ} (x : Cyc h) :
    residue h x = 0 ∨ residue h x = 1 ∨ residue h x = 2 :=
  (by decide : ∀ r : ZMod 3, r = 0 ∨ r = 1 ∨ r = 2) _

private lemma small_inj {h : ℕ} (hh : 5 ≤ h) {u v : ℤ}
    (hu : - (h : ℤ) ≤ u ∧ u ≤ h) (hv : - (h : ℤ) ≤ v ∧ v ≤ h)
    (he : (u : Cyc h) = (v : Cyc h)) : u = v := by
  have e : ((u + h : ℤ) : Cyc h) = ((v + h : ℤ) : Cyc h) := by push_cast; rw [he]
  rw [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt, Int.emod_eq_of_lt] at e <;> omega

private def delta (h : ℕ) : Fin 7 → ℤ := ![0, 1, -1, 3, -3, h, - (h : ℤ)]

private lemma delta_bounds (h : ℕ) (hh : 5 ≤ h) (i : Fin 7) :
    - (h : ℤ) ≤ delta h i ∧ delta h i ≤ h := by
  fin_cases i <;> simp [delta] <;> omega

private lemma delta_inj (h : ℕ) (hh : 5 ≤ h) : Function.Injective (delta h) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp [delta] at e ⊢ <;> omega

private def half (h : ℕ) : Cyc h := ((3 * h + 1) / 2 : ℕ)

private lemma half_spec {h : ℕ} (ho : h % 2 = 1) : half h + half h = 1 := by
  unfold half
  rw [← Nat.cast_add, show (3*h+1)/2 + (3*h+1)/2 = 3*h+1 by omega,
    Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma double_inj {h : ℕ} (ho : h % 2 = 1) :
    Function.Injective (fun x : Cyc h => x + x) := by
  intro x y e
  have q (z : Cyc h) : (z + z) * half h = z := by rw [add_mul, ← mul_add, half_spec ho, mul_one]
  exact (q x).symm.trans ((congrArg (fun z => z * half h) e).trans (q y))

private def offsets (h : ℕ) (i : Fin 7) : Cyc h := (delta h i : Cyc h) * half h

private lemma offsets_double {h : ℕ} (ho : h % 2 = 1) (i : Fin 7) :
    offsets h i + offsets h i = (delta h i : Cyc h) := by
  simp only [offsets, ← mul_add, half_spec ho, mul_one]

private lemma offsets_symm {h : ℕ} (i : Fin 7) : ∃ j, offsets h j = - offsets h i := by
  fin_cases i
  · exact ⟨0, by simp [offsets, delta]⟩
  · exact ⟨2, by simp [offsets, delta]⟩
  · exact ⟨1, by simp [offsets, delta]⟩
  · exact ⟨4, by simp [offsets, delta]⟩
  · exact ⟨3, by simp [offsets, delta]⟩
  · exact ⟨6, by simp [offsets, delta]⟩
  · exact ⟨5, by simp [offsets, delta]⟩

private lemma offsets_inj {h : ℕ} (hh : 5 ≤ h) (ho : h % 2 = 1) :
    Function.Injective (offsets h) := by
  intro i j e
  apply delta_inj h hh
  apply small_inj hh (delta_bounds h hh i) (delta_bounds h hh j)
  simpa only [offsets_double ho] using congrArg (fun z : Cyc h => z + z) e

private def Diff {A : Type*} [AddCommGroup A] (d x y : A) : Prop := y - x = d ∨ x - y = d

private lemma overlap {h : ℕ} (hh : 5 ≤ h) {u v : ℤ}
    (hu : -(h : ℤ) ≤ u ∧ u ≤ h) (hv : -(h : ℤ) ≤ v ∧ v ≤ h)
    {x y : Cyc h} (p : Diff (u : Cyc h) x y) (q : Diff (v : Cyc h) x y) :
    u = v ∨ u = -v := by
  have same (z : Cyc h) (p : z = (u : Cyc h)) (q : z = (v : Cyc h)) :=
    small_inj hh hu hv (p.symm.trans q)
  have opp (z : Cyc h) (p : z = (u : Cyc h)) (q : -z = (v : Cyc h)) : u = -v := by
    apply small_inj hh hu (by omega)
    rw [Int.cast_neg, ← q, neg_neg, p]
  rcases p with p | p <;> rcases q with q | q
  · exact Or.inl (same _ p q)
  · exact Or.inr (opp _ p (by simpa using q))
  · exact Or.inr (opp _ p (by simpa using q))
  · exact Or.inl (same _ p q)

private def reserve {h : ℕ} (x y : Cyc h) : Prop :=
  Diff 1 x y ∨ Diff 3 x y ∨ Diff (h : Cyc h) x y

private lemma reserve_iff {h : ℕ} (ho : h % 2 = 1) {x y : Cyc h} (hne : x ≠ y) :
    reserve x y ↔ ∃ i, x - y = offsets h i + offsets h i := by
  simp only [offsets_double ho]
  have flip (d : Cyc h) : y - x = d ↔ x - y = -d := by
    rw [← neg_sub y x, neg_inj]
  constructor
  · intro hr
    rcases hr with (h1 | h1) | (h3 | h3) | (hh | hh)
    · exact ⟨2, by simpa [delta] using (flip _).mp h1⟩
    · exact ⟨1, by simpa [delta] using h1⟩
    · exact ⟨4, by simpa [delta] using (flip _).mp h3⟩
    · exact ⟨3, by simpa [delta] using h3⟩
    · exact ⟨6, by simpa [delta] using (flip _).mp hh⟩
    · exact ⟨5, by simpa [delta] using hh⟩
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp [delta] at hi
    · exact (hne (sub_eq_zero.mp hi)).elim
    · exact Or.inl (Or.inr hi)
    · exact Or.inl (Or.inl ((flip _).mpr hi))
    · exact Or.inr (Or.inl (Or.inr hi))
    · exact Or.inr (Or.inl (Or.inl ((flip _).mpr hi)))
    · exact Or.inr (Or.inr (Or.inr hi))
    · exact Or.inr (Or.inr (Or.inl ((flip _).mpr hi)))

private def mid {h : ℕ} (x y : Cyc h) : Cyc h := (x + y) * half h

private lemma base_large {h : ℕ} (ho : h % 2 = 1) {c x y : Cyc h} (hne : x ≠ y) :
    Base (offsets h) c (.inl x) (.inl y) ↔ c = mid x y ∧ ¬ reserve x y := by
  rw [base_finite (offsets h) mid (fun x y => by simp [mid, ← mul_add, half_spec ho])
    (double_inj ho), reserve_iff ho hne, not_exists]

private lemma arc_iff {A : Type*} [AddCommGroup A] {d x y : A} :
    Diff d x y ↔ ∃ u, Edge u (u + d) x y := by
  constructor
  · rintro (h | h)
    · exact ⟨x, Or.inl ⟨rfl, (eq_add_of_sub_eq h).trans (add_comm _ _)⟩⟩
    · exact ⟨y, Or.inr ⟨(eq_add_of_sub_eq h).trans (add_comm _ _), rfl⟩⟩
  · rintro ⟨u, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> [left; right] <;> abel

private lemma arc_unique {A : Type*} [AddCommGroup A] {d u v x y : A}
    (hn : d ≠ -d) (hu : Edge u (u + d) x y) (hv : Edge v (v + d) x y) : u = v := by
  have hb (e : u = v + d) (f : u + d = v) : False := by
    apply hn
    calc d = (u + d) - u := by abel
         _ = v - (v + d) := by rw [f, e]
         _ = -d := by abel
  unfold Edge at hu hv
  grind

private lemma edge_shift {A : Type*} [AddCommGroup A] {d u x y : A}
    (he : Edge u (u + d) x y) : Diff d x y := arc_iff.mpr ⟨u, he⟩


private lemma diff_disjoint {h : ℕ} (hh : 5 ≤ h) {u v : ℤ}
    (hu : -(h : ℤ) ≤ u ∧ u ≤ h) (hv : -(h : ℤ) ≤ v ∧ v ≤ h)
    (hn : u ≠ v ∧ u ≠ -v) {x y : Cyc h} (p : Diff (u : Cyc h) x y) :
    ¬ Diff (v : Cyc h) x y := fun q => (overlap hh hu hv p q).elim hn.1 hn.2

private lemma edge_swap {V : Type*} {a b x y : V} : Edge a b x y ↔ Edge b a x y := by
  unfold Edge; rw [or_comm]

private lemma edge_rev {V : Type*} {a b x y : V} : Edge a b x y ↔ Edge a b y x := by
  unfold Edge; grind

private lemma edge_map {V W : Type*} {f : V → W} (hf : Function.Injective f)
    {a b x y : V} : Edge (f a) (f b) (f x) (f y) ↔ Edge a b x y := by
  simp [Edge, hf.eq_iff]

private def center {h : ℕ} (c : Cyc h) := if residue h c = 1 then c - 1 else c + 2
private def left {h : ℕ} (c : Cyc h) := if residue h c = 1 then c + 2 else c + 1
private def right {h : ℕ} (c : Cyc h) := if residue h c = 1 then c - 2 else c - 1
private def start1 {h : ℕ} (c : Cyc h) := if residue h c = 1 then c - 2 else c + 1
private def path {h : ℕ} (c x y : Cyc h) :=
  Edge (center c) (left c) x y ∨ Edge (center c) (right c) x y
private def shortcut {h : ℕ} (c x y : Cyc h) := Edge (left c) (right c) x y

private lemma path_arcs {h : ℕ} (c x y : Cyc h) : path c x y ↔
    Edge (start1 c) (start1 c + 1) x y ∨ Edge (c - 1) (c - 1 + 3) x y := by
  by_cases hc : residue h c = 1 <;> simp only [path, center, left, right, start1, hc, ite_true, ite_false]
  · rw [show c - 2 + 1 = c - 1 by ring, show c - 1 + 3 = c + 2 by ring,
      @edge_swap _ (c - 2), or_comm]
  · rw [show c + 1 + 1 = c + 2 by ring, show c - 1 + 3 = c + 2 by ring]
    exact or_congr edge_swap edge_swap

private lemma start1_bij {h : ℕ} : Function.Bijective (@start1 h) := by
  let inv (u : Cyc h) := if residue h u = 2 then u + 2 else u - 1
  have ne01 : (0 : ZMod 3) ≠ 1 := by decide
  have ne21 : (2 : ZMod 3) ≠ 1 := by decide
  have ne02 : (0 : ZMod 3) ≠ 2 := by decide
  have ne12 : (1 : ZMod 3) ≠ 2 := by decide
  have hr1 : ∀ c : Cyc h, residue h (start1 c) = 2 ↔ residue h c = 1 := by
    intro c
    rcases residue_cases c with hc | hc | hc
    · rw [start1, ite_eq_right (by rw [hc]; exact ne01), map_add, map_one, hc]; decide
    · rw [start1, ite_eq_left hc, map_sub, map_ofNat, hc]; decide
    · rw [start1, ite_eq_right (by rw [hc]; exact ne21), map_add, map_one, hc]; decide
  have hr2 : ∀ u : Cyc h, residue h (inv u) = 1 ↔ residue h u = 2 := by
    intro u
    rcases residue_cases u with hu | hu | hu
    · have e : residue h u ≠ 2 := by rw [hu]; exact ne02
      dsimp only [inv]; rw [ite_eq_right e, map_sub, map_one, hu]; decide
    · have e : residue h u ≠ 2 := by rw [hu]; exact ne12
      dsimp only [inv]; rw [ite_eq_right e, map_sub, map_one, hu]; decide
    · dsimp only [inv]; rw [ite_eq_left hu, map_add, map_ofNat, hu]; decide
  have hl : Function.LeftInverse inv (@start1 h) := by
    intro c
    change (if residue h (start1 c) = 2 then start1 c + 2 else start1 c - 1) = c
    rw [if_congr (hr1 c) rfl rfl]
    unfold start1
    split <;> ring
  have hr : Function.RightInverse inv (@start1 h) := by
    intro u
    change (if residue h (inv u) = 1 then inv u - 2 else inv u + 1) = u
    rw [if_congr (hr2 u) rfl rfl]
    unfold inv
    split <;> ring
  exact ⟨hl.injective, hr.surjective⟩

private lemma path_diff {h : ℕ} {c x y : Cyc h} (hp : path c x y) :
    Diff 1 x y ∨ Diff 3 x y := (path_arcs c x y).mp hp |>.imp edge_shift edge_shift

private lemma path_cover {h : ℕ} (hh : 5 ≤ h) {x y : Cyc h}
    (hd : Diff 1 x y ∨ Diff 3 x y) : ∃! c, path c x y := by
  have disj (p : Diff (1 : Cyc h) x y) : ¬ Diff 3 x y :=
    by simpa using diff_disjoint hh (u := 1) (v := 3) (by omega) (by omega) (by omega) (by simpa using p)
  have signs (i : ℤ) (hi : i = 1 ∨ i = 3) : (i : Cyc h) ≠ -(i : Cyc h) := by
    intro e
    have hh' : -(h : ℤ) ≤ i ∧ i ≤ h := by omega
    have := small_inj hh hh' (v := -i) (by omega) (by simpa using e)
    omega
  rcases hd with hd | hd
  · obtain ⟨u, hu⟩ := arc_iff.mp hd
    obtain ⟨c, hc⟩ := start1_bij.surjective u
    refine ⟨c, (path_arcs c x y).mpr (Or.inl (by simpa [hc] using hu)), fun j hj => ?_⟩
    rcases (path_arcs j x y).mp hj with hj | hj
    · exact start1_bij.injective ((arc_unique (show (1 : Cyc h) ≠ -1 by simpa using signs 1 (by simp)) hj hu).trans hc.symm)
    · exact (disj hd (edge_shift hj)).elim
  · obtain ⟨u, hu⟩ := arc_iff.mp hd
    refine ⟨u + 1, (path_arcs _ x y).mpr (Or.inr (by simpa using hu)), fun j hj => ?_⟩
    rcases (path_arcs j x y).mp hj with hj | hj
    · exact (disj (edge_shift hj) hd).elim
    · exact eq_add_of_sub_eq (arc_unique (show (3 : Cyc h) ≠ -3 by simpa using signs 3 (by simp)) hj hu)

private lemma short_diff {h : ℕ} {c x y : Cyc h} (hs : shortcut c x y) :
    Diff 2 x y ∨ Diff 4 x y := by
  by_cases hc : residue h c = 1 <;> simp only [shortcut, left, right, hc, ite_true, ite_false] at hs
  · exact Or.inr (edge_shift (u := c - 2) (by rwa [show c - 2 + 4 = c + 2 by ring, edge_swap]))
  · exact Or.inl (edge_shift (u := c - 1) (by rwa [show c - 1 + 2 = c + 1 by ring, edge_swap]))

private lemma short_not_reserved {h : ℕ} (hh : 5 ≤ h) {c x y : Cyc h}
    (hs : shortcut c x y) : ¬ reserve x y := by
  have hex (i j : ℤ) (hi : i = 2 ∨ i = 4) (hj : j = 1 ∨ j = 3 ∨ j = h) :=
    @diff_disjoint h hh i j (by omega) (by omega) (by omega) x y
  rintro (hr | hr | hr) <;> rcases short_diff hs with hs | hs
  · exact hex 2 1 (by simp) (by simp) (by simpa using hs) (by simpa using hr)
  · exact hex 4 1 (by simp) (by simp) (by simpa using hs) (by simpa using hr)
  · exact hex 2 3 (by simp) (by simp) (by simpa using hs) (by simpa using hr)
  · exact hex 4 3 (by simp) (by simp) (by simpa using hs) (by simpa using hr)
  · exact hex 2 h (by simp) (by simp) (by simpa using hs) (by simpa using hr)
  · exact hex 4 h (by simp) (by simp) (by simpa using hs) (by simpa using hr)

private lemma short_sum {h : ℕ} {c x y : Cyc h} (hs : shortcut c x y) : x + y = c + c := by
  have e : left c + right c = c + c := by unfold left right; split <;> ring
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact e
  · rw [add_comm]; exact e

private lemma short_mid {h : ℕ} (ho : h % 2 = 1) {c x y : Cyc h}
    (hs : shortcut c x y) : c = mid x y := by
  apply double_inj ho
  simpa [mid, ← mul_add, half_spec ho] using (short_sum hs).symm

private lemma vertices {h : ℕ} (hh : 5 ≤ h) (c : Cyc h) :
    center c ≠ left c ∧ center c ≠ right c ∧ left c ≠ right c := by
  have unequal (i j : ℤ) (hi : -(h : ℤ) ≤ i ∧ i ≤ h) (hj : -(h : ℤ) ≤ j ∧ j ≤ h)
      (hne : i ≠ j) : c + (i : Cyc h) ≠ c + (j : Cyc h) :=
    fun e => hne (small_inj hh hi hj (add_left_cancel e))
  by_cases hc : residue h c = 1 <;>
    simp only [center, left, right, hc, ite_true, ite_false, sub_eq_add_neg] <;> refine ⟨?_, ?_, ?_⟩
  · simpa using unequal (-1) 2 (by omega) (by omega) (by decide)
  · simpa using unequal (-1) (-2) (by omega) (by omega) (by decide)
  · simpa using unequal 2 (-2) (by omega) (by omega) (by decide)
  · simpa using unequal 2 1 (by omega) (by omega) (by decide)
  · simpa using unequal 2 (-1) (by omega) (by omega) (by decide)
  · simpa using unequal 1 (-1) (by omega) (by omega) (by decide)


private abbrev Starts (h : ℕ) := {t : Cyc h // residue h t = 0}

private def shortTri {h : ℕ} (t : Starts h) : Triangle (Cyc h) :=
  ⟨t.val, t.val - 2, t.val - 4⟩

private lemma short_tri_specs {h : ℕ} (t : Starts h) (x y : Cyc h) :
    (shortTri t).Has x y ↔
    shortcut (t.val - 1) x y ∨ shortcut (t.val - 3) x y ∨ shortcut (t.val - 2) x y := by
  have e1 : residue h (t.val - 1) ≠ 1 := by rw [map_sub, map_one, t.property]; decide
  have e3 : residue h (t.val - 3) ≠ 1 := by rw [map_sub, map_ofNat, t.property]; decide
  have e2 : residue h (t.val - 2) = 1 := by rw [map_sub, map_ofNat, t.property]; decide
  simp only [Triangle.Has, shortTri, shortcut, left, right, e1, e3, e2, ite_false, ite_true]
  rw [show t.val - 1 + 1 = t.val by ring, show t.val - 1 - 1 = t.val - 2 by ring,
    show t.val - 3 + 1 = t.val - 2 by ring, show t.val - 3 - 1 = t.val - 4 by ring,
    show t.val - 2 + 2 = t.val by ring, show t.val - 2 - 2 = t.val - 4 by ring]
  exact or_congr Iff.rfl (or_congr Iff.rfl edge_swap)

private def tile {h : ℕ} (c : Cyc h) : Cyc h :=
  if residue h c = 2 then c + 1 else if residue h c = 0 then c + 3 else c + 2

private lemma tile_at_zero {h : ℕ} {c : Cyc h} (hr : residue h c = 0) : tile c = c + 3 := by
  unfold tile
  rw [ite_eq_right (by rw [hr]; decide), ite_eq_left hr]

private lemma tile_at_one {h : ℕ} {c : Cyc h} (hr : residue h c = 1) : tile c = c + 2 := by
  unfold tile
  rw [ite_eq_right (by rw [hr]; decide), ite_eq_right (by rw [hr]; decide)]

private lemma tile_at_two {h : ℕ} {c : Cyc h} (hr : residue h c = 2) : tile c = c + 1 := by
  unfold tile
  rw [ite_eq_left hr]

private lemma tile_zero {h : ℕ} (c : Cyc h) : residue h (tile c) = 0 := by
  rcases residue_cases c with hr | hr | hr
  · rw [tile_at_zero hr, map_add, map_ofNat, hr]; decide
  · rw [tile_at_one hr, map_add, map_ofNat, hr]; decide
  · rw [tile_at_two hr, map_add, map_one, hr]; decide

private lemma tile_sub {h : ℕ} (t : Starts h) :
    tile (t.val - 1) = t.val ∧ tile (t.val - 3) = t.val ∧ tile (t.val - 2) = t.val := by
  have e1 : residue h (t.val - 1) = 2 := by rw [map_sub, map_one, t.property]; decide
  have e3 : residue h (t.val - 3) = 0 := by rw [map_sub, map_ofNat, t.property]; decide
  have e2 : residue h (t.val - 2) = 1 := by rw [map_sub, map_ofNat, t.property]; decide
  rw [tile_at_two e1, tile_at_zero e3, tile_at_one e2]
  exact ⟨by ring, by ring, by ring⟩

private lemma short_cover {h : ℕ} (ho : h % 2 = 1) {x y : Cyc h} {c : Cyc h}
    (hs : shortcut c x y) : ∃! t : Starts h, (shortTri t).Has x y := by
  let t : Starts h := ⟨tile c, tile_zero c⟩
  refine ⟨t, (short_tri_specs t x y).mpr ?_, ?_⟩
  · rcases residue_cases c with hr | hr | hr
    · right; left
      have e : t.val - 3 = c := by dsimp only [t]; rw [tile_at_zero hr]; ring
      exact e ▸ hs
    · right; right
      have e : t.val - 2 = c := by dsimp only [t]; rw [tile_at_one hr]; ring
      exact e ▸ hs
    · left
      have e : t.val - 1 = c := by dsimp only [t]; rw [tile_at_two hr]; ring
      exact e ▸ hs
  · intro u hu
    apply Subtype.ext
    change u.val = tile c
    have key (j : Cyc h) (hj : shortcut j x y) : j = c := (short_mid ho hj).trans (short_mid ho hs).symm
    obtain ⟨e1, e3, e2⟩ := tile_sub u
    rcases (short_tri_specs u x y).mp hu with hu | hu | hu
    · exact e1.symm.trans (congrArg tile (key _ hu))
    · exact e3.symm.trans (congrArg tile (key _ hu))
    · exact e2.symm.trans (congrArg tile (key _ hu))

private lemma short_valid {h : ℕ} (hh : 5 ≤ h) (t : Starts h) : (shortTri t).Valid := by
  have unequal (i j : ℤ) (hi : -(h : ℤ) ≤ i ∧ i ≤ h) (hj : -(h : ℤ) ≤ j ∧ j ≤ h)
      (hne : i ≠ j) : t.val + (i : Cyc h) ≠ t.val + (j : Cyc h) :=
    fun e => hne (small_inj hh hi hj (add_left_cancel e))
  refine ⟨?_, ?_, ?_⟩
  · simpa [shortTri, sub_eq_add_neg] using unequal 0 (-2) (by omega) (by omega) (by decide)
  · simpa [shortTri, sub_eq_add_neg] using unequal (-2) (-4) (by omega) (by omega) (by decide)
  · simpa [shortTri, sub_eq_add_neg] using unequal (-4) 0 (by omega) (by omega) (by decide)

private def cosetTri {h : ℕ} (i : Fin h) : Triangle (Cyc h) :=
  ⟨(i.val : ℕ), (i.val + h : ℕ), (i.val + 2*h : ℕ)⟩

private lemma coset_form {h : ℕ} (i : Fin h) :
    let t := cosetTri i
    t.b = t.a + (h : Cyc h) ∧ t.c = t.b + (h : Cyc h) ∧ t.a = t.c + (h : Cyc h) := by
  have e : (h : Cyc h) + h + h = 0 := by
    rw [← Nat.cast_add, ← Nat.cast_add, show h+h+h = 3*h by omega, ZMod.natCast_self]
  dsimp [cosetTri]
  push_cast
  constructor
  · rfl
  · exact ⟨by ring, by linear_combination -e⟩

private lemma coset_valid {h : ℕ} (i : Fin h) : (cosetTri i).Valid := by
  have hi := i.isLt
  have a : (cosetTri i).a.val = i.val := ZMod.val_natCast_of_lt (by omega)
  have b : (cosetTri i).b.val = i.val + h := ZMod.val_natCast_of_lt (by omega)
  have c : (cosetTri i).c.val = i.val + 2*h := ZMod.val_natCast_of_lt (by omega)
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    have := congrArg ZMod.val e <;> omega

private lemma coset_diff {h : ℕ} {i : Fin h} {x y : Cyc h} (ht : (cosetTri i).Has x y) :
    Diff (h : Cyc h) x y := by
  obtain ⟨a,b,c⟩ := coset_form i
  rcases ht with ht | ht | ht
  · exact edge_shift (by rwa [← a])
  · exact edge_shift (by rwa [← b])
  · exact edge_shift (by rwa [← c])

private lemma coset_anchor {h : ℕ} {i : Fin h} {x y : Cyc h} (ht : (cosetTri i).Has x y) :
    x.val = i.val ∨ x.val = i.val + h ∨ x.val = i.val + 2*h := by
  have hi := i.isLt
  have a : (cosetTri i).a.val = i.val := ZMod.val_natCast_of_lt (by omega)
  have b : (cosetTri i).b.val = i.val + h := ZMod.val_natCast_of_lt (by omega)
  have c : (cosetTri i).c.val = i.val + 2*h := ZMod.val_natCast_of_lt (by omega)
  rcases ht with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;>
    simp [a,b,c]

private lemma coset_cover {h : ℕ} [NeZero (3*h)] {x y : Cyc h}
    (hd : Diff (h : Cyc h) x y) : ∃! i : Fin h, (cosetTri i).Has x y := by
  obtain ⟨u, hu⟩ := arc_iff.mp hd
  have hv := ZMod.val_lt u
  have finish (i : Fin h) (hi : (cosetTri i).Has x y) : ∃! j : Fin h, (cosetTri j).Has x y := by
    refine ⟨i, hi, fun j hj => Fin.ext ?_⟩
    have il := i.isLt
    have jl := j.isLt
    rcases coset_anchor hi with p | p | p <;> rcases coset_anchor hj with q | q | q <;> omega
  by_cases e1 : u.val < h
  · let i : Fin h := ⟨u.val, e1⟩
    have e : (cosetTri i).a = u := ZMod.natCast_zmod_val u
    apply finish i
    exact Or.inl (by rwa [(coset_form i).1, e])
  · by_cases e2 : u.val < 2*h
    · let i : Fin h := ⟨u.val - h, by omega⟩
      have e : (cosetTri i).b = u := by
        change ((u.val - h + h : ℕ) : Cyc h) = u
        rw [show u.val - h + h = u.val by omega, ZMod.natCast_zmod_val]
      apply finish i
      exact Or.inr (Or.inl (by rwa [(coset_form i).2.1, e]))
    · let i : Fin h := ⟨u.val - 2*h, by omega⟩
      have e : (cosetTri i).c = u := by
        change ((u.val - 2*h + 2*h : ℕ) : Cyc h) = u
        rw [show u.val - 2*h + 2*h = u.val by omega, ZMod.natCast_zmod_val]
      apply finish i
      exact Or.inr (Or.inr (by rwa [(coset_form i).2.2, e]))


private def Triangle.map {V W : Type*} (f : V → W) (t : Triangle V) : Triangle W :=
  ⟨f t.a, f t.b, f t.c⟩

private lemma map_valid {V W : Type*} {f : V → W} (hf : Function.Injective f)
    {t : Triangle V} (ht : t.Valid) : (t.map f).Valid := by
  simpa [Triangle.Valid, Triangle.map, hf.eq_iff] using ht

private lemma map_has {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (t : Triangle V) (x y : V) : (t.map f).Has (f x) (f y) ↔ t.Has x y := by
  simp [Triangle.Has, Triangle.map, edge_map hf]

private lemma unique_iff {I : Type*} {P Q : I → Prop} (e : ∀ i, P i ↔ Q i) :
    (∃! i, P i) ↔ ∃! i, Q i := by
  constructor <;> rintro ⟨i, hi, hu⟩
  · exact ⟨i, (e i).mp hi, fun j hj => hu j ((e j).mpr hj)⟩
  · exact ⟨i, (e i).mpr hi, fun j hj => hu j ((e j).mp hj)⟩

private abbrev FiniteTris (h : ℕ) := Starts h ⊕ Fin h

private def largeFinite {h : ℕ} : FiniteTris h → Triangle (Cyc h) := Sum.elim shortTri cosetTri

private def largeTri {h : ℕ} : FiniteTris h ⊕ Fin 7 → Triangle (Cyc h ⊕ Fin 7) :=
  Sum.elim (fun i => (largeFinite i).map Sum.inl) (fun i => (fano i).map Sum.inr)

private def largeFactor {h : ℕ} (c : Cyc h) : Cyc h ⊕ Fin 7 → Cyc h ⊕ Fin 7 → Prop :=
  Switch (Base (offsets h) c) (.inl (center c)) (.inl (left c)) (.inl (right c))

private lemma large_factor {h : ℕ} (hh : 5 ≤ h) (ho : h % 2 = 1) (c : Cyc h) :
    Factor (largeFactor c) := by
  obtain ⟨hs, hl, hu⟩ := base_matching (offsets h) (by simp [offsets, delta])
    (offsets_inj hh ho) offsets_symm (double_inj ho) c
  obtain ⟨hab, had, hbd⟩ := vertices hh c
  have he : shortcut c (left c) (right c) := Or.inl ⟨rfl, rfl⟩
  apply switch_factor _ hs hl hu
  · simpa using hab
  · simpa using had
  · simpa using hbd
  · exact (base_large ho hbd).mpr ⟨short_mid ho he, short_not_reserved hh he⟩

private lemma large_tri_valid {h : ℕ} (hh : 5 ≤ h) (i : FiniteTris h ⊕ Fin 7) :
    (largeTri i).Valid := by
  rcases i with (t | i) | j
  · exact map_valid Sum.inl_injective (short_valid hh t)
  · exact map_valid Sum.inl_injective (coset_valid i)
  · exact map_valid Sum.inr_injective (fano_valid j)

private lemma finite_switch {h : ℕ} (hh : 5 ≤ h) (ho : h % 2 = 1) {x y : Cyc h}
    (hne : x ≠ y) (c : Cyc h) :
    largeFactor c (.inl x) (.inl y) ↔
    (c = mid x y ∧ ¬ reserve x y ∧ ¬ ∃ j, shortcut j x y) ∨ path c x y := by
  have hs (j : Cyc h) (hj : Edge (Sum.inl (left j) : Cyc h ⊕ Fin 7) (.inl (right j)) (.inl x) (.inl y)) :
      Base (offsets h) j (.inl x) (.inl y) := by
    have he : shortcut j x y := (edge_map Sum.inl_injective).mp hj
    exact (base_large ho hne).mpr ⟨short_mid ho he, short_not_reserved hh he⟩
  have hu (i j : Cyc h) (hi : Base (offsets h) i (.inl x) (.inl y))
      (hj : Base (offsets h) j (.inl x) (.inl y)) : i = j :=
    ((base_large ho hne).mp hi).1.trans ((base_large ho hne).mp hj).1.symm
  unfold largeFactor
  rw [simultaneous (Base (offsets h)) (fun j => .inl (center j))
    (fun j => .inl (left j)) (fun j => .inl (right j)) hs hu c]
  simp only [edge_map Sum.inl_injective, base_large ho hne, path, shortcut, and_assoc]

private lemma finite_cover {h : ℕ} [NeZero (3*h)] (hh : 5 ≤ h) (ho : h % 2 = 1)
    {x y : Cyc h} (hne : x ≠ y) :
    ∃! i : Cyc h ⊕ FiniteTris h,
      Sum.elim (fun c => largeFactor c (.inl x) (.inl y)) (fun t => (largeFinite t).Has x y) i := by
  have tri_key (t : FiniteTris h) : (largeFinite t).Has x y ↔
      Sum.elim (fun t => (shortTri t).Has x y) (fun i => (cosetTri i).Has x y) t := by
    cases t <;> rfl
  have hs (t : Starts h) (ht : (shortTri t).Has x y) : ∃ c, shortcut c x y := by
    rcases (short_tri_specs t x y).mp ht with ht | ht | ht <;> exact ⟨_, ht⟩
  have disj (hd : Diff (h : Cyc h) x y) : ¬ (Diff 1 x y ∨ Diff 3 x y) := by
    rintro (h1 | h3)
    · exact diff_disjoint hh (u := h) (v := 1) (by omega) (by omega) (by omega)
        (by simpa using hd) (by simpa using h1)
    · exact diff_disjoint hh (u := h) (v := 3) (by omega) (by omega) (by omega)
        (by simpa using hd) (by simpa using h3)
  by_cases hp : Diff 1 x y ∨ Diff 3 x y
  · have hr : reserve x y := hp.elim Or.inl (fun h => Or.inr (Or.inl h))
    apply split_left ((unique_iff fun c => by rw [finite_switch hh ho hne]; simp [hr]).mpr (path_cover hh hp))
    rintro (t | i) ht
    · obtain ⟨c, hc⟩ := hs t ht
      exact short_not_reserved hh hc hr
    · exact disj (coset_diff ht) hp
  by_cases hd : Diff (h : Cyc h) x y
  · have hr : reserve x y := Or.inr (Or.inr hd)
    apply split_right (fun c hc => hp (path_diff (((finite_switch hh ho hne c).mp hc).resolve_left
      (fun hc => hc.2.1 hr))))
    apply (unique_iff tri_key).mpr
    exact split_right (fun t ht => by
      obtain ⟨c, hc⟩ := hs t ht
      exact short_not_reserved hh hc hr) (coset_cover hd)
  have hr : ¬ reserve x y := by rintro (h1 | h3 | hh) <;> tauto
  by_cases hs' : ∃ c, shortcut c x y
  · obtain ⟨c, hc⟩ := hs'
    apply split_right (fun j hj => hp (path_diff (((finite_switch hh ho hne j).mp hj).resolve_left
      (fun hj => hj.2.2 ⟨c, hc⟩))))
    exact (unique_iff tri_key).mpr (split_left (short_cover ho hc) (fun _ ht => hd (coset_diff ht)))
  · apply split_left ?_ (fun t ht => by
      cases t with
      | inl t => exact hs' (hs t ht)
      | inr t => exact hd (coset_diff ht))
    refine (unique_iff (Q := fun c => c = mid x y) fun c => ?_).mpr ⟨mid x y, rfl, fun _ e => e⟩
    have hn : ¬ path c x y := fun hc => hp (path_diff hc)
    rw [finite_switch hh ho hne]
    simp [hr, hs', hn]

private lemma large_cover {h : ℕ} [NeZero (3*h)] (hh : 5 ≤ h) (ho : h % 2 = 1) :
    Covers (@largeFactor h) (@largeTri h) := by
  rintro (x | x) (y | y) hne
  · have he : x ≠ y := fun he => hne (congrArg Sum.inl he)
    let e : Cyc h ⊕ (FiniteTris h ⊕ Fin 7) ≃ (Cyc h ⊕ FiniteTris h) ⊕ Fin 7 :=
      (Equiv.sumAssoc _ _ _).symm
    obtain ⟨i, hi, hu⟩ := split_left (finite_cover hh ho he) (Q := fun _ : Fin 7 => False) (by simp)
    let P : (Cyc h ⊕ FiniteTris h) ⊕ Fin 7 → Prop :=
      Sum.elim (Sum.elim (fun c => largeFactor c (.inl x) (.inl y))
        (fun t => (largeFinite t).Has x y)) (fun _ => False)
    have key (j : Cyc h ⊕ (FiniteTris h ⊕ Fin 7)) :
        Sum.elim (fun c => largeFactor c (.inl x) (.inl y))
          (fun t => (largeTri t).Has (.inl x) (.inl y)) j ↔ P (e j) := by
      rcases j with j | (t | t)
      · rfl
      · exact map_has Sum.inl_injective _ _ _
      · simp [largeTri, Triangle.Has, Triangle.map, Edge, P, e]
    exact ⟨e.symm i, (key _).mpr (by simpa only [Equiv.apply_symm_apply] using hi),
      fun j hj => e.injective (by simpa only [Equiv.apply_symm_apply] using hu _ ((key j).mp hj))⟩
  · exact split_left (by simpa [largeFactor, Switch, Edge] using base_extra (offsets h) x y)
      (by rintro (t | t) <;> simp [largeTri, Triangle.Has, Triangle.map, Edge])
  · exact split_left (by simpa [largeFactor, Switch, Edge, Base] using base_extra (offsets h) y x)
      (by rintro (t | t) <;> simp [largeTri, Triangle.Has, Triangle.map, Edge])
  · have he : x ≠ y := fun he => hne (congrArg Sum.inr he)
    apply split_right (by intro c; simp [largeFactor, Switch, Edge, Base])
    have key (i : FiniteTris h ⊕ Fin 7) : (largeTri i).Has (.inr x) (.inr y) ↔
        Sum.elim (fun _ => False) (fun j => (fano j).Has x y) i := by
      cases i with
      | inl t => simp [largeTri, Triangle.Has, Triangle.map, Edge]
      | inr j => exact map_has Sum.inr_injective _ _ _
    exact (unique_iff key).mpr (split_right (by simp) (fano_cover x y he))

/-- The path switches and the partition for the large branch. The smallest case is `h = 5`, with differences
`1, 3, 5` reserved and shortcut differences `2, 4`, none equal up to sign. -/
theorem partitionLarge {h : ℕ} (hh : 5 ≤ h) (ho : h % 2 = 1) :
    NewPairs (Cyc h) (Cyc h ⊕ Fin 7) := by
  let _ : NeZero (3*h) := ⟨by omega⟩
  exact pack largeFactor largeTri (large_factor hh ho) (large_tri_valid hh) (large_cover hh ho)

end Large

/-- The boundary instance of the symbolic construction, not a finite search. -/
theorem partition15 : NewPairs (ZMod 15) (ZMod 15 ⊕ Fin 7) :=
  partitionLarge (h := 5) (by omega) (by omega)

/-- Old groups are indexed by `ZMod m`; the new set has `m+7`
vertices. Each unordered new pair belongs to exactly one star-and-matching factor or
one new-only triangle. -/
theorem gapPartition {m : ℕ} (hm9 : 9 ≤ m) (hm : m % 6 = 3) :
    NewPairs (ZMod m) (ZMod m ⊕ Fin 7) := by
  by_cases h9 : m = 9
  · subst m; exact partition9
  obtain ⟨h, rfl⟩ : 3 ∣ m := ⟨m / 3, by omega⟩
  exact partitionLarge (by omega) (by omega)

#print axioms base_matching
#print axioms base_extra
#print axioms simultaneous
#print axioms switch_factor
#print axioms partitionLarge
#print axioms partition9
#print axioms gapPartition

end GapPartition
end SarvateZhang
