module

public import EH26.Lower85.Grid

/-! Moving a suffix of the columns to the right. With the rows fixed, an ideal is
a nonincreasing vector of heights. `cnt al X c` counts the vectors on the columns
X whose first height is at most c, where `al i h` says that height h is allowed in
column i. The likelihood ratio of a shifted list to the original is monotone, by
induction on the list. This replaces the exchange injection of the paper proof. -/

@[expose] public section
namespace Count
open scoped Classical

def cum (p : Nat → Nat) : Nat → Nat
  | 0 => p 0
  | c+1 => cum p c + p (c+1)

noncomputable def cnt (al : Int → Nat → Prop) : List Int → Nat → Nat
  | [], _ => 1
  | i::X, c => cum (fun h => if al i h then cnt al X h else 0) c

theorem cum_lin {p q : Nat → Nat} {x y : Nat} : ∀ c, (∀ h ≤ c, p h * x ≤ q h * y) →
    cum p c * x ≤ cum q c * y
  | 0, h => h 0 (Nat.le_refl _)
  | c+1, h => by
    have a := cum_lin c (fun t s => h t (by omega))
    have b := h (c+1) (Nat.le_refl _)
    simp only [cum, Nat.add_mul]; omega

theorem cum_ratio {p q : Nat → Nat} {b : Nat}
    (h : ∀ a c, a ≤ c → c ≤ b → p a * q c ≤ q a * p c) :
    ∀ a c, a ≤ c → c ≤ b → cum p a * cum q c ≤ cum q a * cum p c := by
  intro a c ac cb
  induction ac with
  | refl => rw [Nat.mul_comm]; exact Nat.le_refl _
  | @step c ac ih =>
    have u := ih (by omega)
    have v := cum_lin (p := p) (q := q) (x := q (c+1)) (y := p (c+1)) a
      (fun t s => h t (c+1) (by have : a ≤ c := ac; omega) cb)
    simp only [cum, Nat.mul_add]; exact Nat.add_le_add u v

def sh (d : Int) (X : List Int) : List Int := X.map (· + d)

section Ratio
variable {al : Int → Nat → Prop} {b : Nat}
  (key : ∀ i i' a c, i ≤ i' → a ≤ c → c ≤ b → al i a → al i' c → al i' a ∧ al i c)
include key

theorem ratio {d : Int} (hd : 0 ≤ d) : ∀ X : List Int, ∀ a c, a ≤ c → c ≤ b →
    cnt al X a * cnt al (sh d X) c ≤ cnt al (sh d X) a * cnt al X c := by
  intro X
  induction X with
  | nil => intro a c _ _; exact Nat.le_refl _
  | cons i X ih =>
    apply cum_ratio
    intro a c ac cb
    by_cases u : al i a <;> by_cases v : al (i+d) c
    · obtain ⟨s, t⟩ := key i (i+d) a c (by omega) ac cb u v
      simp only [if_pos u, if_pos v, if_pos s, if_pos t]
      exact ih a c ac cb
    all_goals simp [u, v]

theorem suffix {d : Int} (hd : 0 ≤ d) (V : List Int) : ∀ U : List Int, ∀ c ≤ b,
    cnt al (U ++ V) c * cnt al (sh d V) b ≤ cnt al (U ++ sh d V) c * cnt al V b := by
  intro U
  induction U with
  | nil => intro c cb; exact ratio key hd V c b cb (Nat.le_refl _)
  | cons i U ih =>
    intro c cb
    apply cum_lin
    intro h hc
    by_cases u : al i h
    · simp only [if_pos u]; exact ih h (by omega)
    · simp [u]
end Ratio

/-! ### Heights and the corner recursion -/

def rowsOf (ρ : Nat → Int) : Nat → List Int
  | 0 => []
  | c+1 => ρ (c+1) :: rowsOf ρ c

/-- height h is allowed in column i when b rows are sampled -/
def allowed (lo hi : Rel) (ρ : Nat → Int) (b : Nat) (i : Int) (h : Nat) : Prop :=
  (h = 0 ∨ hi i (ρ h)) ∧ ¬ (h < b ∧ lo i (ρ (h+1)))

variable {lo hi : Rel} {ρ : Nat → Int} {b : Nat}

theorem allowed_key (m : Mask lo hi) (mono : ∀ c c', 1 ≤ c → c ≤ c' → c' ≤ b → ρ c ≤ ρ c')
    (i i' : Int) (a c : Nat) (ii : i ≤ i') (ac : a ≤ c) (cb : c ≤ b)
    (u : allowed lo hi ρ b i a) (v : allowed lo hi ρ b i' c) :
    allowed lo hi ρ b i' a ∧ allowed lo hi ρ b i c := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rcases v.1 with h | h
    · exact .inl (by omega)
    · by_cases z : a = 0
      · exact .inl z
      · exact .inr (m.dhi (Int.le_refl _) (mono a c (by omega) ac cb) h)
  · exact fun h => u.2 ⟨h.1, m.dlo ii (Int.le_refl _) h.2⟩
  · rcases v.1 with h | h
    · exact .inl h
    · exact .inr (m.dhi ii (Int.le_refl _) h)
  · exact fun h => u.2 ⟨by omega,
      m.dlo (Int.le_refl _) (mono (a+1) (c+1) (by omega) (by omega) (by omega)) h.2⟩

theorem N_heights (m : Mask lo hi) (mono : ∀ c c', 1 ≤ c → c ≤ c' → c' ≤ b → ρ c ≤ ρ c') :
    ∀ X : List Int, X.Pairwise (· ≤ ·) → ∀ c ≤ b, (∀ i ∈ X, ¬ (c < b ∧ lo i (ρ (c+1)))) →
      N lo hi X (rowsOf ρ c) = cnt (allowed lo hi ρ b) X c := by
  intro X
  induction X with
  | nil => intros; simp [cnt]
  | cons i X ih =>
    intro sX c
    have sX' := (List.pairwise_cons.mp sX).2
    have lt := (List.pairwise_cons.mp sX).1
    have low : ∀ {c}, ¬ (c < b ∧ lo i (ρ (c+1))) → ∀ j ∈ i::X, ¬ (c < b ∧ lo j (ρ (c+1))) := by
      intro c h j hj t
      rcases List.mem_cons.mp hj with rfl | s
      · exact h t
      · exact h ⟨t.1, m.dlo (lt j s) (Int.le_refl _) t.2⟩
    induction c with
    | zero =>
      intro cb h
      have z : allowed lo hi ρ b i 0 := ⟨.inl rfl, h i (by simp)⟩
      have e := ih sX' 0 cb (fun j hj => h j (by simp [hj]))
      simp only [rowsOf, N_rows] at e
      simp only [rowsOf, N_cons_nil, cnt, cum, if_pos z, ← e]
    | succ c jh =>
      intro cb h
      have hh := h i (by simp)
      have e := ih sX' (c+1) cb (fun j hj => h j (by simp [hj]))
      simp only [rowsOf] at e ⊢
      rw [N_cons, e]
      have f : cnt (allowed lo hi ρ b) (i::X) (c+1) = cnt (allowed lo hi ρ b) (i::X) c +
        if allowed lo hi ρ b i (c+1) then cnt (allowed lo hi ρ b) X (c+1) else 0 := rfl
      rw [f, Nat.add_comm]
      congr 1
      · by_cases l : lo i (ρ (c+1))
        · rw [if_pos l]
          show 0 = cum _ c
          have z : ∀ d ≤ c, cum (fun h => if allowed lo hi ρ b i h then cnt (allowed lo hi ρ b) X h else 0) d = 0 := by
            have no : ∀ d ≤ c, ¬ allowed lo hi ρ b i d := fun d hd t =>
              t.2 ⟨by omega, m.dlo (Int.le_refl _) (mono (d+1) (c+1) (by omega) (by omega) cb) l⟩
            intro d
            induction d with
            | zero => intro hd; simp only [cum, if_neg (no 0 hd)]
            | succ d kh => intro hd; simp only [cum, if_neg (no _ hd), kh (by omega)]
          exact (z c (Nat.le_refl _)).symm
        · rw [if_neg l]
          exact jh (by omega) (low (fun t => l t.2))
      · have : allowed lo hi ρ b i (c+1) ↔ hi i (ρ (c+1)) :=
          ⟨fun t => t.1.resolve_left (by omega), fun t => ⟨.inr t, hh⟩⟩
        by_cases t : hi i (ρ (c+1)) <;> simp [this, t]

/-- Every decreasing list is of the form `rowsOf`. -/
theorem rows_exists : ∀ ks : List Int, ks.Pairwise (fun a b => b ≤ a) →
    ∃ ρ : Nat → Int, ks = rowsOf ρ ks.length ∧
      ∀ c c', 1 ≤ c → c ≤ c' → c' ≤ ks.length → ρ c ≤ ρ c' := by
  intro ks
  induction ks with
  | nil => intro _; exact ⟨fun _ => 0, rfl, fun _ _ _ _ _ => Int.le_refl _⟩
  | cons k ks ih =>
    intro s
    obtain ⟨ρ, e, mo⟩ := ih (List.pairwise_cons.mp s).2
    have congr : ∀ (f g : Nat → Int) c, (∀ d, 1 ≤ d → d ≤ c → f d = g d) → rowsOf f c = rowsOf g c := by
      intro f g c
      induction c with
      | zero => intro _; rfl
      | succ c ih => intro h; rw [rowsOf, rowsOf, h (c+1) (by omega) (by omega), ih (fun d a b => h d a (by omega))]
    have mem : ∀ (f : Nat → Int) c d, 1 ≤ d → d ≤ c → f d ∈ rowsOf f c := by
      intro f c
      induction c with
      | zero => intro d a b; omega
      | succ c ih =>
        intro d a b
        by_cases h : d = c+1
        · subst h; simp [rowsOf]
        · exact List.mem_cons_of_mem _ (ih d a (by omega))
    refine ⟨fun c => if c = ks.length+1 then k else ρ c, ?_, ?_⟩
    · simp only [List.length_cons, rowsOf, if_true]
      congr 1
      rw [congr _ ρ ks.length (fun d a b => if_neg (by omega))]
      exact e
    · intro c c' h1 h2 h3
      simp only [List.length_cons] at h3
      dsimp only
      by_cases h : c' = ks.length+1
      · rw [if_pos h]
        split
        · exact Int.le_refl _
        · refine (List.pairwise_cons.mp s).1 _ ?_
          rw [e]; exact mem ρ _ c h1 (by omega)
      · rw [if_neg h, if_neg (by omega)]
        exact mo c c' h1 h2 (by omega)

/-- Moving the suffix V to V+d cannot lose more on U ++ V than on V alone. -/
theorem N_suffix (m : Mask lo hi) {d : Int} (hd : 0 ≤ d) (U V ks : List Int)
    (s : (U ++ V).Pairwise (· ≤ ·)) (s' : (U ++ sh d V).Pairwise (· ≤ ·))
    (sk : ks.Pairwise (fun a b => b ≤ a)) :
    N lo hi (U ++ V) ks * N lo hi (sh d V) ks ≤ N lo hi (U ++ sh d V) ks * N lo hi V ks := by
  obtain ⟨ρ, e, mo⟩ := rows_exists ks sk
  have h : ∀ X : List Int, X.Pairwise (· ≤ ·) →
      N lo hi X ks = cnt (allowed lo hi ρ ks.length) X ks.length := by
    intro X sX
    have := N_heights m mo X sX ks.length (Nat.le_refl _) (fun i _ t => by omega)
    rwa [← e] at this
  rw [h _ s, h _ s', h V (List.pairwise_append.mp s).2.1, h _ (List.pairwise_append.mp s').2.1]
  exact suffix (allowed_key m mo) hd V U ks.length (Nat.le_refl _)

end Count
