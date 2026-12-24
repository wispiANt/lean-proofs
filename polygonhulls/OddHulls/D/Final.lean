module

public import OddHulls.D.Big

/-! **`loses_five`.** Up to 14 cells by the search (`small_n`), from 15 cells on by stars and triangles. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open Real
open Chains (ang rad)
open OddHulls.A (Joins inc mem_inc dir_step out_eq dir_inj)

local notation "dr" => OddHulls.A.dir

/-- All arrangements of at least 15 pentagons that are not one-sided. -/
theorem big_n (hT : Target.tree) (hw : Target.walk) (hmi : Target.missing) (hb : Target.bipartite) (hd : Target.disc)
    (hn : Target.nodes_five) (ho : Target.one_off) (ht : Target.transfer) (hdir : Target.direct) {m : ℕ}
    {P : Fin (m + 1) → Point} {σ : Fin (m + 1) → ℤ} (hm : 14 ≤ m) (A : Animal 5 P σ) (h1 : ¬ OneSided 5 P σ) :
    hull2 5 P σ ≤ five (m + 1) := by
  have o5 : Odd 5 := by decide
  obtain ⟨u, v, h, T⟩ := hT 5 m P σ le_rfl o5 A
  obtain ⟨M, x, p, a, b, ε, W⟩ := hw 5 m P σ u v h le_rfl o5 A T
  obtain ⟨y, μ, N, hj, v1, v2, v3⟩ := hn m P σ u v h (by omega) A T
  have hmiss := hmi 5 m P σ u v h M x p a b ε le_rfl o5 A T W h1
  have hbi := hb 5 m P σ u v h M x p a b ε le_rfl o5 A T W
  by_cases h2 : ∀ g < M, ∃ e e', e ≠ e' ∧ ¬ Uses a b e g ∧ ¬ Uses a b e' g
  · refine miss_two ht hd hm A W N h2 ?_
    by_cases hp : ∀ i, (out u v h 5 i).card ≤ 2
    · exact .inr ⟨hbi hp, v1⟩
    · push Not at hp
      obtain ⟨i, hi⟩ := hp
      exact .inl (v2 ⟨i, hi⟩)
  push Not at h2
  obtain ⟨g, hg, h2⟩ := h2
  obtain ⟨e₀, h0⟩ := hmiss g hg
  have used : ∀ e, e ≠ e₀ → Uses a b e g := fun e he => h2 e₀ e he.symm h0
  obtain ⟨i, j, H, dj, di, dl, -, -, -⟩ := (ho 5 m P σ u v h M x p a b ε le_rfl o5 A T W g hg).2 e₀ h0 used
  have H : Joins u v e₀ i j := H
  by_cases hp : ∀ i, (out u v h 5 i).card ≤ 2
  · exact path_one hdir hd hm A T W N (hbi hp) hp hg h0 used H dj v1
  have d3 : (out u v h 5 i).card = 3 := by
    push Not at hp
    obtain ⟨l, hl⟩ := hp
    by_cases hli : l = i
    · subst hli; omega
    · have := dl l hli; omega
  have hV := v2 ⟨i, d3.ge⟩
  -- the three sides at the junction
  have sub : out u v h 5 i ⊆ OddHulls.A.side5 (σ i : ZMod (2 * 5)) := fun c hc => by
    rw [out_eq T, Finset.mem_image] at hc
    obtain ⟨e, he, rfl⟩ := hc
    obtain ⟨z, hz⟩ := mem_inc.1 he
    exact OddHulls.A.mem_side5 (dir_step le_rfl o5 T hz).1
  obtain ⟨c, hc⟩ := OddHulls.A.three_cases sub d3
  obtain ⟨d, rfl⟩ : ∃ d : ℤ, (d : ZMod (2 * 5)) = c := ⟨c.val, by simp⟩
  rcases hc with hc | hc
  · exact consecutive ht hd hm A W N hmiss (v3 ⟨i, d, hc, dl⟩)
  obtain ⟨hi, hμ⟩ := hj i d hc
  have mem : ∀ e z, Joins u v e i z → (dr u h 5 i e : ZMod (2 * 5)) = (d - 1 : ℤ) ∨ (dr u h 5 i e : ZMod (2 * 5)) = (d + 1 : ℤ) ∨
      (dr u h 5 i e : ZMod (2 * 5)) = (d + 5 : ℤ) := fun e z hz => by
    have : (dr u h 5 i e : ZMod (2 * 5)) ∈ out u v h 5 i := by
      rw [out_eq T]; exact Finset.mem_image_of_mem _ (mem_inc.2 ⟨z, hz⟩)
    rw [hc] at this
    simpa [OddHulls.A.fork] using this
  obtain ⟨f₁, z₁, J1, S1, D1⟩ := out_edge T (i := i) (d := d - 1) (by rw [hc]; simp [OddHulls.A.fork])
  obtain ⟨f₂, z₂, J2, S2, D2⟩ := out_edge T (i := i) (d := d + 1) (by rw [hc]; simp [OddHulls.A.fork])
  obtain ⟨f₃, z₃, J3, S3, D3⟩ := out_edge T (i := i) (d := d + 5) (by rw [hc]; simp [OddHulls.A.fork])
  have free := junction_free W S1 S2 S3
  have same : ∀ {e f : Fin m} {z z' : Fin (m + 1)}, Joins u v e i z → Joins u v f i z' →
      (dr u h 5 i e : ZMod (2 * 5)) = dr u h 5 i f → e = f := fun he hf hef =>
    dir_inj le_rfl o5 A T i (mem_inc.2 ⟨_, he⟩) (mem_inc.2 ⟨_, hf⟩) hef
  have cover : ∀ e z, Joins u v e i z → e = f₁ ∨ e = f₂ ∨ e = f₃ := fun e z hz => by
    rcases mem e z hz with h | h | h
    exacts [.inl (same hz J1 (h.trans D1.symm)), .inr (.inl (same hz J2 (h.trans D2.symm))),
      .inr (.inr (same hz J3 (h.trans D3.symm)))]
  have ne : ∀ {e f : Fin m} {s t : ℤ}, (dr u h 5 i e : ZMod (2 * 5)) = s → (dr u h 5 i f : ZMod (2 * 5)) = t → (s - t) % 10 ≠ 0 →
      e ≠ f := fun he hf hst hef => hst (cast_iff.1 (by rw [← he, ← hf, hef]))
  have n12 : f₁ ≠ f₂ := ne D1 D2 (by omega)
  have n13 : f₁ ≠ f₃ := ne D1 D3 (by omega)
  have n23 : f₂ ≠ f₃ := ne D2 D3 (by omega)
  have mu3 : μ f₃ i = (1 + si 5) / (2 * co 5) := by
    refine hμ f₃ ?_
    have D := D3
    unfold OddHulls.A.dir at D
    rcases J3 with ⟨r, -⟩ | ⟨r, r'⟩
    · rw [ite_eq_left r] at D; exact .inl ⟨r, by simpa using D⟩
    · have hne : u f₃ ≠ i := fun hh => by
        have := OddHulls.A.Joins.ne T.linked (u := u) (v := v) (e := f₃) (.inl ⟨rfl, rfl⟩)
        exact this (hh.trans r'.symm)
      rw [ite_eq_right hne] at D; exact .inr ⟨r', by simpa using D⟩
  rcases cover e₀ j H with rfl | rfl | rfl
  · obtain rfl := J1.other H
    refine special hdir hd hm A T W N hg h0 used H dj hV (d := d) (τ := -1) (.inr rfl) ?_ hi free J2 J3 n12 n13 n23 ?_ S3.2.2 ?_ mu3
    · rw [S1.2.2]; rfl
    · rw [S2.2.2, sub_neg_eq_add]
    · exact cover
  · obtain rfl := J2.other H
    refine special hdir hd hm A T W N hg h0 used H dj hV (d := d) (τ := 1) (.inl rfl) S2.2.2 hi free J1 J3 n12.symm n23 n13
      S1.2.2 S3.2.2 ?_ mu3
    intro e z hz
    rcases cover e z hz with h | h | h
    exacts [.inr (.inl h), .inl h, .inr (.inr h)]
  · obtain rfl := J3.other H
    exact opposite hdir hd hm A T W N hg h0 used H dj hV S3.2.2 hi mu3

/-- **No other arrangement of pentagons beats a path.** -/
theorem loses_five (hT : Target.tree) (hw : Target.walk) (hmi : Target.missing) (hb : Target.bipartite) (hd : Target.disc)
    (hn : Target.nodes_five) (ho : Target.one_off) (ht : Target.transfer) (hdir : Target.direct) (hwf : Target.words_five) :
    Target.loses_five := by
  intro m P σ h3 A h1
  obtain ⟨h, L, hp, hv⟩ := hwf m (by omega)
  refine ⟨h, L, hp, le_trans ?_ hv⟩
  rcases Nat.lt_or_ge m 14 with hm | hm
  · exact small_n (by omega) (by omega) A
  · exact big_n hT hw hmi hb hd hn ho ht hdir hm A h1

end OddHulls.D
