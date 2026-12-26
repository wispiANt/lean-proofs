module

public import CrossBiased.Curve
public import CrossBiased.Formula

@[expose] public section

/- The star joining lemmas and the singleton test are from LST/Star.lean.
The product proof uses different biases throughout. -/
open Finset
namespace CrossBiased
variable {n : ℕ} {s : Point n} {i : Fin n} {A B : Family n} {p q : ℝ}

theorem Increasing.on_inc (h : Increasing A) (i : Fin n) : Increasing (on i A) :=
  fun _ hx _ he => mem_on.mpr (h _ (mem_on.mp hx) _ (insert_subset_insert i he))

theorem on_le (h : Increasing A) (hp : 0 < p) (hp' : p < 1) (s : Point n) (i : Fin n) :
    mass p s A ≤ mass p s (on i A) := by
  have : 0 < 1-p := by linarith
  apply sum_le_sum
  intro x _
  by_cases e : x ∈ A
  · simp [e,h x e _ (subset_insert i x)]
  · simp only [e,if_false]
    split <;> positivity

theorem star_curve (b : Bias p q) (ha : Increasing A) (hb : Increasing B)
    (h : Meets s A B) : mass q s B ≤ curve p q (mass p s A) := by
  have hp' : p < 1 := by linarith [b.hp']
  have hq' : q < 1 := by linarith [b.hq']
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    by_cases he : ∅ ∈ A
    · have hn : ∅ ∉ B := fun hn => by
        simpa using h ∅ (Subset.refl _) he ∅ (Subset.refl _) hn
      simp [mass, he, hn, curve]
    · have e : curve p q 0 = 1 := by simp [curve,den,b.hp.ne',b.hq.ne']
      rw [(mass_zero_iff (A := A) b.hp hp').mpr (by simpa using he), e]
      exact (mass_bounds b.hq hq' _ _).2
  | @insert i s hi ih =>
    have h₁ := ih (ha.on_inc i) hb (h.symm.mixed hi).symm
    have h₂ := ih ha (hb.on_inc i) (h.mixed hi)
    rw [mass_step hi,mass_step hi]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ b.Q.le)
      (mul_le_mul_of_nonneg_left h₂ b.hq.le)).trans (curve_mix b
      (mass_bounds b.hp hp' _ _).1 (mass_bounds b.hp hp' _ _).2 (on_le ha b.hp hp' s i))

def IsStar (s : Point n) (i : Fin n) (A : Family n) : Prop :=
  ∀ a ⊆ s, a ∈ A ↔ i ∈ a

theorem star_join (hi : i ∉ s) {j : Fin n} (hj : j ∈ s)
    (h0 : IsStar s j A) (h1 : IsStar s j (on i A)) : IsStar (insert i s) j A := by
  intro a ha
  by_cases e : i ∈ a
  · have ne : j ≠ i := fun e => hi (e ▸ hj)
    have hs : a.erase i ⊆ s := by
      intro k hk
      exact (mem_insert.mp (ha (mem_erase.mp hk).2)).resolve_left (mem_erase.mp hk).1
    simpa [insert_erase e, ne] using h1 _ hs
  · exact h0 a fun k hk => (mem_insert.mp (ha hk)).resolve_left (fun eq => e (eq ▸ hk))

theorem star_new (hp : 0 < p) (hq : p < 1) (e : mass p s A = 0)
    (f : mass p s (on i A) = 1) : IsStar (insert i s) i A := by
  intro a ha
  constructor
  · intro ha'
    by_contra hn
    exact (mass_zero_iff hp hq).mp e a
      (fun k hk => (mem_insert.mp (ha hk)).resolve_left (fun eq => hn (eq ▸ hk))) ha'
  · intro hi
    have hs : a.erase i ⊆ s := fun k hk =>
      (mem_insert.mp (ha (mem_erase.mp hk).2)).resolve_left (mem_erase.mp hk).1
    simpa [insert_erase hi] using (mass_one_iff hp hq).mp f _ hs

theorem star_sections (b : Bias p q) (ha : Increasing A) (hb : Increasing B)
    (h : Meets s A B) :
    mass p s A * mass q s B ≤ p*q ∧
      (mass p s A * mass q s B = p*q → mass p s A = p ∧ mass q s B = q ∧
        ∃ j ∈ s, IsStar s j A ∧ IsStar s j B) := by
  have hp := b.hp
  have hq := b.hq
  have hp' : p < 1 := by linarith [b.hp']
  have hq' : q < 1 := by linarith [b.hq']
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    have hn : ∅ ∉ A ∨ ∅ ∉ B := by
      by_contra! he
      simpa using h ∅ (Subset.refl _) he.1 ∅ (Subset.refl _) he.2
    have hpos := mul_pos hp hq
    rcases hn with hn|hn <;> simp [mass,hn,hpos.le,hpos.ne]
  | @insert i s hi ih =>
    have l := ih ha (hb.on_inc i) (h.mixed hi)
    have r := ih (ha.on_inc i) hb (h.symm.mixed hi).symm
    have c := star_curve b ha (hb.on_inc i) (h.mixed hi)
    have d := star_curve b.symm hb (ha.on_inc i) (h.symm.mixed hi)
    have hx := (mass_bounds hp hp' s A).1
    have hv := (mass_bounds hq hq' s B).1
    have hxy := on_le ha hp hp' s i
    have hvu := on_le hb hq hq' s i
    rw [mass_step hi,mass_step hi]
    by_cases ex : p < mass p s A
    · have hlt := large b ex hxy hv l.1 (lt_of_le_of_ne r.1
        (fun e => (ex.trans_le hxy).ne' (r.2 e).1)) d
      exact ⟨hlt.le, fun e => False.elim (hlt.ne e)⟩
    by_cases ev : q < mass q s B
    · have ll := lt_of_le_of_ne l.1 (fun e => (ev.trans_le hvu).ne' (l.2 e).2.1)
      have hlt := large b.symm (u := mass p s (on i A)) ev hvu hx
        (by rw [mul_comm, mul_comm q]; exact r.1) (by rw [mul_comm, mul_comm q]; exact ll) c
      rw [mul_comm, mul_comm q] at hlt
      exact ⟨hlt.le, fun e => False.elim (hlt.ne e)⟩
    obtain ⟨bd,eq⟩ := small_mix b hx (le_of_not_gt ex) hv (le_of_not_gt ev)
      (hx.trans hxy) (hv.trans hvu) c d
    refine ⟨bd,?_⟩
    intro he
    rcases eq he with ⟨e₁,e₂⟩|⟨e₁,e₂⟩
    · rw [e₁,e₂] at he ⊢
      simp only [mul_zero,zero_add] at he ⊢
      have hu := mass_bounds hq hq' s (on i B)
      have hy := mass_bounds hp hp' s (on i A)
      have hprod : mass p s (on i A) * mass q s (on i B) = 1 := by
        apply mul_left_cancel₀ (mul_pos hp hq).ne'
        linarith only [he]
      have ey : mass p s (on i A) = 1 := by nlinarith [hu.2,hy.1,hy.2]
      have eu : mass q s (on i B) = 1 := by simpa [ey] using hprod
      exact ⟨by rw [ey,mul_one],by rw [eu,mul_one],i,mem_insert_self _ _,
        star_new hp hp' e₁ ey, star_new hq hq' e₂ eu⟩
    · rw [e₁,curve_at b] at c
      rw [e₂,curve_at b.symm] at d
      have eu := le_antisymm c (e₂.ge.trans hvu)
      have ey := le_antisymm d (e₁.ge.trans hxy)
      refine ⟨by rw [e₁,ey]; ring,by rw [e₂,eu]; ring,?_⟩
      obtain ⟨j,hj,aj,bj⟩ := (l.2 (by rw [e₁,eu])).2.2
      obtain ⟨k,hk,ak,bk⟩ := (r.2 (by rw [ey,e₂])).2.2
      have hjk : j = k := by
        have h' := h.off {j} (singleton_subset_iff.mpr hj)
          ((aj _ (singleton_subset_iff.mpr hj)).mpr (mem_singleton_self _))
          {k} (singleton_subset_iff.mpr hk)
          ((bk _ (singleton_subset_iff.mpr hk)).mpr (mem_singleton_self _))
        obtain ⟨a, ha'⟩ := h'
        simpa using (show j = k from (mem_singleton.mp (mem_inter.mp ha').1).symm.trans
          (mem_singleton.mp (mem_inter.mp ha').2))
      subst k
      exact ⟨j, mem_insert_of_mem hj, star_join hi hj aj ak, star_join hi hj bk bj⟩

theorem star_of_wins (hd : Domain n 1 p q) (hw : Wins 1 p q (A,B)) :
    score p q (A,B) ≤ p*q ∧ (score p q (A,B) = p*q →
      ∃ j : Fin n, A = row {j} 0 ∧ B = row {j} 0) := by
  have ha := wins_increasing hd hw
  obtain ⟨a,b,c,d,e,f⟩ := hd
  have hb := wins_increasing ⟨a,b,e,f,c,d⟩ (wins_symm hw)
  have hm : Meets univ A B := fun x _ hx y _ hy => card_pos.mp (hw.1 x hx y hy)
  have h := star_sections (Bias.mk c e d f) ha hb hm
  rw [mass_univ,mass_univ] at h
  refine ⟨h.1,fun he => ?_⟩
  obtain ⟨j,_,aj,bj⟩ := (h.2 he).2.2
  have model (C : Family n) (hc : IsStar univ j C) : C = row {j} 0 := by
    ext x
    rw [hc x (subset_univ _)]
    simp [row,sdiff_eq_empty_iff_subset]
  exact ⟨j,model A aj,model B bj⟩

theorem star_maximum (hd : Domain n 1 p q) :
    IsGreatest (blocks n 1 p q) (p*q) ∧ IsGreatest (products n 1 p q) (p*q) ∧
    ∀ R : Rows n, Wins 1 p q R ↔ Block 1 R ∧ score p q R = p*q := by
  have h₁ : p*q ∈ blocks n 1 p q := by
    refine ⟨0,0,hd.2.1,?_⟩
    norm_num [bp,H,sum_range_succ,atom]
  have h₂ : p*q ∈ products n 1 p q := table_lower (.inl h₁)
  obtain ⟨w,hw⟩ := products_max n 1 p q
  obtain ⟨⟨A,B⟩,hc,rfl⟩ := hw.1
  have hle := (star_of_wins hd (show Wins 1 p q (A,B) from ⟨hc,hw⟩)).1
  have hm : IsGreatest (products n 1 p q) (p*q) := ⟨h₂,fun _ h => (hw.2 h).trans hle⟩
  refine ⟨⟨h₁,fun _ h => hm.2 (table_lower (.inl h))⟩,hm,?_⟩
  rintro ⟨X,Y⟩
  constructor
  · intro hx
    have e := hx.2.unique hm
    obtain ⟨j,hj,hj'⟩ := (star_of_wins hd hx).2 e
    exact ⟨⟨{j},0,0,by simp,Prod.ext hj hj'⟩,e⟩
  · rintro ⟨hb,he⟩
    exact ⟨block_cross hb,by rwa [he]⟩

end CrossBiased
