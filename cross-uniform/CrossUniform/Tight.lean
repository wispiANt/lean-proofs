module

public import CrossUniform.Realize

@[expose] public section

open Finset
namespace CrossUniform.Orders
variable {n m a h : ℕ} {L : ℕ → Fin n} {D T : Finset (Fin n) → Prop} {W d : ℕ → ℚ}

def ConstantOn (m : ℕ) (L : ℕ → Fin n) (T : Finset (Fin n) → Prop) (a : ℕ) :=
  ∀ X Y, Seed (ground m L) a X → Seed (ground m L) a Y → T X → T Y

theorem equality_step (hh : 0 < h) (ha : a+h ≤ m+1) (hl : Distinct (m+1) L)
    (hd : Down D) (hf : Favors (m+1) L D) (ht : Up T) (hg : Favors (m+1) L T)
    (hw : Weights (m+1) h W d) (eq : loss (m+1) L D T W a h = 0)
    (hn : ¬ ConstantOn (m+1) L T a) :
    0 < a ∧ a+h < m+1 ∧ gap (m+1) h a (W a) (W (a+1)-W a) = 0 ∧
    loss m (rest L) (trunc L D (m+1)) (incl L T) (child (m+1) W) (a-1) h = 0 ∧
    loss m (rest L) (trunc L D (m+1)) T (child (m+1) W) a h = 0 := by
  have hp : 0 < a := by
    by_contra! h0
    apply hn
    intro X Y hx hy
    have ex := card_eq_zero.mp (hx.2.trans (by omega))
    have ey := card_eq_zero.mp (hy.2.trans (by omega))
    rw [ex,ey]; exact id
  have hb : a+h < m+1 := by
    by_contra! he
    apply hn
    intro X Y hx hy tx
    obtain ⟨o,ho,ho',_⟩ := realize hl Y Y Subset.rfl hy.1
    rw [hy.2] at ho'
    have top := ht X _ hx.1 tx
    unfold loss slack at eq
    rw [show a+h = m+1 by omega,density_full] at eq
    have hn' (q : Code (m+1)) (_ : q ∈ space (m+1)) :
        0 ≤ weight (m+1) L D W q * (hit T ((range (m+1)).image L) - test (m+1) L T a q) := by
      apply mul_nonneg (hw.positive _ (rank_le ..)).le
      exact sub_nonneg.mpr (hit_le (fun _ => top))
    have hle := (single_le_sum hn' ho).trans eq.le
    have hw' : 0 < weight (m+1) L D W o := hw.positive _ (rank_le ..)
    by_contra hy'
    rw [test,ho'] at hle
    unfold ground at top
    simp [hit,top,hy'] at hle
    exact hw'.not_ge hle
  have hs := (domination_step hh hp.ne' hb hl hd hf ht hg hw
    (fun hi hd' hf' ht' hg' => domination hh hi hl.rest' hd' hf' ht' hg' hw.inherit)).2 eq
  refine ⟨hp,hb,?_,hs.2⟩
  by_contra he
  apply hn
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact constant_faces hl (by omega) T (hs.1 he)

/-- Equality clause of the rational one-order comparison. -/
theorem rigidity (hh : 0 < h) (ha : a+h ≤ m) (hl : Distinct m L)
    (hd : Down D) (hf : Favors m L D) (ht : Up T) (hg : Favors m L T)
    (hw : Weights m h W d) (eq : loss m L D T W a h = 0)
    (hn : ¬ ConstantOn m L T a) :
    0 < a ∧ a+h < m ∧ gap m h a (W a) (W (a+1)-W a) = 0 := by
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨hp,hb,he,_⟩ := equality_step hh ha hl hd hf ht hg hw eq hn
    exact ⟨hp,hb,by simpa using he⟩

def TightAt (m h : ℕ) (W : ℕ → ℚ) (i : ℕ) :=
  0 < i ∧ i+h < m ∧ gap m h i (W i) (W (i+1)-W i) = 0

theorem tight_parent (hw : Weights (m+1) h W d) (hp : TightAt m h (child (m+1) W) a) :
    TightAt (m+1) h W a ∧ TightAt (m+1) h W (a+1) := by
  obtain ⟨ha,hb,he⟩ := hp
  have h1 := hw.ratio a ha (by omega)
  have h2 := hw.ratio (a+1) (by omega) (by omega)
  have hh := (child_ratio (m := ((m+1:ℕ):ℚ)) (h := h) (j := a)
    (w := W (a+1)) (d := W (a+1)-W a) (e := W (a+2)-W (a+1))
    (by exact_mod_cast ha) (by push_cast;rw [add_sub_cancel_right];exact_mod_cast (by omega : a < m))
    (by simpa using h1) (by simpa using h2)).2
  have hc : gap (((m+1:ℕ):ℚ)-1) h a
      (((m+1:ℕ):ℚ)*W (a+1)-(((m+1:ℕ):ℚ)-a)*(W (a+1)-W a))
      (((a:ℚ)+1)*(W (a+2)-W (a+1))+(((m+1:ℕ):ℚ)-a)*(W (a+1)-W a)) = 0 := by
    unfold gap at he ⊢
    unfold child at he
    push_cast at he ⊢
    linarith only [he]
  obtain ⟨hl,hr⟩ := hh hc
  exact ⟨⟨ha,by omega,by simpa using hl⟩,⟨by omega,by omega,by simpa using hr⟩⟩

theorem exp_tight {v : ℕ} {R : ℚ} (hm : m = 2*v+1+h) (hr : 1 < R)
    (hc : R*(v*(v+1 : ℚ)) ≤ ((m:ℚ)-v)*(m-v-1))
    (ht : TightAt m h (fun i => R^i) a) :
    0 < v ∧ (a = v ∨ a = v+1) ∧ R*(v*(v+1 : ℚ)) = ((m:ℚ)-v)*(m-v-1) := by
  obtain ⟨ha,hb,he⟩ := ht
  have hv : 0 < v := by omega
  refine ⟨hv,(exponential_ratio (h := h) a (by
    rw [show (m:ℚ) = 2*v+1+h by exact_mod_cast hm]; ring) hr
    (pow_pos (by linarith : 0 < R) a) hc).2 ?_⟩
  dsimp only at he
  rw [pow_succ, show R^a*R-R^a = (R-1)*R^a by ring] at he
  exact he

/-- If the avoiding section is constant, a nonconstant test must
vanish on that section. -/
theorem avoiding_empty (hl : Distinct (m+1) L) (ha : 0 < a) (hb : a ≤ m)
    (hg : Favors (m+1) L T) (hn : ¬ ConstantOn (m+1) L T a)
    (hc : ConstantOn m (rest L) T a) :
    ∀ X, Seed (ground m (rest L)) a X → ¬ T X := by
  intro X hx tx
  apply hn
  intro _ Y _ hy _
  obtain ⟨hs,hc'⟩ := hy
  rw [ground_succ] at hs
  by_cases e : L 0 ∈ Y
  · have hsub : Y.erase (L 0) ⊆ ground m (rest L) :=
      fun _ h => (mem_insert.mp (hs (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
    have hcard := card_erase_of_mem e
    obtain ⟨Z,hz,hu,hv⟩ := exists_subsuperset_card_eq hsub (show (Y.erase (L 0)).card ≤ a by omega)
      (by rw [ground_card hl.rest'];exact hb)
    obtain ⟨o,ho,h1,h2⟩ := realize hl.rest' _ _ hz hu
    rw [hcard,hc'] at h1
    rw [hv] at h2
    have hh := hg.prefix hl o ho (a-1) (by omega)
    rw [show a-1+1 = a by omega,h1,h2,incl,insert_erase e] at hh
    exact hh (hc _ _ hx ⟨hu,hv⟩ tx)
  · exact hc _ _ hx ⟨fun _ h => (mem_insert.mp (hs h)).resolve_left (fun eq => e (eq ▸ h)),hc'⟩ tx

theorem uses_head (hl : Distinct (m+1) L) (ha : 0 < a) (hb : a ≤ m)
    (hg : Favors (m+1) L T) (hn : ¬ ConstantOn (m+1) L T a)
    (hc : ConstantOn m (rest L) T a) (X) (hx : Seed (ground (m+1) L) a X) (h : T X) :
    L 0 ∈ X := by
  by_contra he
  apply avoiding_empty hl ha hb hg hn hc X _ h
  have hs := hx.1
  rw [ground_succ] at hs
  exact ⟨fun _ h' => (mem_insert.mp (hs h')).resolve_left (fun e => he (e ▸ h')),hx.2⟩

theorem erase_head {X : Finset (Fin n)} (hx : Seed (ground (m+1) L) (a+1) X)
    (h : L 0 ∈ X) : Seed (ground m (rest L)) a (X.erase (L 0)) := by
  obtain ⟨hs,hc⟩ := hx
  rw [ground_succ] at hs
  exact ⟨fun _ he => (mem_insert.mp (hs (mem_erase.mp he).2)).resolve_left (mem_erase.mp he).1,
    by rw [card_erase_of_mem h,hc];omega⟩

theorem star (hl : Distinct (m+1) L) (hb : a+1 ≤ m)
    (hg : Favors (m+1) L T) (hn : ¬ ConstantOn (m+1) L T (a+1))
    (hc : ConstantOn m (rest L) T (a+1)) (hc' : ConstantOn m (rest L) (incl L T) a) :
    ∀ X, Seed (ground (m+1) L) (a+1) X → (T X ↔ L 0 ∈ X) := by
  have head := uses_head hl (Nat.succ_pos _) hb hg hn hc
  intro X hx
  refine ⟨head X hx,fun h => ?_⟩
  by_contra he
  apply hn
  intro Y Z hy _ ty
  have h' := head Y hy ty
  have hh := hc' _ _ (erase_head hy h') (erase_head hx h)
  rw [incl,incl,insert_erase h',insert_erase h] at hh
  exact (he (hh ty)).elim

theorem star_or_pair {v : ℕ} {R : ℚ} (hh : 0 < h) (hm : m+2 = 2*v+1+h)
    (ha : v+1+h ≤ m+2) (hr : 1 < R)
    (hc : R*(v*(v+1 : ℚ)) ≤ ((↑(m+2:ℕ):ℚ)-v)*(↑(m+2:ℕ)-v-1))
    (hl : Distinct (m+2) L) (hd : Down D) (hf : Favors (m+2) L D)
    (ht : Up T) (hg : Favors (m+2) L T)
    (eq : loss (m+2) L D T (fun i => R^i) (v+1) h = 0)
    (hn : ¬ ConstantOn (m+2) L T (v+1)) :
    (∀ X, Seed (ground (m+2) L) (v+1) X → (T X ↔ L 0 ∈ X)) ∨
    (∀ X, Seed (ground (m+2) L) (v+1) X → (T X ↔ L 0 ∈ X ∧ L 1 ∈ X)) := by
  have hw := geometric_weights hm hr hc
  obtain ⟨_,hb,_,h1,h0⟩ := equality_step hh ha hl hd hf ht hg hw eq hn
  have parent (i : ℕ) (hi : TightAt (m+1) h (child (m+2) (fun i => R^i)) i) : i = v := by
    obtain ⟨hi1,hi2⟩ := tight_parent hw hi
    have := (exp_tight hm hr hc hi1).2.1
    have := (exp_tight hm hr hc hi2).2.1
    omega
  have c0 : ConstantOn (m+1) (rest L) T (v+1) := by
    by_contra h
    have := parent _ (rigidity hh (by omega) hl.rest' (hd.trunc' L _)
      (hf.trunc' hl _) ht hg.drop hw.inherit h0 h)
    omega
  by_cases c1 : ConstantOn (m+1) (rest L) (incl L T) v
  · exact Or.inl (star hl (by omega) hg hn c0 c1)
  right
  rw [Nat.add_sub_cancel] at h1
  obtain ⟨hv,hb',_,h11,h10⟩ := equality_step hh (by omega) hl.rest' (hd.trunc' L _)
    (hf.trunc' hl _) (ht.incl' L) (hg.incl' hl) hw.inherit h1 c1
  have no (i : ℕ) (hi : TightAt m h (child (m+1) (child (m+2) (fun i => R^i))) i) : False := by
    obtain ⟨h1,h2⟩ := tight_parent hw.inherit hi
    have := parent _ h1
    have := parent _ h2
    omega
  have c10 : ConstantOn m (rest (rest L)) (incl L T) v := by
    by_contra hn'
    exact no _ (rigidity hh (by omega) hl.rest'.rest' ((hd.trunc' L _).trunc' _ _)
      ((hf.trunc' hl _).trunc' hl.rest' _) (ht.incl' L) (hg.incl' hl).drop hw.inherit.inherit h10 hn')
  have c11 : ConstantOn m (rest (rest L)) (incl (rest L) (incl L T)) (v-1) := by
    by_contra hn'
    exact no _ (rigidity hh (by omega) hl.rest'.rest' ((hd.trunc' L _).trunc' _ _)
      ((hf.trunc' hl _).trunc' hl.rest' _) ((ht.incl' L).incl' _) ((hg.incl' hl).incl' hl.rest')
      hw.inherit.inherit h11 hn')
  have st : ∀ X, Seed (ground (m+1) (rest L)) v X → (incl L T X ↔ rest L 0 ∈ X) := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
    exact star hl.rest' (by omega) (hg.incl' hl) c1 c10 c11
  intro X hx
  by_cases he : L 0 ∈ X
  · have he' := st _ (erase_head hx he)
    have ne : L 1 ≠ L 0 := fun h => by have := hl 1 (by omega) 0 (by omega) h; omega
    simpa [incl,rest,he,insert_erase,ne] using he'
  · exact iff_of_false (fun e => he (uses_head hl (by omega) (by omega) hg hn c0 X hx e))
      (fun e => he e.1)

end CrossUniform.Orders
