module
public import OrderCore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace OrderGap
variable {n h k : ℕ}

abbrev Flag (h k : ℕ) := Drawing h × Drawing k
abbrev Slot (h k : ℕ) := Fin h ⊕ Fin k
abbrev Board (h k : ℕ) := Drawing h × Drawing k × Drawing k

def atSlot (x : Flag h k) : Slot h k → Point := Sum.elim x.1 x.2

def site (x : Board h k) (b : Bool) : Drawing k := if b then x.2.2 else x.2.1

def row (x : Board h k) (b : Bool) : Flag h k := (x.1, site x b)

def S (x y : ℝ) : Prop := (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0)

@[refl] theorem S.refl (x : ℝ) : S x x := ⟨Iff.rfl,Iff.rfl⟩

variable {x y z : ℝ}
theorem S.symm (a : S x y) : S y x := ⟨a.1.symm,a.2.symm⟩
theorem S.trans (a : S x y) (b : S y z) : S x z := ⟨a.1.trans b.1,a.2.trans b.2⟩
theorem S.neg (a : S x y) : S (-x) (-y) := by simpa [S, and_comm] using a
theorem S.of_pos (a : 0 < x) (b : 0 < y) : S x y :=
  ⟨iff_of_true a b, iff_of_false a.not_gt b.not_gt⟩
theorem S.of_neg (a : x < 0) (b : y < 0) : S x y :=
  ⟨iff_of_false a.not_gt b.not_gt, iff_of_true a b⟩

theorem rot (a b c : Point) : det a b c = det b c a := by unfold det; ring
theorem sw (a b c : Point) : det a b c = -det b a c := by unfold det; ring
theorem sw' (a b c : Point) : det a b c = -det a c b := by unfold det; ring

def flagEvent (f : Flag h k) : Set (Flag h k) :=
  {g | ∀ a b c, 0 < det (atSlot g a) (atSlot g b) (atSlot g c) ↔
    0 < det (atSlot f a) (atSlot f b) (atSlot f c)}

theorem matched {g f : Flag h k} (hg : g ∈ flagEvent f) (a b c : Slot h k) :
    S (det (atSlot g a) (atSlot g b) (atSlot g c))
      (det (atSlot f a) (atSlot f b) (atSlot f c)) := by
  refine ⟨hg a b c, ?_⟩
  rw [sw, sw (atSlot f a), neg_lt_zero, neg_lt_zero]
  exact hg b a c

def fits (x : Board h k) (f : Flag h k) := ∀ b, row x b ∈ flagEvent f

def Triangle (v : Fin k → Fin 3 → Fin h) (f : Flag h k) (i : Fin k) (q : Point) :=
  Inside (f.1 (v i 0)) (f.1 (v i 1)) (f.1 (v i 2)) q

def Clear (v : Fin k → Fin 3 → Fin h) (f : Flag h k) (i : Fin k) (a b : Slot h k) :=
  det (atSlot f a) (atSlot f b) (f.2 i) ≠ 0 ∧
    ∀ l, S (det (atSlot f a) (atSlot f b) (f.1 (v i l)))
      (det (atSlot f a) (atSlot f b) (f.2 i))

/-- In the reference flag, the third anchor may be incident to one of
the two triangles. Only the other triangle must then be clear. -/
structure Protected (v : Fin k → Fin 3 → Fin h) (f : Flag h k) : Prop where
  inner : ∀ i, Triangle v f i (f.2 i)
  anchor : ∀ i j, i ≠ j → ∀ a, Clear v f i (.inr j) (.inl a) ∨
    Clear v f j (.inr i) (.inl a)
  sites : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → Clear v f i (.inr j) (.inr l)
  uniform : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
    (∀ a b, 0 < det (f.2 i) (f.1 (v j a)) (f.1 (v l b))) ∨
    (∀ a b, 0 < det (f.2 i) (f.1 (v l b)) (f.1 (v j a)))

variable {v : Fin k → Fin 3 → Fin h} {f : Flag h k} {d : Board h k}

theorem inner_of (hf : Protected v f) (hd : fits d f) (i : Fin k) (b : Bool) :
    Inside (d.1 (v i 0)) (d.1 (v i 1)) (d.1 (v i 2)) (site d b i) := by
  obtain ⟨a,c,e,g⟩ := hf.inner i
  have h := hd b
  exact ⟨(h (.inl _) (.inl _) (.inl _)).mpr a, (h (.inl _) (.inl _) (.inr _)).mpr c,
    (h (.inl _) (.inl _) (.inr _)).mpr e, (h (.inl _) (.inl _) (.inr _)).mpr g⟩

theorem replace_site (hf : Protected v f) (hd : fits d f)
    {i : Fin k} {a b : Slot h k} (clear : Clear v f i a b) (t u : Bool) :
    S (det (atSlot (row d t) a) (atSlot (row d t) b) (site d u i))
      (det (atSlot f a) (atSlot f b) (f.2 i)) := by
  have hs (l) := (matched (hd t) a b (.inl (v i l))).trans (clear.2 l)
  have h := inner_of hf hd i u
  rcases clear.1.lt_or_gt with neg | pos
  · apply S.of_neg _ neg
    rw [sw, neg_lt_zero]
    have hn (l) := (hs l).2.mpr neg
    simp_rw [sw (atSlot (row d t) a), neg_lt_zero] at hn
    exact h.side _ _ (hn 0) (hn 1) (hn 2)
  exact S.of_pos (h.side _ _ ((hs 0).1.mpr pos) ((hs 1).1.mpr pos)
    ((hs 2).1.mpr pos)) pos

abbrev Name (h k : ℕ) := Fin h ⊕ (Fin k × Bool)

def get (d : Board h k) : Name h k → Point :=
  Sum.elim d.1 fun z => site d z.2 z.1

def test (d d' : Board h k) (a b c : Name h k) :=
  S (det (get d a) (get d b) (get d c)) (det (get d' a) (get d' b) (get d' c))

variable {d' : Board h k} {a b c : Name h k}

theorem test.rotate (t : test d d' a b c) : test d d' c a b := by
  unfold test
  rw [rot, rot (get d' c)]
  exact t

theorem test.swap (t : test d d' a b c) : test d d' b a c := by
  unfold test
  rw [sw, sw (get d' b)]
  exact t.neg

def PairSame (d d' : Board h k) := ∀ i z,
  test d d' (.inr (i,false)) (.inr (i,true)) z

theorem pair_test (pair : PairSame d d') (i : Fin k) (t u : Bool) (z : Name h k) :
    test d d' (.inr (i,t)) (.inr (i,u)) z := by
  cases t <;> cases u
  · simp [test, get, det, S]
  · exact pair i z
  · exact (pair i z).swap
  simp [test, get, det, S]

variable (hf : Protected v f) (hd : fits d f) (he : fits d' f) (pair : PairSame d d')
include hf hd he pair

theorem two_sites (i j : Fin k) (t u : Bool) (z : Fin h) :
    test d d' (.inr (i,t)) (.inr (j,u)) (.inl z) := by
  by_cases h : i = j
  · subst j
    exact pair_test pair i t u _
  rcases hf.anchor i j h z with h | h
  · apply test.rotate
    exact (replace_site hf hd h u t).trans (replace_site hf he h u t).symm
  apply test.swap
  apply test.rotate
  exact (replace_site hf hd h t u).trans (replace_site hf he h t u).symm

theorem three_sites (i j l : Fin k) (t u w : Bool) :
    test d d' (.inr (i,t)) (.inr (j,u)) (.inr (l,w)) := by
  by_cases a : i = j
  · subst j
    exact pair_test pair i t u _
  by_cases b : i = l
  · subst l
    exact (pair_test pair i w t _).rotate.rotate
  by_cases c : j = l
  · subst l
    exact (pair_test pair j u w _).rotate
  by_cases tu : t = u
  · subst u
    have h := hf.sites l i j (Ne.symm b) (Ne.symm c) a
    exact (replace_site hf hd h t w).trans (replace_site hf he h t w).symm
  by_cases uw : u = w
  · subst w
    have h := hf.sites i j l a b c
    apply test.rotate
    exact (replace_site hf hd h u t).trans (replace_site hf he h u t).symm
  have tw : t = w := by cases t <;> cases u <;> cases w <;> simp_all
  subst w
  have h := hf.sites j l i c (Ne.symm a) (Ne.symm b)
  apply test.rotate
  apply test.rotate
  exact (replace_site hf hd h t u).trans (replace_site hf he h t u).symm

theorem determined (a b c : Name h k) : test d d' a b c := by
  have one (i : Fin k) (t : Bool) (x y : Fin h) :
      test d d' (.inl x) (.inl y) (.inr (i,t)) :=
    (matched (hd t) (.inl x) (.inl y) (.inr i)).trans
      (matched (he t) (.inl x) (.inl y) (.inr i)).symm
  rcases a with a | ⟨i,t⟩ <;> rcases b with b | ⟨j,u⟩ <;> rcases c with c | ⟨l,w⟩
  · exact (matched (hd false) (.inl a) (.inl b) (.inl c)).trans
      (matched (he false) (.inl a) (.inl b) (.inl c)).symm
  · exact one l w a b
  · exact (one j u c a).rotate.rotate
  · exact (two_sites hf hd he pair j l u w a).rotate
  · exact (one i t b c).rotate
  · exact (two_sites hf hd he pair l i w t b).rotate.rotate
  · exact two_sites hf hd he pair i j t u c
  exact three_sites hf hd he pair i j l t u w

omit hf hd he pair

def index (e : Split n h k) : Name h k → Fin n
  | .inl i => e (.inl i)
  | .inr (i,false) => e (.inr (.inl i))
  | .inr (i,true) => e (.inr (.inr i))

theorem get_parts (e : Split n h k) (p : Drawing n) (a : Name h k) :
    get (parts e p) a = p (index e a) := by
  rcases a with a | ⟨a, _|_⟩ <;> rfl

theorem all_index (e : Split n h k) : Function.Surjective (index e) := by
  intro x
  obtain ⟨a, rfl⟩ := e.surjective x
  rcases a with i | i | i
  · exact ⟨.inl i,rfl⟩
  · exact ⟨.inr (i,false),rfl⟩
  exact ⟨.inr (i,true),rfl⟩

def inRow (b : Bool) : Slot h k → Name h k :=
  Sum.elim Sum.inl fun i => .inr (i,b)

theorem row_parts (e : Split n h k) (p : Drawing n) (t : Bool) (a : Slot h k) :
    atSlot (row (parts e p) t) a = p (index e (inRow t a)) := by
  rw [← get_parts e p (inRow t a)]
  cases a <;> rfl

theorem all_signs {p q : Drawing n} (eq : word p = word q) (i j l : Fin n) :
    0 < det (p i) (p j) (p l) ↔ 0 < det (q i) (q j) (q l) := by
  simpa [word] using congrFun (congrFun (congrFun eq i) j) l

theorem flag_transfer (e : Split n h k) {p q : Drawing n} (eq : word p = word q)
    (t : Bool) (m : row (parts e q) t ∈ flagEvent f) :
    row (parts e p) t ∈ flagEvent f := by
  intro a b c
  refine Iff.trans ?_ (m a b c)
  simp only [row_parts]
  exact all_signs eq _ _ _

def extensions (e : Split n h k) (f g : Flag h k) :
    Extension e (flagEvent f) (flagEvent g) := by
  classical
  let ok := fun w => ∃ p : Drawing n, Simple p ∧ word p = w ∧
    parts e p ∈ joint (flagEvent f) (flagEvent g)
  refine ⟨Finset.univ.filter ok, ?_, ?_⟩
  · intro w hw
    obtain ⟨p,hp,eq,_⟩ := (Finset.mem_filter.mp hw).2
    exact ⟨p,hp,eq⟩
  intro p hp
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  refine ⟨fun m => ⟨p,hp,rfl,m⟩, ?_⟩
  rintro ⟨q,_,eq,hq⟩
  exact ⟨flag_transfer e eq.symm false hq.1, flag_transfer e eq.symm true hq.2⟩

theorem flag_meas (f : Flag h k) : MeasurableSet (flagEvent f) := by
  have cont (a : Slot h k) : Continuous (fun g : Flag h k => atSlot g a) := by
    cases a <;> simp only [atSlot, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  unfold flagEvent
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun c => ?_
  have cd : Continuous (fun g : Flag h k => det (atSlot g a) (atSlot g b) (atSlot g c)) := by
    have := cont a
    have := cont b
    have := cont c
    unfold det
    fun_prop
  have hm := measurableSet_lt (measurable_const (a := (0 : ℝ))) cd.measurable
  by_cases p : 0 < det (atSlot f a) (atSlot f b) (atSlot f c)
  · simp only [p, iff_true]
    exact hm
  simp only [p, iff_false]
  exact hm.compl

def makeStar (e : Split n h k) (p : Drawing n) (hp : Simple p) (i : Fin k) : Star h where
  u := site (parts e p) false i
  v := site (parts e p) true i
  a := (parts e p).1
  free a := hp.2 (e (.inr (.inl i))) (e (.inr (.inr i))) (e (.inl a))
    (by simp) (by simp) (by simp)
  sep a b hab := hp.2 (e (.inr (.inl i))) (e (.inl a)) (e (.inl b))
    (by simp) (by simp) (by simp [hab])

theorem valid_star (e : Split n h k) (p : Drawing n) (hp : Simple p) (i : Fin k)
    (hf : Protected v f) (m : fits (parts e p) f) :
    (makeStar e p hp i).Valid (fun j : {j // j ≠ i} => v j)
      (fun j b => site (parts e p) b j) := by
  refine ⟨fun j b => inner_of hf m j b, ?_⟩
  intro j l ne
  rcases hf.uniform i j l j.property.symm l.property.symm (fun h => ne (Subtype.ext h)) with u|u
  · exact .inl fun a b => (m false (.inr i) (.inl (v j a)) (.inl (v l b))).mpr (u a b)
  exact .inr fun a b => (m false (.inr i) (.inl (v l b)) (.inl (v j a))).mpr (u a b)

theorem pair_same_of (d d' : Board h k)
    (ha : ∀ i a, 0 < det (site d false i) (site d true i) (d.1 a) ↔
      0 < det (site d' false i) (site d' true i) (d'.1 a))
    (hb : ∀ i j, j ≠ i → ∀ t, 0 < det (site d false i) (site d true i) (site d t j) ↔
      0 < det (site d' false i) (site d' true i) (site d' t j))
    (nz : ∀ i z, z ≠ Sum.inr (i,false) → z ≠ Sum.inr (i,true) →
      det (site d false i) (site d true i) (get d z) ≠ 0 ∧
      det (site d' false i) (site d' true i) (get d' z) ≠ 0) : PairSame d d' := by
  intro i z
  by_cases a : z = .inr (i,false)
  · subst z
    simp [test, get, det, S]
  by_cases b : z = .inr (i,true)
  · subst z
    simp [test, get, det, S, mul_comm]
  have h : 0 < det (site d false i) (site d true i) (get d z) ↔
      0 < det (site d' false i) (site d' true i) (get d' z) := by
    rcases z with z | ⟨j,t⟩
    · exact ha i z
    exact hb i j (by rintro rfl; cases t <;> contradiction) t
  obtain ⟨x,y⟩ := nz i z a b
  refine ⟨h, ?_⟩
  change det (site d false i) (site d true i) (get d z) < 0 ↔
    det (site d' false i) (site d' true i) (get d' z) < 0
  grind

theorem index_inj (e : Split n h k) : Function.Injective (index e) := by
  rintro (a|⟨a,_|_⟩) (b|⟨b,_|_⟩) <;> simp [index]

theorem pair_nz (e : Split n h k) {p : Drawing n} (hp : Simple p) (i : Fin k)
    (z : Name h k) (a : z ≠ Sum.inr (i,false)) (b : z ≠ Sum.inr (i,true)) :
    det (site (parts e p) false i) (site (parts e p) true i) (get (parts e p) z) ≠ 0 := by
  rw [get_parts]
  exact hp.2 (index e (.inr (i,false))) (index e (.inr (i,true))) (index e z)
    ((index_inj e).ne (by simp)) ((index_inj e).ne a.symm) ((index_inj e).ne b.symm)

theorem equal_bound (e : Split n h k) (r : Fin h) (hf : Protected v f) :
    (extensions e f f).words.card ≤ (8*h)^k := by
  let s := extensions e f f
  have pick (x : ↥s.words) : ∃ p : Drawing n, Simple p ∧ word p = x.val :=
    s.real x x.property
  choose p hp hw using pick
  have m (x : ↥s.words) : fits (parts e (p x)) f := by
    have h := (s.exactOn _ (hp x)).mpr ((hw x).symm ▸ x.property)
    intro t
    cases t
    · exact h.1
    exact h.2
  change s.words.card ≤ _
  rw [← Fintype.card_coe]
  refine paired_bound r (fun x i => makeStar e (p x) (hp x) i) v
    (fun x j t => site (parts e (p x)) t j) (fun x i => valid_star e _ _ i hf (m x)) ?_ ?_
  · intro x y i a b
    exact (m x false (.inr i) (.inl a) (.inl b)).trans (m y false (.inr i) (.inl a) (.inl b)).symm
  intro x y ha hb
  have ps := pair_same_of (parts e (p x)) (parts e (p y)) ha hb
    (fun i z a b => ⟨pair_nz e (hp x) i z a b, pair_nz e (hp y) i z a b⟩)
  apply Subtype.ext
  rw [← hw x, ← hw y]
  funext i j l
  obtain ⟨a,rfl⟩ := all_index e i
  obtain ⟨b,rfl⟩ := all_index e j
  obtain ⟨c,rfl⟩ := all_index e l
  have h := (determined hf (m x) (m y) ps a b c).1
  simp only [get_parts] at h
  simp only [word, h]
end OrderGap
