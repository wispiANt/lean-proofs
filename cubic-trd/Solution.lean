module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
Henning–Yeo 18.16. An elementary proof via Hall, partial colorings and
a count of private neighbors. No classification of cubic graphs is used.
-/

public section

open Finset Function
namespace CubicTRD
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def TD (G : SimpleGraph V) (s : Finset V) :=
  ∀ x, ∃ y ∈ s, G.Adj x y

def Goal (G : SimpleGraph V) :=
  ∃ s : Finset V, 2 * s.card ≤ Fintype.card V ∧ TD G s ∧
    ∀ x, x ∉ s → ∃ y, y ∉ s ∧ G.Adj x y

def load (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (x : V) :=
  (s.filter (G.Adj x)).card

omit [DecidableEq V] in
lemma degree3 (h : G.IsRegularOfDegree 3) (x : V) :
    (univ.filter (G.Adj x)).card = 3 := by
  have e : univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
  rw [e, G.card_neighborFinset_eq_degree, h x]

omit [DecidableEq V] in
lemma even_order (h : G.IsRegularOfDegree 3) : Fintype.card V % 2 = 0 := by
  have e := G.sum_degrees_eq_twice_card_edges
  simp_rw [show ∀ x, G.degree x = 3 from h] at e
  rw [sum_const, smul_eq_mul, card_univ] at e
  omega

omit [DecidableEq V] in
lemma mass (h : G.IsRegularOfDegree 3) (s : Finset V) :
    ∑ x, load G s x = s.card * 3 := by
  calc
    _ = ∑ x : V, ∑ y ∈ s, if G.Adj y x then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      rw [sum_boole]
      unfold load
      congr 1
      ext y
      simp [G.adj_comm]
    _ = _ := by
      rw [sum_comm]
      simp_rw [sum_boole, degree3 h]
      rw [sum_const, smul_eq_mul]
      rfl

omit [DecidableEq V] in
lemma le_three (h : G.IsRegularOfDegree 3) (s : Finset V) (x : V) :
    load G s x ≤ 3 := by
  rw [← degree3 h x]
  exact card_le_card (filter_subset_filter _ (subset_univ _))

omit [DecidableEq V] in
lemma full_adj (h : G.IsRegularOfDegree 3) {s : Finset V} {x y : V}
    (he : load G s x = 3) (ha : G.Adj x y) : y ∈ s := by
  have e : s.filter (G.Adj x) = univ.filter (G.Adj x) :=
    eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ _)) (by
      rw [degree3 h]; exact he.ge)
  exact (mem_filter.mp (e.symm ▸ (show y ∈ univ.filter (G.Adj x) by simp [ha]) :
    y ∈ s.filter (G.Adj x))).1

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma out_of_closed (hc : G.Connected) {a : V} {P : V → Prop} (ha : P a)
    (step : ∀ x y, P x → G.Adj x y → P y) (b : V) : P b := by
  have r := (G.reachable_iff_reflTransGen a b).mp (hc a b)
  induction r with
  | refl => exact ha
  | tail _ e ih => exact step _ _ ih e

omit [DecidableEq V] in
lemma hall_bound (h : G.IsRegularOfDegree 3) (s t : Finset V)
    (hn : ∀ x ∈ s, ∀ y, G.Adj x y → y ∈ t) :
    s.card ≤ t.card ∧ (s.card = t.card → ∀ y ∈ t, ∀ x, G.Adj y x → x ∈ s) := by
  have hz (x : V) (hx : x ∉ t) : load G s x = 0 := by
    unfold load
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun y hy e => hx (hn y hy x e.symm)
  have he : ∑ x ∈ t, load G s x = s.card * 3 := by
    rw [← mass h]
    exact sum_subset (subset_univ _) (fun x _ hx => hz x hx)
  have hu : ∑ _x ∈ t, (3 : ℕ) = t.card * 3 := by rw [sum_const, smul_eq_mul]
  have hb : ∀ x ∈ t, load G s x ≤ 3 := fun x _ => le_three h s x
  constructor
  · have e := sum_le_sum hb
    rw [he,hu] at e
    omega
  · intro eq y hy x hxy
    apply full_adj h _ hxy
    by_contra ne
    have lt := sum_lt_sum hb ⟨y,hy,lt_of_le_of_ne (hb y hy) ne⟩
    rw [he, hu, eq] at lt
    exact lt_irrefl _ lt

lemma assignment (h : G.IsRegularOfDegree 3) :
    ∃ f : V → V, Injective f ∧ ∀ x, G.Adj x (f x) := by
  have a : ∀ s : Finset V, s.card ≤ (s.biUnion (fun x => G.neighborFinset x)).card := by
    intro s
    exact (hall_bound h s _ (fun x hx y hxy =>
      mem_biUnion.mpr ⟨x,hx,by simpa using hxy⟩)).1
  obtain ⟨f,hf,hadj⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp a
  exact ⟨f,hf,fun x => by simpa using hadj x⟩

/-- At most two protected vertices. Every protected vertex sees another
protected vertex, and no vertex sees two of them. -/
structure Protection (G : SimpleGraph V) (p : Finset V) : Prop where
  small : p.card ≤ 2
  mate : ∀ x ∈ p, ∃ y ∈ p, G.Adj x y
  sparse : ∀ x, ∀ a ∈ p, ∀ b ∈ p, G.Adj x a → G.Adj x b → a = b

/-- Minimize a total dominating set inside the red set, retaining p.
If this costs more than half, equality in the incidence count permits
deleting both protected vertices at once. -/
lemma shrink (h : G.IsRegularOfDegree 3) (p r : Finset V)
    (hp : Protection G p) (sub : p ⊆ r) (td : TD G r)
    (blue : ∀ x, x ∉ p → ∃ y, y ∉ r ∧ G.Adj x y) : Goal G := by
  classical
  let family := (univ : Finset (Finset V)).filter fun s => p ⊆ s ∧ s ⊆ r ∧ TD G s
  have hr : r ∈ family := mem_filter.mpr ⟨mem_univ _,sub,Subset.rfl,td⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image family Finset.card ⟨r,hr⟩
  obtain ⟨_,ps,sr,dom⟩ := mem_filter.mp hs
  have outside (t : Finset V) (ts : t ⊆ s) (x : V) (hx : x ∉ p) :
      ∃ y, y ∉ t ∧ G.Adj x y := by
    obtain ⟨y,hy,hxy⟩ := blue x hx
    exact ⟨y,fun m => hy (sr (ts m)),hxy⟩
  by_cases ok : 2 * s.card ≤ Fintype.card V
  · exact ⟨s,ok,dom,fun x hx => outside s Subset.rfl x (fun m => hx (ps m))⟩
  -- u consists of vertices seeing just one selected neighbor.
  -- e consists of those unique neighbors, so its size is at most that of u.
  let u := univ.filter (fun x => load G s x = 1)
  let e := u.biUnion (fun x => s.filter (G.Adj x))
  have eu : e.card ≤ u.card := by
    calc
      _ ≤ ∑ x ∈ u, (s.filter (G.Adj x)).card := card_biUnion_le
      _ = ∑ _x ∈ u, (1 : ℕ) := sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
      _ = _ := by simp
  have count : 3 * s.card + u.card ≤ 2 * Fintype.card V + p.card := by
    have point (x : V) : load G s x + (if x ∈ u then 1 else 0) ≤
        2 + (if x ∈ p then 1 else 0) := by
      by_cases one : load G s x = 1
      · simp [u,one]
      have le := le_three h s x
      have zero : x ∉ u := fun m => one (mem_filter.mp m).2
      rw [ite_eq_right zero]
      split
      · omega
      · rename_i hx
        obtain ⟨y,hy,hxy⟩ := outside s Subset.rfl x hx
        have ne : load G s x ≠ 3 := fun m => hy (full_adj h m hxy)
        omega
    have boole (t : Finset V) : ∑ x : V, (if x ∈ t then 1 else 0 : ℕ) = t.card :=
      (card_eq_sum_ite (subset_univ t)).symm
    have hz := sum_le_sum (s := univ) fun x _ => point x
    rw [sum_add_distrib, sum_add_distrib, mass h, boole, boole, sum_const,
      smul_eq_mul, card_univ] at hz
    omega
  -- Every unprotected selected vertex must be essential by minimality.
  have cover : s ⊆ e ∪ p := by
    intro v hv
    by_cases vp : v ∈ p
    · exact mem_union_right _ vp
    have fail : ¬ TD G (s.erase v) := by
      intro ht
      have mem : s.erase v ∈ family := mem_filter.mpr
        ⟨mem_univ _, fun x hx => mem_erase.mpr
          ⟨fun eq => vp (eq ▸ hx), ps hx⟩, (erase_subset _ _).trans sr, ht⟩
      exact (card_erase_lt_of_mem hv).not_ge (hmin _ mem)
    unfold TD at fail
    push Not at fail
    obtain ⟨x,hx⟩ := fail
    obtain ⟨y,hy,hxy⟩ := dom x
    have eq (z : V) (hz : z ∈ s) (a : G.Adj x z) : z = v :=
      by_contra fun ne => hx z (mem_erase.mpr ⟨ne,hz⟩) a
    have xy := eq y hy hxy
    subst y
    have one : s.filter (G.Adj x) = {v} := by
      ext z
      rw [mem_filter,mem_singleton]
      exact ⟨fun m => eq z m.1 m.2, fun m => m.symm ▸ And.intro hv hxy⟩
    have xu : x ∈ u := mem_filter.mpr ⟨mem_univ _, by simp [load,one]⟩
    exact mem_union_left _ (mem_biUnion.mpr ⟨x,xu,mem_filter.mpr ⟨hv,hxy⟩⟩)
  have nEven := even_order h
  have cap := hp.small
  have lc := card_le_card cover
  have uc := card_union_add_card_inter e p
  -- The order is even. Above half we have 4|s| ≥ 2|V|+4, forcing
  -- equality in |s| ≤ |e| + |p| and therefore disjointness.
  have dis : (e ∩ p).card = 0 := by omega
  refine ⟨s \ p, ?_, ?_, ?_⟩
  · rw [card_sdiff_of_subset ps]
    omega
  · intro x
    by_contra none
    have only (y : V) (hy : y ∈ s) (a : G.Adj x y) : y ∈ p :=
      by_contra fun np => none ⟨y,mem_sdiff.mpr ⟨hy,np⟩,a⟩
    obtain ⟨y,hy,a⟩ := dom x
    have one : s.filter (G.Adj x) = {y} := by
      ext z
      rw [mem_filter,mem_singleton]
      exact ⟨fun m => hp.sparse x z (only z m.1 m.2) y (only y hy a) m.2 a,
        fun m => m.symm ▸ And.intro hy a⟩
    have xu : x ∈ u := mem_filter.mpr ⟨mem_univ _,by simp [load,one]⟩
    have ye : y ∈ e := mem_biUnion.mpr ⟨x,xu,mem_filter.mpr ⟨hy,a⟩⟩
    exact (card_pos.mpr ⟨y,mem_inter.mpr ⟨ye,only y hy a⟩⟩).ne' dis
  · intro x _
    by_cases hx : x ∈ p
    · obtain ⟨y,hy,a⟩ := hp.mate x hx
      exact ⟨y,fun m => (mem_sdiff.mp m).2 hy,a⟩
    · exact outside _ sdiff_subset x hx

/-- The rows in I already have their required witnesses in the colored columns f(I).
A protected vertex is colored red and need not have a blue neighbor. -/
def Ready (G : SimpleGraph V) (p : Finset V) (f : V → V) (I : Finset V) (red : V → Prop) :=
  (∀ x ∈ p, x ∈ I.image f ∧ red x) ∧
  ∀ x ∈ I, (∃ y ∈ I.image f, red y ∧ G.Adj x y) ∧
    (x ∉ p → ∃ y ∈ I.image f, ¬ red y ∧ G.Adj x y)

omit [Fintype V] [DecidableRel G.Adj] in
lemma extend {p I : Finset V} {f : V → V} {r : V → Prop}
    (hf : Injective f) (a : ∀ x, G.Adj x (f x))
    (ready : Ready G p f I r) {x y : V} (hx : x ∉ I) (hy : y ∈ I.image f)
    (edge : G.Adj x y) : ∃ r', Ready G p f (insert x I) r' := by
  let r' := fun z => if z = f x then ¬r y else r z
  have keep {z} (hz : z ∈ I.image f) : r' z = r z := by
    have ne : z ≠ f x := by
      rintro rfl
      obtain ⟨i,hi,eq⟩ := mem_image.mp hz
      exact hx (hf eq ▸ hi)
    simp [r',ne]
  have inc : I.image f ⊆ (insert x I).image f := image_mono f (subset_insert _ _)
  have col : f x ∈ (insert x I).image f := mem_image_of_mem _ (mem_insert_self _ _)
  refine ⟨r', fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨m,t⟩ := ready.1 z hz
    exact ⟨inc m,by rwa [keep m]⟩
  · rcases mem_insert.mp hz with eq|old
    · subst z
      by_cases ry : r y
      · exact ⟨⟨y,inc hy,by rwa [keep hy],edge⟩,
          fun _ => ⟨f x,col,by simp [r',ry],a x⟩⟩
      · exact ⟨⟨f x,col,by simp [r',ry],a x⟩,
          fun _ => ⟨y,inc hy,by rwa [keep hy],edge⟩⟩
    · obtain ⟨⟨w,hw,rw',zw⟩,other⟩ := ready.2 z old
      refine ⟨⟨w,inc hw,by rwa [keep hw],zw⟩,fun np => ?_⟩
      obtain ⟨v,hv,rv,zv⟩ := other np
      exact ⟨v,inc hv,by rwa [keep hv],zv⟩

/-- A maximal partial coloring cannot stop early. If no extension is
possible, the intersection of the processed rows and colored columns
is nonempty and closed under taking neighbors. -/
lemma grow (hc : G.Connected) (h : G.IsRegularOfDegree 3)
    {p I : Finset V} {f : V → V} {r : V → Prop}
    (hp : Protection G p) (hf : Injective f) (a : ∀ x, G.Adj x (f x))
    (ready : Ready G p f I r) {v : V} (iv : v ∈ I) (fv : f v ∈ I) : Goal G := by
  classical
  let family := (univ : Finset (Finset V)).filter fun J =>
    I ⊆ J ∧ ∃ c, Ready G p f J c
  have base : I ∈ family := mem_filter.mpr ⟨mem_univ _,Subset.rfl,r,ready⟩
  obtain ⟨J,m,mx⟩ := exists_max_image family Finset.card ⟨I,base⟩
  obtain ⟨_,sub,c,ok⟩ := mem_filter.mp m
  have close : ∀ y ∈ J.image f, ∀ x, G.Adj y x → x ∈ J := by
    intro y hy x e
    by_contra nx
    have bigger : insert x J ∈ family := mem_filter.mpr
      ⟨mem_univ _,sub.trans (subset_insert _ _),extend hf a ok nx hy e.symm⟩
    have bad := mx _ bigger
    rw [card_insert_of_notMem nx] at bad
    omega
  have other := (hall_bound h _ _ close).2 (card_image_of_injective _ hf)
  have all (x : V) : x ∈ J ∧ x ∈ J.image f :=
    out_of_closed (P := fun y => y ∈ J ∧ y ∈ J.image f) hc
      (a := f v) ⟨sub fv,mem_image_of_mem f (sub iv)⟩
      (fun i j hi ij => ⟨close i hi.2 j ij,other i hi.1 j ij⟩) x
  apply shrink h p (univ.filter c) hp
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _,(ok.1 x hx).2⟩
  · intro x
    obtain ⟨y,_,cy,xy⟩ := (ok.2 x (all x).1).1
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,cy⟩,xy⟩
  · intro x nx
    obtain ⟨y,_,cy,xy⟩ := (ok.2 x (all x).1).2 nx
    exact ⟨y,fun m' => cy (mem_filter.mp m').2,xy⟩

omit [DecidableEq V] in
lemma three_neighbors (h : G.IsRegularOfDegree 3) {x a b c : V}
    (ha : G.Adj x a) (hb : G.Adj x b) (hd : G.Adj x c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {z : V} (hz : G.Adj x z) :
    z = a ∨ z = b ∨ z = c := by
  classical
  have e : ({a,b,c} : Finset V) = univ.filter (G.Adj x) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl <;> simp [ha,hb,hd]
    · rw [degree3 h]
      simp [ab,ac,bc]
  have m : z ∈ ({a,b,c} : Finset V) := by rw [e]; simp [hz]
  simpa using m

lemma safe_pair (hc : G.Connected) (h : G.IsRegularOfDegree 3)
    {f : V → V} (hf : Injective f) (a : ∀ x, G.Adj x (f x))
    {u v : V} (uv : f u = v) (vu : f v = u)
    (safe : ∀ z, G.Adj z u → G.Adj z v → False) : Goal G := by
  have edge : G.Adj u v := uv ▸ a u
  let p : Finset V := {u,v}
  have pair (x : V) (hx : x ∈ p) : f x ∈ p := by
    simp only [p,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp [p,uv,vu]
  have hp : Protection G p := by
    refine ⟨by simp [p,edge.ne],fun x hx => ⟨f x,pair x hx,a x⟩,?_⟩
    intro x i hi j hj xi xj
    simp only [p,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · rfl
    · exact (safe x xi xj).elim
    · exact (safe x xj xi).elim
    · rfl
  have ready : Ready G p f p (fun _ => True) := by
    refine ⟨fun x hx => ⟨?_,trivial⟩,fun x hx =>
      ⟨⟨f x,mem_image_of_mem _ hx,trivial,a x⟩,fun np => (np hx).elim⟩⟩
    simp only [p,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mem_image.mpr ⟨v,by simp [p],vu⟩
    · exact mem_image.mpr ⟨u,by simp [p],uv⟩
  exact grow hc h hp hf a ready (v := u) (by simp [p]) (by simp [p,uv])

lemma diamond (hc : G.Connected) (h : G.IsRegularOfDegree 3)
    {f : V → V} (hf : Injective f) (a : ∀ x, G.Adj x (f x))
    {u v w x : V} (uv : f u = v) (vu : f v = u) (wx : f w = x) (xw : f x = w)
    (wu : G.Adj w u) (wv : G.Adj w v) (xu : G.Adj x u) : Goal G := by
  have e : G.Adj u v := uv ▸ a u
  have b : G.Adj w x := wx ▸ a w
  have xv : x ≠ v := fun eq => wu.ne (hf (wx.trans (eq.trans uv.symm)))
  let I : Finset V := {u,v,w,x}
  have iu : u ∈ I.image f := mem_image.mpr ⟨v,by simp [I],vu⟩
  have iv : v ∈ I.image f := mem_image.mpr ⟨u,by simp [I],uv⟩
  have iw : w ∈ I.image f := mem_image.mpr ⟨x,by simp [I],xw⟩
  have ix : x ∈ I.image f := mem_image.mpr ⟨w,by simp [I],wx⟩
  have hp : Protection G ∅ := ⟨by simp,by simp,by simp⟩
  have ready : Ready G ∅ f I (fun z => z = u ∨ z = v) := by
    refine ⟨by simp,?_⟩
    intro z hz
    simp only [I,mem_insert,mem_singleton] at hz
    have nw := not_or.mpr (And.intro wu.ne wv.ne)
    have nx := not_or.mpr (And.intro xu.ne xv)
    rcases hz with rfl|rfl|rfl|rfl
    · exact ⟨⟨v,iv,.inr rfl,e⟩,fun _ => ⟨w,iw,nw,wu.symm⟩⟩
    · exact ⟨⟨u,iu,.inl rfl,e.symm⟩,fun _ => ⟨w,iw,nw,wv.symm⟩⟩
    · exact ⟨⟨u,iu,.inl rfl,wu⟩,fun _ => ⟨x,ix,nx,b⟩⟩
    · exact ⟨⟨u,iu,.inl rfl,xu⟩,fun _ => ⟨w,iw,nw,b.symm⟩⟩
  exact grow hc h hp hf a ready (v := u) (by simp [I]) (by simp [I,uv])

/-- Start at a transposition. If it lies in a triangle, the third vertex
and its remaining neighbor must be another transposition. Two unsafe
pairs give a diamond whose vertices can already see both colors. -/
lemma from_pair (hc : G.Connected) (h : G.IsRegularOfDegree 3)
    {f : V → V} (hf : Injective f) (a : ∀ x, G.Adj x (f x))
    {u v : V} (uv : f u = v) (vu : f v = u) : Goal G := by
  by_cases b : ∃ w, G.Adj w u ∧ G.Adj w v
  case neg => exact safe_pair hc h hf a uv vu (fun z d e => b ⟨z,d,e⟩)
  obtain ⟨w,wu,wv⟩ := b
  let x := f w
  have wx : G.Adj w x := a w
  have xu : x ≠ u := fun eq => wv.ne (hf (eq.trans vu.symm))
  have xv : x ≠ v := fun eq => wu.ne (hf (eq.trans uv.symm))
  have edge : G.Adj u v := uv ▸ a u
  have opts := @three_neighbors V _ G _ h w u v x wu wv wx edge.ne xu.symm xv.symm
  obtain ⟨z,hz⟩ := (Finite.surjective_of_injective hf) w
  have wz : G.Adj w z := by simpa [hz] using (a z).symm
  have xw : f x = w := by
    rcases opts wz with rfl|rfl|eq
    · exact (wv.ne (hz.symm.trans uv)).elim
    · exact (wu.ne (hz.symm.trans vu)).elim
    · exact eq ▸ hz
  by_cases c : ∃ y, G.Adj y w ∧ G.Adj y x
  case neg => exact safe_pair hc h hf a (u := w) (v := x) rfl xw (fun y d e => c ⟨y,d,e⟩)
  obtain ⟨y,yw,yx⟩ := c
  rcases opts yw.symm with rfl|rfl|eq
  · exact diamond hc h hf a uv vu rfl xw wu wv yx.symm
  · exact diamond hc h hf a vu uv rfl xw wv wu yx.symm
  · exact (yx.ne eq).elim

/-! Producing a neighbor permutation with a transposition.
Pair an even orbit, or join two adjacent odd orbits across an edge. -/

def Paired (G : SimpleGraph V) (s : Finset V) :=
  ∃ g : V → V, ∀ x ∈ s, g x ∈ s ∧ G.Adj x (g x) ∧ g (g x) = x

omit [Fintype V] [DecidableRel G.Adj] in
lemma join_pairs {s t : Finset V} (hs : Paired G s) (ht : Paired G t)
    (apart : Disjoint s t) : Paired G (s ∪ t) := by
  obtain ⟨g,hg⟩ := hs
  obtain ⟨k,hk⟩ := ht
  refine ⟨fun x => if x ∈ s then g x else k x, ?_⟩
  intro x hx
  rcases mem_union.mp hx with a | b
  · obtain ⟨m,e,r⟩ := hg x a
    simp only [a, ↓reduceIte, m]
    exact ⟨mem_union_left _ m,e,r⟩
  · obtain ⟨m,e,r⟩ := hk x b
    have n : x ∉ s := fun z => disjoint_left.mp apart z b
    have k' : k x ∉ s := fun z => disjoint_left.mp apart z m
    simp only [n, ↓reduceIte, k']
    exact ⟨mem_union_right _ m,e,r⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma plus_pair {s : Finset V} {a b : V} (hs : Paired G s)
    (ha : a ∉ s) (hb : b ∉ s) (ab : G.Adj a b) : Paired G (insert a (insert b s)) := by
  have two : Paired G {a,b} := by
    refine ⟨fun x => if x = a then b else a,?_⟩
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp [ab,ab.symm,ab.ne.symm]
  have apart : Disjoint ({a,b} : Finset V) s := by simp [ha,hb]
  simpa using join_pairs two hs apart

def seg (f : V → V) (x : V) (n : ℕ) : Finset V :=
  (range n).image fun i => f^[i] x

noncomputable def orbit (f : V → V) (x : V) := seg f x (minimalPeriod f x)

omit [Fintype V] in
lemma fresh {f : V → V} {x : V} {k n : ℕ} (kn : k ≤ n) (hn : n < minimalPeriod f x) :
    f^[n] x ∉ seg f x k := by
  intro hm
  obtain ⟨i,hi,e⟩ := mem_image.mp hm
  have il := lt_of_lt_of_le (mem_range.mp hi) kn
  exact il.ne ((iterate_eq_iterate_iff_of_lt_minimalPeriod (il.trans hn) hn).mp e)

omit [Fintype V] [DecidableRel G.Adj] in
lemma pair_tail {f : V → V} (a : ∀ x, G.Adj x (f x)) (x : V)
    (k d : ℕ) (bound : k + 2*d ≤ minimalPeriod f x) :
    Paired G (seg f x (k + 2*d) \ seg f x k) := by
  have step (i : ℕ) : seg f x (i+1) = insert (f^[i] x) (seg f x i) := by
    simp [seg, range_add_one]
  induction d with
  | zero =>
    simp only [mul_zero,add_zero,sdiff_self]
    exact ⟨id,by simp⟩
  | succ d ih =>
    let n := k + 2*d
    have b : n+1 < minimalPeriod f x := by unfold n; omega
    have b' : n < minimalPeriod f x := by omega
    rw [show k + 2*(d+1) = n+1+1 by unfold n; omega,step,step,
      insert_sdiff_of_notMem _ (fresh (by unfold n; omega) b),
      insert_sdiff_of_notMem _ (fresh (by unfold n; omega) b')]
    apply plus_pair (ih (by omega))
    · exact fun m => fresh (by change n ≤ n+1; omega) b (mem_sdiff.mp m).1
    · exact fun m => fresh le_rfl b' (mem_sdiff.mp m).1
    · rw [iterate_succ_apply']
      exact (a _).symm

lemma self_orbit {f : V → V} (hf : Injective f) (x : V) : x ∈ orbit f x := by
  exact mem_image.mpr ⟨0,mem_range.mpr (minimalPeriod_pos_of_mem_periodicPts
    (hf.mem_periodicPts x)),rfl⟩

lemma orbit_closed {f : V → V} (hf : Injective f) (x : V) :
    ∀ y ∈ orbit f x, f y ∈ orbit f x := by
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  rw [← iterate_succ_apply' f i x]
  exact mem_image.mpr ⟨(i+1) % minimalPeriod f x,mem_range.mpr
    (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts x))),
    iterate_mod_minimalPeriod_eq⟩

omit [Fintype V] in
lemma back_closed {f : V → V} (hf : Injective f) {s : Finset V}
    (closed : ∀ y ∈ s, f y ∈ s) {y : V} (hy : f y ∈ s) : y ∈ s := by
  have eq : s.image f = s := eq_of_subset_of_card_le
    (image_subset_iff.mpr closed) (card_image_of_injective s hf).ge
  obtain ⟨z,hz,ez⟩ := mem_image.mp (show f y ∈ s.image f by rwa [eq])
  exact hf ez ▸ hz

/-- Replace the permutation on a union of orbits by a pairing. -/
lemma finish (hc : G.Connected) (h : G.IsRegularOfDegree 3)
    {f : V → V} (hf : Injective f) (a : ∀ x, G.Adj x (f x)) {s : Finset V}
    (ne : s.Nonempty) (closed : ∀ y ∈ s, f y ∈ s) (hs : Paired G s) : Goal G := by
  obtain ⟨g,hg⟩ := hs
  let k := fun x => if x ∈ s then g x else f x
  have inj : Injective k := by
    intro x y e
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [k,hx,hy] at e
    · exact (hg x hx).2.2.symm.trans ((congrArg g e).trans (hg y hy).2.2)
    · exact (hy (back_closed hf closed (e ▸ (hg x hx).1))).elim
    · exact (hx (back_closed hf closed (e.symm ▸ (hg y hy).1))).elim
    · exact hf e
  have adj (x : V) : G.Adj x (k x) := by
    unfold k
    split
    · exact (hg x ‹_›).2.1
    · exact a x
  obtain ⟨x,hx⟩ := ne
  exact from_pair hc h inj adj (u := x) (v := g x) (by simp [k,hx])
    (by simp [k,(hg x hx).1,(hg x hx).2.2])

/-- The entire construction. -/
theorem bound (hc : G.Connected) (h : G.IsRegularOfDegree 3) : Goal G := by
  obtain ⟨f,hf,a⟩ := assignment h
  by_cases heven : ∃ x, minimalPeriod f x % 2 = 0
  · obtain ⟨x,hx⟩ := heven
    apply finish hc h hf a ⟨x,self_orbit hf x⟩ (orbit_closed hf x)
    have eq : 0 + 2 * (minimalPeriod f x / 2) = minimalPeriod f x := by omega
    have q := pair_tail a x 0 (minimalPeriod f x / 2) eq.le
    rw [eq] at q
    have zero : seg f x 0 = ∅ := by simp [seg]
    rwa [zero,sdiff_empty] at q
  -- Otherwise every orbit is odd. The even order forces a proper orbit,
  -- and connectedness gives an edge between two distinct orbits.
  have odd (x : V) : minimalPeriod f x % 2 ≠ 0 := fun e => heven ⟨x,e⟩
  have rest (x : V) : Paired G (orbit f x \ {x}) := by
    have o := odd x
    have eq : 1 + 2 * (minimalPeriod f x / 2) = minimalPeriod f x := by omega
    have q := pair_tail a x 1 (minimalPeriod f x / 2) eq.le
    rw [eq] at q
    have one : seg f x 1 = {x} := by simp [seg]
    rwa [one] at q
  obtain ⟨x⟩ := hc.nonempty
  let t := orbit f x
  have cross : ∃ u ∈ t, ∃ v, G.Adj u v ∧ v ∉ t := by
    by_contra none
    have all (y : V) : y ∈ t := out_of_closed (P := fun z => z ∈ t) hc (self_orbit hf x)
      (fun u v hu e => by_contra fun nv => none ⟨u,hu,v,e,nv⟩) y
    have card : t.card = minimalPeriod f x := by
      unfold t orbit seg
      rw [card_image_of_injOn,card_range]
      intro i hi j hj eq
      exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp hi)
        (mem_range.mp hj)).mp eq
    rw [show t = univ from eq_univ_of_forall all,card_univ] at card
    exact odd x (card ▸ even_order h)
  obtain ⟨u,hu,v,uv,nv⟩ := cross
  have left : orbit f u ⊆ t := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    clear hy hi
    induction i with
    | zero => exact hu
    | succ i ih => rw [iterate_succ_apply']; exact orbit_closed hf x _ ih
  have right (y : V) (hy : y ∈ orbit f v) : y ∉ t := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    clear hy hi
    induction i with
    | zero => exact nv
    | succ i ih =>
      rw [iterate_succ_apply']
      exact fun m => ih (back_closed hf (orbit_closed hf x) m)
  have apart : Disjoint (orbit f u \ {u}) (orbit f v \ {v}) :=
    disjoint_left.mpr fun y yl yr => right y (mem_sdiff.mp yr).1 (left (mem_sdiff.mp yl).1)
  have up : u ∉ (orbit f u \ {u}) ∪ (orbit f v \ {v}) := by
    intro m
    rcases mem_union.mp m with p|p
    · exact (mem_sdiff.mp p).2 (mem_singleton_self _)
    · exact right _ (mem_sdiff.mp p).1 hu
  have vp : v ∉ (orbit f u \ {u}) ∪ (orbit f v \ {v}) := by
    intro m
    rcases mem_union.mp m with p|p
    · exact nv (left (mem_sdiff.mp p).1)
    · exact (mem_sdiff.mp p).2 (mem_singleton_self _)
  have both := plus_pair (join_pairs (rest u) (rest v) apart) up vp uv
  have eq : insert u (insert v ((orbit f u \ {u}) ∪ (orbit f v \ {v}))) =
      orbit f u ∪ orbit f v := by
    have uu := self_orbit hf u
    have vv := self_orbit hf v
    ext y
    simp only [mem_insert,mem_union,mem_sdiff,mem_singleton]
    by_cases yu : y = u
    · subst y; simp [uu]
    by_cases yv : y = v
    · subst y; simp [vv]
    simp [yu,yv]
  rw [eq] at both
  refine finish hc h hf a ⟨u,mem_union_left _ (self_orbit hf u)⟩ ?_ both
  intro y m
  rcases mem_union.mp m with p|p
  · exact mem_union_left _ (orbit_closed hf u y p)
  · exact mem_union_right _ (orbit_closed hf v y p)

end CubicTRD

/-- Henning and Yeo, Total Domination in Graphs, Conjecture 18.16, p. 155. -/
theorem henningYeo_18_16 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (h3 : G.IsRegularOfDegree 3) :
    ∃ S : Finset V, 2 * S.card ≤ Fintype.card V ∧
      (∀ v, ∃ w ∈ S, G.Adj v w) ∧
      ∀ v, v ∉ S → ∃ w, w ∉ S ∧ G.Adj v w := by
  classical
  exact CubicTRD.bound hc h3
