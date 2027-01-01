module

public import Critical
@[expose] public section

open SimpleGraph Function Finset
namespace NR

abbrev A (p : ℕ) := Fin (p+1)
abbrev Pos (p : ℕ) := Option Bool ⊕ (Bool × Fin p)
abbrev X (p r : ℕ) := A p ⊕ (Fin r × Pos p)

structure Chain (p r : ℕ) where
  hp : 3 ≤ p
  hr : 0 < r
  a : Fin r → A p
  b : Fin r → A p
  diff : ∀ i, a i ≠ b i
  link : ∀ i j : Fin r, i.val+1 = j.val → a i = b j

namespace Chain
variable {p r : ℕ} (C : Chain p r)
abbrev anc (a : A p) : X p r := .inl a
abbrev term (i : Fin r) (t : Option Bool) : X p r := .inr (i,.inl t)
abbrev priv (i : Fin r) (s : Bool) (j : Fin p) : X p r := .inr (i,.inr (s,j))
def v : Fin p := ⟨0,by have := C.hp; omega⟩
def w : Fin p := ⟨1,by have := C.hp; omega⟩
def u : Fin p := ⟨2,by have := C.hp; omega⟩
theorem vw : C.v ≠ C.w := by simp [v,w,Fin.ext_iff]
theorem uv : C.u ≠ C.v := by simp [u,v,Fin.ext_iff]
theorem uw : C.u ≠ C.w := by simp [u,w,Fin.ext_iff]

def side (i : Fin r) (s : Bool) := if s then C.b i else C.a i
theorem sd (i : Fin r) (s : Bool) : C.side i s ≠ C.side i (!s) := by
  cases s <;> simp [side,C.diff i,(C.diff i).symm]

def fst (i : Fin r) (s : Bool) (j : Fin p) : X p r :=
  if j = C.v ∨ j = C.w then term i (some s) else anc (C.side i s)
def snd (i : Fin r) (s : Bool) (j : Fin p) : X p r :=
  if j = C.v then term i none else anc (C.side i (!s))

inductive E : X p r → X p r → Prop
  | clique (a b : A p) (h : a ≠ b) : E (anc a) (anc b)
  | contact (i : Fin r) (t : Option Bool) (a : A p) (ha : a ≠ C.a i) (hb : a ≠ C.b i) :
    E (term i t) (anc a)
  | start (i : Fin r) (h : i.val = 0) : E (term i (some false)) (anc (C.b i))
  | finish (i : Fin r) (h : i.val+1 = r) : E (term i (some true)) (anc (C.a i))
  | bridge (i j : Fin r) (h : i.val+1 = j.val) : E (term i (some true)) (term j (some false))
  | inside (i : Fin r) (s : Bool) (j k : Fin p) (h : j ≠ k) : E (priv i s j) (priv i s k)
  | one (i : Fin r) (s : Bool) (j : Fin p) : E (priv i s j) (C.fst i s j)
  | two (i : Fin r) (s : Bool) (j : Fin p) : E (priv i s j) (C.snd i s j)

def graph : SimpleGraph (X p r) where
  Adj x y := C.E x y ∨ C.E y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := by
    have ne : ∀ x y, C.E x y → x ≠ y := by
      intro x y h
      cases h <;> simp [anc,term,priv,fst,snd] <;> (try split_ifs) <;> simp_all
    exact ⟨fun x h => ne x x (h.elim id id) rfl⟩

theorem bad : ¬ C.graph.Colorable (p+1) := by
  rintro ⟨f⟩
  have ok : ∀ {x y}, C.E x y → f x ≠ f y := fun e => f.valid (.inl e)
  let g : A p → A p := f ∘ anc
  have inj : Injective g := by
    intro x y h
    by_contra ne
    exact ok (.clique x y ne) h
  have choices (i : Fin r) (t : Option Bool) :
      f (term i t) = g (C.a i) ∨ f (term i t) = g (C.b i) := by
    obtain ⟨a,ha⟩ := Finite.surjective_of_injective inj (f (term i t))
    by_cases ea : a = C.a i
    · exact .inl (ea ▸ ha.symm)
    by_cases eb : a = C.b i
    · exact .inr (eb ▸ ha.symm)
    exact (ok (.contact i t a ea eb) ha.symm).elim
  have half (i : Fin r) (s : Bool) (hs : f (term i (some s)) = g (C.side i s))
      (ht : f (term i none) = g (C.side i (!s))) : False := by
    apply blocked (inj.ne (C.sd i s)) (Fintype.card_fin p) C.v C.w (f ∘ priv i s)
    refine ⟨fun j k h => ok (.inside i s j k h), ?_, ?_⟩
    · intro j _
      simpa [fst,apply_ite,hs,g] using ok (.one i s j)
    · intro j _
      simpa [snd,apply_ite,ht,g] using ok (.two i s j)
  have prop (i : Fin r) : f (term i (some true)) = g (C.a i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have x := (choices i (some false)).resolve_right (by
        intro e
        by_cases h : i.val = 0
        · exact ok (.start i h) e
        let j : Fin r := ⟨i.val-1,by omega⟩
        have hji : j.val+1 = i.val := by dsimp [j]; omega
        exact ok (.bridge j i hji) ((ih j (by omega)).trans ((congrArg g (C.link j i hji)).trans e.symm)))
      have z := (choices i none).resolve_right (half i false x)
      exact (choices i (some true)).resolve_right (fun y => half i true y z)
  let l : Fin r := ⟨r-1, by have := C.hr; omega⟩
  exact ok (.finish l (by dsimp [l]; have := C.hr; omega)) (prop l)

variable (H : C.graph.Subgraph)
def mask (i : Fin r) (s : Bool) : Mask (Fin p) where
  internal j k := H.Adj (priv i s j) (priv i s k)
  first j := H.Adj (priv i s j) (C.fst i s j)
  second j := H.Adj (priv i s j) (C.snd i s j)
  ne j k h e := h.ne (by rw [e])

def paint {n : ℕ} (g : A p → Fin n) (t : Fin r → Option Bool → Fin n)
    (c : Fin r → Bool → Fin p → Fin n) : X p r → Fin n
  | .inl a => g a
  | .inr (i,.inl z) => t i z
  | .inr (i,.inr (s,j)) => c i s j

structure Legal {n : ℕ} (g : A p → Fin n) (t : Fin r → Option Bool → Fin n) : Prop where
  clique : ∀ a b, H.Adj (anc a) (anc b) → g a ≠ g b
  contact : ∀ i z a, a ≠ C.a i → a ≠ C.b i → H.Adj (term i z) (anc a) → t i z ≠ g a
  start : ∀ i : Fin r, i.val = 0 → H.Adj (term i (some false)) (anc (C.b i)) →
    t i (some false) ≠ g (C.b i)
  finish : ∀ i : Fin r, i.val+1 = r → H.Adj (term i (some true)) (anc (C.a i)) →
    t i (some true) ≠ g (C.a i)
  bridge : ∀ i j : Fin r, i.val+1 = j.val → H.Adj (term i (some true)) (term j (some false)) →
    t i (some true) ≠ t j (some false)
  halves : ∀ i s, ∃ c, Fits C.v C.w (C.mask H i s) (g (C.side i s)) (g (C.side i (!s)))
    (t i (some s)) (t i none) c

theorem assemble {n : ℕ} {g : A p → Fin n} {t : Fin r → Option Bool → Fin n}
    (h : C.Legal H g t) : ∃ f : X p r → Fin n, ∀ x y, H.Adj x y → f x ≠ f y := by
  choose c hc using h.halves
  let f := paint g t c
  have ok : ∀ x y, C.E x y → H.Adj x y → f x ≠ f y := by
    intro x y e he
    cases e with
    | clique a b _ => exact h.clique a b he
    | contact i z a ha hb => exact h.contact i z a ha hb he
    | start i e => exact h.start i e he
    | finish i e => exact h.finish i e he
    | bridge i j e => exact h.bridge i j e he
    | inside i s j k _ => exact (hc i s).1 j k he
    | one i s j =>
      simpa [f,fst,apply_ite,paint,priv,term,anc] using (hc i s).2.1 j he
    | two i s j =>
      simpa [f,snd,apply_ite,paint,priv,term,anc] using (hc i s).2.2 j he
  refine ⟨f,fun x y e => ?_⟩
  rcases e.adj_sub with h' | h'
  · exact ok x y h' e
  · exact (ok y x h' e.symm).symm

def Missing (D : Mask (Fin p)) :=
  (∃ i j, i ≠ j ∧ ¬ D.internal i j ∧ ¬ D.internal j i) ∨
  (∃ i, ¬ D.first i) ∨ (∃ i, ¬ D.second i)

def rank (i : Fin r) (z : Option Bool) : ℕ :=
  6*i.val + match z with
    | some false => 2
    | none => 4
    | some true => 6

abbrev Possible := ∃ f : X p r → A p, ∀ x y, H.Adj x y → f x ≠ f y

theorem switch (m : ℕ) (d : A p)
    (free : ∀ i z a, rank i z = m → H.Adj (term i z) (anc a) → d ≠ a)
    (left : ∀ i : Fin r, i.val = 0 → H.Adj (term i (some false)) (anc (C.b i)) → 2 ≤ m)
    (right : ∀ i : Fin r, i.val+1 = r → H.Adj (term i (some true)) (anc (C.a i)) → m ≤ 6*r)
    (links : ∀ i j : Fin r, i.val+1 = j.val → H.Adj (term i (some true)) (term j (some false)) →
      ¬ (6*i.val+6 < m ∧ m < 6*j.val+2) ∧
      (6*i.val+6 = m → d ≠ C.a i) ∧ (6*j.val+2 = m → d ≠ C.b j))
    (half : ∀ i s, (if s then 6*i.val+4 else 6*i.val+2) ≤ m →
      m ≤ (if s then 6*i.val+6 else 6*i.val+4) →
      Missing (C.mask H i s) ∨ (d ≠ C.a i ∧ d ≠ C.b i ∧ (m = 6*i.val+2 ∨ m = 6*i.val+4 ∨ m = 6*i.val+6) ∧ (s = true → m ≠ 6*i.val+2) ∧ (s = false → m ≠ 6*i.val+6))) :
    C.Possible H := by
  let t := fun i z => if rank i z < m then C.a i else if rank i z = m then d else C.b i
  apply C.assemble H (g := id) (t := t)
  constructor
  · exact fun a b e h => e.ne (congrArg anc h)
  · intro i z a ha hb he
    dsimp [t]
    split_ifs with h h'
    · exact ha.symm
    · exact free i z a h' he
    · exact hb.symm
  · intro i h e
    have := left i h e
    have hfree := free i (some false) (C.b i)
    have := C.diff i
    dsimp [t,rank] at hfree ⊢
    grind
  · intro i h e
    have := right i h e
    have hfree := free i (some true) (C.a i)
    have := C.diff i
    dsimp [t,rank] at hfree ⊢
    grind
  · intro i j h e
    obtain ⟨h1,h2,h3⟩ := links i j h e
    have := C.link i j h
    have := C.diff i
    have := C.diff j
    dsimp [t,rank]
    split_ifs <;> grind
  · intro i s
    by_cases bad : t i (some s) = C.side i s ∧ t i none = C.side i (!s)
    · have miss : Missing (C.mask H i s) := by
        cases s <;> simp [t,rank,side] at bad
        · specialize half i false
          simp at half
          have := C.diff i
          split_ifs at bad <;> grind
        · specialize half i true
          simp at half
          have := C.diff i
          split_ifs at bad <;> grind
      rw [bad.1,bad.2]
      exact deleted_half C.v C.w (Fintype.card_fin p) (C.sd i s) _ miss
    obtain ⟨c,hc⟩ := high_extend C.v C.w C.u (Fintype.card_fin p) C.vw C.uv C.uw
      _ _ _ _ (fun h => bad ⟨h.1,h.2.1⟩)
    exact ⟨c,fun j k e => hc.1 j k ((C.mask H i s).ne j k e),
      fun j _ => hc.2.1 j trivial,fun j _ => hc.2.2 j trivial⟩

theorem odd_switch (m : ℕ) (odd : m % 2 = 1)
    (l : ∀ i : Fin r, i.val = 0 → H.Adj (term i (some false)) (anc (C.b i)) → 2 ≤ m)
    (r' : ∀ i : Fin r, i.val+1 = r → H.Adj (term i (some true)) (anc (C.a i)) → m ≤ 6*r)
    (b : ∀ i j : Fin r, i.val+1 = j.val → H.Adj (term i (some true)) (term j (some false)) →
      m ≠ 6*i.val+7)
    (h : ∀ i s, m = (if s then 6*i.val+5 else 6*i.val+3) → Missing (C.mask H i s)) :
    C.Possible H := by
  apply C.switch H m 0 _ l r'
  · intro i j ij e
    have := b i j ij e
    exact ⟨by omega,by intro; omega,by intro; omega⟩
  · intro i s lo hi
    left
    apply h
    cases s <;> simp at lo hi ⊢ <;> grind
  · intro i z a e
    rcases z with _ | (_|_) <;> simp [rank] at e <;> omega

theorem broken (k : Fin r) (s : Bool) (e : Missing (C.mask H k s)) : C.Possible H := by
  apply C.odd_switch H (if s then 6*k.val+5 else 6*k.val+3)
  · split <;> omega
  · intros; split <;> omega
  · intros; split <;> omega
  · intros; split <;> omega
  · intro i z eq
    cases s <;> cases z <;> simp at eq <;> first | omega | exact (show i = k by omega) ▸ e

theorem merged (x y : A p) (ne : x ≠ y) (miss : ¬ H.Adj (anc x) (anc y)) :
    C.Possible H := by
  let g := fun a => if a = x then y else a
  have gx (a) : g a ≠ x := by unfold g; split <;> grind
  let d := fun i => if C.a i = x ∨ C.a i = y then C.b i else C.a i
  let t := fun (i : Fin r) (z : Option Bool) =>
    if z = some true ∧ i.val+1 ≠ r then g (d i) else x
  apply C.assemble H (g := g) (t := t)
  constructor
  · intro a b e eq
    have ab : a ≠ b := fun h => e.ne (congrArg anc h)
    have rev : ¬ H.Adj (anc y) (anc x) := fun h => miss h.symm
    unfold g at eq
    split_ifs at eq <;> grind
  · intro i z a ha hb _
    dsimp [t]
    split
    · have := C.diff i
      dsimp [g,d]
      split_ifs <;> grind
    · exact (gx _).symm
  · intro i _ _
    exact (gx _).symm
  · intro i h _
    simpa [t,h] using (gx (C.a i)).symm
  · intro i j h _
    have hi : i.val+1 ≠ r := by omega
    simpa [t,hi] using gx (d i)
  · intro i s
    obtain ⟨c,hc⟩ := high_extend C.v C.w C.u (Fintype.card_fin p) C.vw C.uv C.uw
      (g (C.side i s)) (g (C.side i (!s))) (t i (some s)) x
      (fun h => gx _ h.2.1.symm)
    exact ⟨c,fun j k e => hc.1 j k ((C.mask H i s).ne j k e),
      fun j _ => hc.2.1 j trivial,fun j _ => hc.2.2 j trivial⟩

theorem omitted {x y} (e : C.E x y) (miss : ¬ H.Adj x y) : C.Possible H := by
  cases e with
  | clique x y ne => exact C.merged H x y ne miss
  | inside i s j k ne =>
    exact C.broken H i s (.inl ⟨j,k,ne,miss,fun h => miss (H.adj_symm h)⟩)
  | one i s j => exact C.broken H i s (.inr (.inl ⟨j,miss⟩))
  | two i s j => exact C.broken H i s (.inr (.inr ⟨j,miss⟩))
  | start k hk =>
    apply C.odd_switch H 1 (by omega)
    · intro i h e
      exact (miss ((show i = k by omega) ▸ e)).elim
    · intros; omega
    · intros; omega
    · intro i s eq; cases s <;> simp at eq
  | finish k hk =>
    apply C.odd_switch H (6*r+1) (by omega)
    · intros; omega
    · intro i h e
      exact (miss ((show i = k by omega) ▸ e)).elim
    · intros; omega
    · intro i s eq; cases s <;> simp at eq <;> grind
  | bridge k l h =>
    apply C.odd_switch H (6*k.val+7) (by omega)
    · intros; omega
    · intros; omega
    · intro i j ij e eq
      have hi : i = k := by omega
      have hj : j = l := by omega
      exact miss (hi ▸ hj ▸ e)
    · intro i s eq; cases s <;> simp at eq <;> grind
  | contact k t d ha hb =>
    apply C.switch H (rank k t) d
    · intro i z a eq e h
      subst a
      have same : i = k ∧ z = t := by
        rcases z with _ | (_|_) <;> rcases t with _ | (_|_) <;> simp [rank] at eq ⊢ <;> omega
      exact miss (same.1 ▸ same.2 ▸ e)
    · intros; rcases t with _ | (_|_) <;> simp [rank]
    · intros; rcases t with _ | (_|_) <;> simp [rank] <;> omega
    · intro i j ij _
      rcases t with _ | (_|_) <;> simp [rank] <;> grind
    · intro i s lo hi
      right
      rcases t with _ | (_|_) <;> cases s <;> simp [rank] at lo hi ⊢ <;> grind

theorem neighbor (x : X p r) : ∃ y, C.graph.Adj x y := by
  rcases x with a | ⟨i,z | ⟨s,j⟩⟩
  · obtain ⟨b,h,_⟩ := third (show 3 ≤ p+1 by have := C.hp; omega) a a
    exact ⟨anc b,.inl (.clique a b h.symm)⟩
  · obtain ⟨a,ha,hb⟩ := third (show 3 ≤ p+1 by have := C.hp; omega) (C.a i) (C.b i)
    exact ⟨anc a,.inl (.contact i z a ha hb)⟩
  · exact ⟨_,.inl (.one i s j)⟩

theorem critical : Critical C.graph (p+1+1) := by
  apply critical_of_edges C.neighbor C.bad
  intro a b e
  let K : C.graph.Subgraph := {
    verts := Set.univ
    Adj := fun x y => C.graph.Adj x y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
    adj_sub := fun h => h.1
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun x y h => ⟨h.1.symm,by grind⟩⟩ }
  have miss : ¬ K.Adj a b := fun h => h.2 (.inl ⟨rfl,rfl⟩)
  have pos : C.Possible K := by
    rcases e with e | e
    · exact C.omitted K e miss
    · exact C.omitted K e (fun h => miss h.symm)
  obtain ⟨f,hf⟩ := pos
  exact ⟨f,fun x y h eq => Classical.byContradiction fun hn => hf x y ⟨h,hn⟩ eq⟩
