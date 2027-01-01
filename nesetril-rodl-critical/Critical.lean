module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

open SimpleGraph Function Finset
namespace NR

variable {V : Type} {n : ℕ}

/-- Criticality tests every proper subgraph, including single-edge deletions. -/
def Critical (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.Colorable k ∧ ¬ G.Colorable (k - 1) ∧
    ∀ H : G.Subgraph, H ≠ ⊤ → H.coe.Colorable (k - 1)

def FourConnected (G : SimpleGraph V) : Prop :=
  5 ≤ Nat.card V ∧ ∀ S : Finset V, S.card ≤ 3 →
    (G.induce (↑S : Set V)ᶜ).Connected

def Target : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ M : ℕ, ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V)
    (G : SimpleGraph V), N ≤ Nat.card V ∧ FourConnected G ∧ Critical G k ∧
      ∀ H : G.Subgraph, Critical H.coe (k - 1) → Nat.card H.verts ≤ M

/-- A coloring with at most one specified exceptional unordered edge. -/
def ExceptEdge (G : SimpleGraph V) (n : ℕ) (a b : V) : Prop :=
  ∃ f : V → Fin n, ∀ x y, G.Adj x y → f x = f y →
    (x = a ∧ y = b) ∨ (x = b ∧ y = a)

theorem critical_of_edges {G : SimpleGraph V} [Nonempty V]
    (neigh : ∀ x, ∃ y, G.Adj x y) (bad : ¬ G.Colorable n)
    (del : ∀ a b, G.Adj a b → ExceptEdge G n a b) :
    Critical G (n+1) := by
  classical
  unfold Critical
  rw [Nat.add_sub_cancel]
  refine ⟨?_, bad, ?_⟩
  · obtain ⟨a⟩ := ‹Nonempty V›
    obtain ⟨b,h⟩ := neigh a
    obtain ⟨f,hf⟩ := del a b h
    refine ⟨Coloring.mk (fun x => if x = a then Fin.last n else (f x).castSucc) ?_⟩
    intro x y e
    split_ifs with hx hy hy
    · exact (e.ne (hx.trans hy.symm)).elim
    · exact (Fin.castSucc_ne_last _).symm
    · exact Fin.castSucc_ne_last _
    · intro eq
      rcases hf x y e (Fin.castSucc_injective _ eq) with h' | h'
      · exact hx h'.1
      · exact hy h'.2
  · intro H proper
    have missing : ∃ a b, G.Adj a b ∧ ¬ H.Adj a b := by
      by_contra! h
      apply proper
      apply Subgraph.ext
      · ext x
        obtain ⟨y,e⟩ := neigh x
        exact iff_of_true (h x y e).fst_mem (Set.mem_univ x)
      · exact funext₂ fun x y => propext ⟨fun e => e.adj_sub, h x y⟩
    obtain ⟨a,b,e,no⟩ := missing
    obtain ⟨f,hf⟩ := del a b e
    refine ⟨Coloring.mk (fun x => f x.val) ?_⟩
    intro x y xy eq
    change H.Adj x.val y.val at xy
    apply no
    rcases hf _ _ xy.adj_sub eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact xy
    · exact xy.symm

theorem complete_critical (n : ℕ) (hn : 0 < n) :
    Critical (⊤ : SimpleGraph (Fin (n+1))) (n+1) := by
  apply critical_of_edges
  · intro x
    by_cases h : x = 0
    · exact ⟨⟨1,by omega⟩, by simp [h, Fin.ext_iff]⟩
    · exact ⟨0,h⟩
  · rintro ⟨f⟩
    have inj : Injective f := fun x y eq => by
      by_contra h
      exact f.valid (show (⊤ : SimpleGraph _).Adj x y from h) eq
    simpa using Fintype.card_le_of_injective f inj
  · intro a b ab
    let g : Fin (n+1) → {x // x ≠ a} :=
      fun x => if h : x = a then ⟨b,ab.ne.symm⟩ else ⟨x,h⟩
    let e := Fintype.equivFinOfCardEq (α := {x : Fin (n+1) // x ≠ a})
      (show Fintype.card _ = n by simp)
    refine ⟨e ∘ g, fun x y xy eq => ?_⟩
    have h := congrArg Subtype.val (e.injective eq)
    have := xy.ne
    unfold g at h
    split_ifs at h <;> simp at h <;> grind

/-- Padded coloring after omission of a vertex. -/
def Away {G : SimpleGraph V} (H : G.Subgraph) (x : V) (f : V → Fin n) :=
  ∀ a b, H.Adj a b → a ≠ x → b ≠ x → f a ≠ f b

theorem away_exists {G : SimpleGraph V} {H : G.Subgraph}
    (hc : Critical H.coe (n+1)) (hn : 0 < n) (x : H.verts) :
    ∃ f : V → Fin n, Away H x f := by
  classical
  let K := (⊤ : H.coe.Subgraph).induce {v | v ≠ x}
  have proper : K ≠ ⊤ := by
    intro h
    have hx : x ∈ K.verts := h.symm ▸ (show x ∈ (⊤ : H.coe.Subgraph).verts from Set.mem_univ _)
    exact (show x ≠ x from hx) rfl
  obtain ⟨c⟩ : K.coe.Colorable n := by simpa using hc.2.2 K proper
  let lift : ∀ v : V, v ∈ H.verts ∧ v ≠ x.val → K.verts :=
    fun v hv => ⟨⟨v,hv.1⟩,fun e => hv.2 (congrArg Subtype.val e)⟩
  refine ⟨fun v => if h : v ∈ H.verts ∧ v ≠ x.val then c (lift v h) else ⟨0,hn⟩, ?_⟩
  intro a b e ha hb
  dsimp only
  rw [dite_eq_left (And.intro e.fst_mem ha),dite_eq_left (And.intro e.snd_mem hb)]
  exact c.valid ⟨(lift a ⟨e.fst_mem,ha⟩).property,(lift b ⟨e.snd_mem,hb⟩).property,e⟩

/-- Two deletion colorings with the same anchor map suffice if a cut lies
strictly between the omissions. The label records position modulo one more than twice the period length. -/
theorem bound_of_splicing {G : SimpleGraph V} [Finite V] {H : G.Subgraph}
    (hc : Critical H.coe (n+1)) (hn : 0 < n) {L : Type} [Fintype L]
    (label : V → L) (anchor : Fin (n+1) → V)
    (splice : ∀ x y, label x = label y → x ≠ y →
      ∀ f g : V → Fin n, Away H x f → Away H y g →
      f ∘ anchor = g ∘ anchor → H.coe.Colorable n) :
    Nat.card H.verts ≤ Fintype.card L * n^(n+1) := by
  classical
  let := Fintype.ofFinite H.verts
  choose c ok using away_exists hc hn
  let code := fun x : H.verts => (label x.val, c x ∘ anchor)
  have inj : Injective code := by
    intro x y h
    have e := Prod.mk.inj h
    by_contra ne
    have bad : ¬ H.coe.Colorable n := by simpa using hc.2.1
    exact bad (splice x y e.1 (fun h => ne (Subtype.ext h)) _ _ (ok x) (ok y) e.2)
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using Fintype.card_le_of_injective code inj

variable {P : Type} [Fintype P]

theorem third {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) :
    ∃ z, z ≠ x ∧ z ≠ y := by
  have h := card_insert_le x ({y} : Finset _)
  rw [card_singleton] at h
  have hp : 0 < #({x,y} : Finset (Fin n))ᶜ := by
    rw [card_compl,Fintype.card_fin]
    omega
  simpa [Finset.Nonempty, not_or] using card_pos.mp hp

/-- Arbitrary subsets of the clique edges and the two contacts at each site.
The first contact is s at v,w and a elsewhere. The second is t at v and b elsewhere. -/
structure Mask (P : Type) where
  internal : P → P → Prop
  first : P → Prop
  second : P → Prop
  ne : ∀ i j, internal i j → i ≠ j

section
variable [DecidableEq P] (v w : P)

def Fits (D : Mask P) (a b s t : Fin n) (c : P → Fin n) : Prop :=
  (∀ i j, D.internal i j → c i ≠ c j) ∧
  (∀ i, D.first i → c i ≠ if i = v ∨ i = w then s else a) ∧
  (∀ i, D.second i → c i ≠ if i = v then t else b)

theorem reset_middle (D : Mask P) (vw : v ≠ w)
    (size : Fintype.card P = n) (hn : 3 ≤ n)
    {h s t d : Fin n} (dh : d ≠ h) (c : P → Fin n)
    (hc : Fits v w D h h s t c) : ∃ c', Fits v w D h h s d c' := by
  by_cases sh : s = h
  · subst s
    obtain ⟨z,zh,zv⟩ := third hn h (c v)
    let e := Equiv.swap z d
    have eh : e h = h := Equiv.swap_apply_of_ne_of_ne zh.symm dh.symm
    have ez : e z = d := Equiv.swap_apply_left _ _
    refine ⟨e ∘ c, fun i j ij => e.injective.ne (hc.1 i j ij), ?_, ?_⟩
    · intro i hi
      simpa [eh] using e.injective.ne (hc.2.1 i hi)
    · intro i hi
      by_cases iv : i = v
      · subst i
        simpa [ez] using e.injective.ne zv.symm
      · simpa [iv,eh] using e.injective.ne (hc.2.2 i hi)
  · obtain ⟨z,zh,zs⟩ := third hn h s
    let f := Fintype.equivFinOfCardEq size
    let g := f.trans (Equiv.swap (f v) h)
    have gv : g v = h := Equiv.swap_apply_left _ _
    let e := g.trans (Equiv.swap (g w) z)
    have ev : e v = h := by
      change Equiv.swap (g w) z (g v) = h
      rw [Equiv.swap_apply_of_ne_of_ne (g.injective.ne vw) (gv ▸ zh.symm : g v ≠ z),gv]
    have ew : e w = z := Equiv.swap_apply_left _ _
    refine ⟨e, fun i j ij => e.injective.ne (D.ne i j ij), ?_, ?_⟩
    · intro i _
      have ei := fun hi : i ≠ v => (show e i ≠ h by rw [← ev]; exact e.injective.ne hi)
      split_ifs <;> grind
    · intro i _
      split
      · grind
      · rename_i hi
        rw [← ev]
        exact e.injective.ne hi
end

/-- Hall failure forces all lists to omit the same two distinct colors. -/
theorem hall_failure (size : Fintype.card P = n) (L : P → Finset (Fin (n+1)))
    (large : ∀ i, n ≤ (L i).card + 1)
    (bad : ¬ ∃ c : P → Fin (n+1), Injective c ∧ ∀ i, c i ∈ L i) :
    ∀ i j, L i = L j ∧ (L i).card + 1 = n := by
  classical
  rw [← all_card_le_biUnion_card_iff_existsInjective'] at bad
  push Not at bad
  obtain ⟨s,hs⟩ := bad
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hs)
  have ha' := card_le_card (subset_biUnion_of_mem L ha)
  have le := card_le_univ s
  rw [size] at le
  have := large a
  have all : s = univ := eq_univ_of_card s (by omega)
  subst s
  have eq (i : P) : L i = univ.biUnion L := by
    have := large i
    exact eq_of_subset_of_card_le (subset_biUnion_of_mem L (mem_univ i)) (by omega)
  intro i j
  rw [eq i, eq j]
  exact ⟨rfl,by omega⟩

section
variable [DecidableEq P] (v w u : P)

def full (P : Type) : Mask P := ⟨(· ≠ ·),fun _ => True,fun _ => True,fun _ _ h => h⟩

theorem high_extend (size : Fintype.card P = n) (vw : v ≠ w)
    (uv : u ≠ v) (uw : u ≠ w) (a b s t : Fin (n+1))
    (ok : ¬ (s = a ∧ t = b ∧ a ≠ b)) :
    ∃ c, Fits v w (full P) a b s t c := by
  let L := fun i : P => ({if i = v ∨ i = w then s else a, if i = v then t else b} :
    Finset (Fin (n+1)))ᶜ
  by_cases h : ∃ c, Injective c ∧ ∀ i, c i ∈ L i
  · obtain ⟨c,inj,hc⟩ := h
    simp only [L,mem_compl,mem_insert,mem_singleton,not_or] at hc
    exact ⟨c,fun _ _ e => inj.ne e,fun i _ => (hc i).1,fun i _ => (hc i).2⟩
  have large (i : P) : n ≤ (L i).card + 1 := by
    unfold L
    rw [card_compl,Fintype.card_fin]
    have := card_insert_le (if i = v ∨ i = w then s else a)
      ({if i = v then t else b} : Finset _)
    rw [card_singleton] at this
    omega
  have failure := hall_failure size L large h
  have ab : a ≠ b := by
    intro e
    have := (failure u u).2
    simp [L,uv,uw,e,card_compl] at this
  have sa : s = a := by
    have ha : a ∉ L w := by rw [← (failure u w).1]; simp [L,uv,uw]
    simp [L,vw.symm,ab] at ha
    exact ha.symm
  have tb : t = b := by
    have hb : b ∉ L v := by rw [← (failure u v).1]; simp [L,uv,uw]
    simp [L,sa,ab.symm] at hb
    exact hb.symm
  exact (ok ⟨sa,tb,ab⟩).elim
end

theorem blocked {a b : Fin (n+1)} (ab : a ≠ b) (size : Fintype.card P = n)
    [DecidableEq P] (v w : P) (c : P → Fin (n+1)) :
    ¬ Fits v w (full P) a b a b c := by
  intro h
  have inj : Injective c := fun i j eq => by
    by_contra ne
    exact h.1 i j ne eq
  have sub : univ.image c ⊆ ({a,b} : Finset _)ᶜ := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    simpa using And.intro (h.2.1 i trivial) (h.2.2 i trivial)
  have := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,size,card_compl,card_pair ab,Fintype.card_fin] at this
  have hn := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial (Fin (n+1)) from ⟨a,b,ab⟩)
  rw [Fintype.card_fin] at hn
  omega

theorem deleted_half [DecidableEq P] (v w : P) (size : Fintype.card P = n)
    {a b : Fin (n+1)} (ab : a ≠ b) (D : Mask P)
    (missing : (∃ i j, i ≠ j ∧ ¬ D.internal i j ∧ ¬ D.internal j i) ∨
       (∃ i, ¬ D.first i) ∨ (∃ i, ¬ D.second i)) :
    ∃ c, Fits v w D a b a b c := by
  have assign (i : P) : ∃ f : P → Fin (n+1),
      (∀ j, j ≠ i → f j ≠ a ∧ f j ≠ b) ∧
      (∀ j k, j ≠ i → k ≠ i → f j = f k → j = k) := by
    let T := ({a,b} : Finset _)ᶜ
    have eq : Fintype.card {j // j ≠ i} = Fintype.card T := by
      rw [Fintype.card_coe,show T.card = n+1-2 by unfold T; rw [card_compl,card_pair ab,Fintype.card_fin]]
      simp [size]
    let e := Fintype.equivOfCardEq eq
    refine ⟨fun j => if h : j ≠ i then (e ⟨j,h⟩).val else a, ?_, ?_⟩
    · intro j hj
      dsimp only
      rw [dite_eq_left hj]
      simpa [T] using (e ⟨j,hj⟩).property
    · intro j k hj hk
      dsimp only
      rw [dite_eq_left hj,dite_eq_left hk]
      exact fun h => congrArg Subtype.val (e.injective (Subtype.ext h))
  simp only [Fits,ite_self]
  rcases missing with ⟨i,j,ij,hij,hji⟩ | ⟨i,h⟩ | ⟨i,h⟩
  · obtain ⟨f,hf,inj⟩ := assign i
    refine ⟨fun k => if k = i then f j else f k, ?_, ?_, ?_⟩
    · intro k l e
      have := D.ne k l e
      dsimp only
      split_ifs <;> grind
    · intro k _
      dsimp only
      split <;> grind
    · intro k _
      dsimp only
      split <;> grind
  · obtain ⟨f,hf,inj⟩ := assign i
    refine ⟨fun k => if k = i then a else f k, ?_, ?_, ?_⟩
    · intro k l e
      have := D.ne k l e
      dsimp only
      split_ifs <;> grind
    · intro k _
      dsimp only
      split <;> grind
    · intro k _
      dsimp only
      split <;> grind
  · obtain ⟨f,hf,inj⟩ := assign i
    refine ⟨fun k => if k = i then b else f k, ?_, ?_, ?_⟩
    · intro k l e
      have := D.ne k l e
      dsimp only
      split_ifs <;> grind
    · intro k _
      dsimp only
      split <;> grind
    · intro k _
      dsimp only
      split <;> grind
