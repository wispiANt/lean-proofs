module

public import Chain
@[expose] public section

open SimpleGraph Function Finset
namespace NR.Chain
variable {p r : ℕ} (C : Chain p r)

theorem four {V : Type} {S : Finset V} (small : S.card ≤ 3)
    {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (ne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) : False := by
  classical
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := ne
  have sub : ({a,b,c,d} : Finset _) ⊆ S := by intro x hx; simp at hx; grind
  have := (card_le_card sub).trans small
  simp [ab,ac,ad,bc,bd,cd] at this

variable (S : Finset (X p r)) (small : S.card ≤ 3)
    (R : X p r → Prop)
    (step : ∀ x y, C.graph.Adj x y → R y → y ∉ S → R x)
    (roots : ∀ a, R (anc a))

include step in
theorem loss {x y z : X p r} (bad : ¬ R x)
    (a : C.graph.Adj x y) (b : C.graph.Adj y z) (good : R z) :
    y ∈ S ∨ z ∈ S := by
  by_contra! h
  exact bad (step x y a (step y z b good h.2) h.1)

include step roots in
theorem path (i : Fin r) (s : Bool) (z : Option Bool)
    (hz : z = none ∨ z = some s) (bad : ¬ R (term i z)) :
    priv i s C.v ∈ S ∨ priv i s C.u ∈ S ∨ anc (C.side i s) ∈ S := by
  have a : C.graph.Adj (term i z) (priv i s C.v) := by
    right
    rcases hz with rfl|rfl
    · simpa [snd] using E.two (C := C) i s C.v
    · simpa [fst] using E.one (C := C) i s C.v
  have b : C.graph.Adj (priv i s C.v) (priv i s C.u) := .inl (.inside i s _ _ C.uv.symm)
  have c : C.graph.Adj (priv i s C.u) (anc (C.side i s)) := by
    left
    simpa [fst,C.uv,C.uw] using E.one (C := C) i s C.u
  by_contra! h
  exact bad (step _ _ a (step _ _ b (step _ _ c (roots _) h.2.2) h.2.1) h.1)

include small step roots in
theorem terminals (i : Fin r) (z : Option Bool) : R (term i z) := by
  classical
  by_contra bad
  have big : 2 ≤ #({C.a i,C.b i} : Finset _)ᶜ := by
    rw [card_compl,card_pair (C.diff i),Fintype.card_fin]
    have := C.hp
    omega
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp big
  simp only [mem_compl,mem_insert,mem_singleton,not_or] at ha hb
  have del (a) (h : a ≠ C.a i ∧ a ≠ C.b i) : anc a ∈ S := by
    by_contra hn
    exact bad (step _ _ (.inl (.contact i z a h.1 h.2)) (roots a) hn)
  cases z with
  | none =>
    have t := C.diff i
    rcases C.path S R step roots i false none (.inl rfl) bad with x|x|x <;>
      rcases C.path S R step roots i true none (.inl rfl) bad with y|y|y <;>
      exact four small (del a ha) (del b hb) x y (by simp [priv,anc,side]; grind)
  | some s =>
    have h : C.graph.Adj (term i (some s)) (priv i s C.w) := by
      right
      simpa [fst] using E.one (C := C) i s C.w
    have h' : C.graph.Adj (priv i s C.w) (anc (C.side i (!s))) := by
      left
      simpa [snd,C.vw.symm] using E.two (C := C) i s C.w
    have t := C.diff i
    have vw := C.vw
    have uw := C.uw
    rcases C.path S R step roots i s _ (.inr rfl) bad with x|x|x <;>
      rcases C.loss S R step bad h h' (roots _) with y|y <;>
      exact four small (del a ha) (del b hb) x y (by cases s <;> simp [priv,anc,side] <;> grind)

include small step roots in
theorem privateReach (i : Fin r) (s : Bool) (j : Fin p) : R (priv i s j) := by
  by_contra bad
  have end1 (k : Fin p) : R (C.fst i s k) := by
    unfold fst
    split
    · exact C.terminals S small R step roots i _
    · exact roots _
  have end2 (k : Fin p) : R (C.snd i s k) := by
    unfold snd
    split
    · exact C.terminals S small R step roots i _
    · exact roots _
  have a : C.fst i s j ∈ S := by
    by_contra hn
    exact bad (step _ _ (.inl (.one i s j)) (end1 j) hn)
  have b : C.snd i s j ∈ S := by
    by_contra hn
    exact bad (step _ _ (.inl (.two i s j)) (end2 j) hn)
  have one (k) (ne : j ≠ k) := C.loss S R step bad (.inl (.inside i s j k ne))
    (.inl (.one i s k)) (end1 k)
  have two (k) (ne : j ≠ k) := C.loss S R step bad (.inl (.inside i s j k ne))
    (.inl (.two i s k)) (end2 k)
  have vw := C.vw
  have uv := C.uv
  have uw := C.uw
  have sd := C.sd i s
  by_cases jv : j = C.v
  · subst j
    rcases one C.u uv.symm with x|x <;> rcases two C.w vw with y|y <;>
      exact four small a b x y (by simp [fst,snd,uv,uw,vw.symm,priv,anc,term,sd])
  by_cases jw : j = C.w
  · subst j
    rcases one C.u uw.symm with x|x <;> rcases two C.v vw.symm with y|y <;>
      exact four small a b x y (by simp [fst,snd,uv,uw,vw.symm,priv,anc,term,sd.symm])
  rcases one C.w jw with x|x <;> rcases two C.v jv with y|y <;>
    exact four small a b x y (by simp [fst,snd,jv,jw,vw.symm,priv,anc,term,sd])

theorem order : r ≤ Nat.card (X p r) := by
  simpa using Nat.card_le_card_of_injective (fun i : Fin r => term (p := p) i none)
    (by intro i j; simp [term])

theorem connected (hr : 5 ≤ r) : FourConnected C.graph := by
  refine ⟨hr.trans (order (p := p)),?_⟩
  intro T ht
  have ex : ∃ a : A p, anc a ∉ T := by
    by_contra! h
    have inj : Injective (fun a : A p => (⟨anc a,h a⟩ : T)) := by
      intro a b eq
      exact Sum.inl.inj (congrArg Subtype.val eq)
    have := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_coe,Fintype.card_fin] at this
    have := C.hp
    omega
  obtain ⟨a,ha⟩ := ex
  let U := (↑T : Set (X p r))ᶜ
  let G := C.graph.induce U
  let root : U := ⟨anc a,ha⟩
  let P := fun x : X p r => ∀ h : x ∉ T, G.Reachable root ⟨x,h⟩
  have go : ∀ x y, C.graph.Adj x y → P y → y ∉ T → P x := by
    intro x y e hy ny nx
    exact (hy ny).trans (Adj.reachable (G := G) e.symm)
  have base : ∀ b, P (anc b) := by
    intro b
    by_cases e : a = b
    · subst b
      exact fun _ => Reachable.refl _
    · exact go _ _ (.inr (.clique a b e)) (fun _ => Reachable.refl _) ha
  rw [connected_iff_exists_forall_reachable]
  refine ⟨root,fun ⟨x,hx⟩ => ?_⟩
  rcases x with b|⟨i,z | ⟨s,j⟩⟩
  · exact base b hx
  · exact C.terminals T ht P go base i z hx
  · exact C.privateReach T ht P go base i s j hx
