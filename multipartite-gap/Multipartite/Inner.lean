module
public import Multipartite.InnerGreedy
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Gap.Inner
open Finset
open scoped Classical
variable {X B A I V F : Type} [Field F]

/-- The reserved direction is vertical. -/
def line : Option F → F × F → F
  | none, z => z.1
  | some d, z => z.2 - d * z.1

theorem meet {d e : Option F} (h : d ≠ e) (u v : F) :
    ∃ z, line d z = u ∧ line e z = v := by
  cases d <;> cases e
  · contradiction
  · rename_i m
    exact ⟨(u,v+m*u),rfl,add_sub_cancel_right _ _⟩
  · rename_i m
    exact ⟨(v,u+m*v),add_sub_cancel_right _ _,rfl⟩
  · rename_i m n
    have hn : n-m ≠ 0 := sub_ne_zero.mpr (fun e => h (congrArg some e.symm))
    refine ⟨((u-v)/(n-m), u+m*((u-v)/(n-m))),add_sub_cancel_right _ _,?_⟩
    simp only [line]
    field_simp
    ring

abbrev Label (X F : Type) := (X × F × F) ⊕ X × F × Fin 3
abbrev Palette (B A F : Type) := (B × F × F) ⊕ A × Fin 3

def paint (b : X → B) (a : X → A) : Label X F → Palette B A F
  | .inl (x,z) => .inl (b x,z)
  | .inr (x,_,j) => .inr (a x,j)

def Use (W : Finset X) (d : Option F) (f : X → F) (j : Fin 3) : Label X F → Prop
  | .inl (x,z) => x ∈ W ∧ line d z = f x
  | .inr (x,m,i) => x ∈ W ∧ d = some m ∧ i ≠ j

theorem distinct (W : Finset X) (d : Option F) (f : X → F) (j : Fin 3)
    (b : X → B) (a : X → A) (hf : Separate b W f)
    (ha : d ≠ none → Set.InjOn a ↑W) :
    Set.InjOn (paint b a) {l | Use W d f j l} := by
  rintro (⟨x,z⟩|⟨x,m,i⟩) hx (⟨y,w⟩|⟨y,n,k⟩) hy h <;> simp [paint] at h
  · obtain ⟨e,rfl⟩ := h
    change x ∈ W ∧ line d z = f x at hx
    change y ∈ W ∧ line d z = f y at hy
    rw [hf x hx.1 y hy.1 e (hx.2.symm.trans hy.2)]
  · obtain ⟨e,rfl⟩ := h
    change x ∈ W ∧ d = some m ∧ i ≠ j at hx
    change y ∈ W ∧ d = some n ∧ i ≠ j at hy
    rw [ha (by simp [hx.2.1]) hx.1 hy.1 e, Option.some.inj (hx.2.1.symm.trans hy.2.1)]

theorem common (W U : Finset X) (d e : Option F) (f g : X → F) (j k : Fin 3)
    (h : ∃ x ∈ W, x ∈ U) (hd : d = none → e ≠ none) :
    ∃ l, Use W d f j l ∧ Use U e g k l := by
  obtain ⟨x,hx,hy⟩ := h
  by_cases he : d = e
  · subst e
    cases d with
    | none => exact (hd rfl rfl).elim
    | some m =>
      have ht : ({j,k} : Finset (Fin 3)).card < (univ : Finset (Fin 3)).card := by
        simp only [card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt (card_insert_le _ _) (by simp)
      obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card ht
      simp only [mem_insert,mem_singleton,not_or] at hi
      exact ⟨.inr (x,m,i), ⟨hx,rfl,hi.1⟩,hy,rfl,hi.2⟩
  · obtain ⟨z,hz,hw⟩ := meet he (f x) (g x)
    exact ⟨.inl (x,z), ⟨hx,hz⟩,hy,hw⟩

variable [Fintype F]
theorem avoid (W : Finset X) (d : Option F) (b : X → B) (a : X → A)
    (cap : ∀ i, (W.filter (fun x => b x = i)).card < Fintype.card F)
    (q : Palette B A F) :
    ∃ (f : X → F) (j : Fin 3), Separate b W f ∧
      ∀ l, Use W d f j l → paint b a l ≠ q := by
  have make (u : F) : ∃ f : X → F, Separate b W f ∧ ∀ x ∈ W, f x ∉ ({u} : Finset F) := by
    apply assign
    intro i J hJ hn
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,hx,by rw [card_singleton, add_comm]; exact Nat.succ_le_of_lt ((card_le_card hJ).trans_lt (cap i))⟩
  rcases q with ⟨i,z⟩|⟨t,j⟩
  · obtain ⟨f,hf,hg⟩ := make (line d z)
    refine ⟨f,0,hf,?_⟩
    rintro (⟨x,w⟩|⟨x,m,k⟩) hx h <;> simp [paint] at h
    obtain ⟨_,rfl⟩ := h
    change x ∈ W ∧ line d w = f x at hx
    exact hg x hx.1 (mem_singleton.mpr hx.2.symm)
  · obtain ⟨f,hf,_⟩ := make 0
    refine ⟨f,j,hf,?_⟩
    rintro (⟨x,w⟩|⟨x,m,k⟩) hx h <;> simp [paint] at h
    change x ∈ W ∧ d = some m ∧ k ≠ j at hx
    exact hx.2.2 h.2

variable [Fintype X]

/-- A purely numerical outer condition sufficient for escaping all small transversals. -/
def Escape (p : V → Option I) (W : V → Finset X) (b : X → B) (T n : ℕ) :=
  ∀ (w : X → ℕ) (U : Finset X), (∑ x, w x) + T * U.card < n →
    ∃ v, (p v ≠ none → Disjoint (W v) U) ∧
      ∀ i, ∀ J ⊆ (W v).filter (fun x => b x = i), J.Nonempty →
        ∃ x ∈ J, w x + J.card ≤ T

theorem escape {n : ℕ} (p : V → Option I) (W : V → Finset X) (b : X → B)
    (h : Escape p W b (Fintype.card F) n) (S : Finset (Label X F)) (hs : S.card < n) :
    ∃ (v : V) (d : Option F) (f : X → F), (d = none ↔ p v = none) ∧
      Separate b (W v) f ∧ ∀ l ∈ S, ¬ Use (W v) d f 0 l := by
  let H (x : X) := S.toLeft.filter (fun y => y.1 = x)
  let E (m : F) := S.toRight.filter (fun y => y.2.1 = m)
  have hH : S.toLeft.card = ∑ x, (H x).card :=
    card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)
  have hE : S.toRight.card = ∑ m, (E m).card :=
    card_eq_sum_card_fiberwise (f := fun y : X × F × Fin 3 => y.2.1) (fun _ _ => mem_univ _)
  obtain ⟨m,_,hm⟩ := exists_min_image (univ : Finset F) (fun d => (E d).card) univ_nonempty
  let U := (E m).image Prod.fst
  have hu : Fintype.card F * U.card ≤ S.toRight.card := by
    rw [hE]
    calc
      _ = ∑ _ : F, U.card := by simp
      _ ≤ _ := sum_le_sum fun d hd => card_image_le.trans (hm d hd)
  have hsum := card_toLeft_add_card_toRight (u := S)
  obtain ⟨v,hv,hj⟩ := h (fun x => (H x).card) U (by rw [← hH]; omega)
  let d := if p v = none then none else some m
  let bad (x : X) := (H x).image (fun y => line d y.2)
  have hbad : ∀ i, ∀ J ⊆ (W v).filter (fun x => b x = i), J.Nonempty →
      ∃ x ∈ J, (bad x).card + J.card ≤ Fintype.card F := by
    intro i J hJ hn
    obtain ⟨x,hx,hl⟩ := hj i J hJ hn
    exact ⟨x,hx,(Nat.add_le_add_right card_image_le _).trans hl⟩
  obtain ⟨f,hf,hg⟩ := assign b (W v) bad hbad
  refine ⟨v,d,f,by simp [d],hf,?_⟩
  rintro (⟨x,z⟩|⟨x,u,j⟩) hx hh
  · change x ∈ W v ∧ line d z = f x at hh
    exact hg x hh.1 (mem_image.mpr ⟨(x,z),mem_filter.mpr ⟨mem_toLeft.mpr hx,rfl⟩,hh.2⟩)
  · change x ∈ W v ∧ d = some u ∧ j ≠ (0 : Fin 3) at hh
    have hd := hh.2.1
    unfold d at hd
    split_ifs at hd with he
    exact disjoint_left.mp (hv he) hh.1 (mem_image.mpr
        ⟨(x,u,j),mem_filter.mpr ⟨mem_toRight.mpr hx,(Option.some.inj hd).symm⟩,rfl⟩)

variable [Finite V] [Fintype B] [Fintype A]

theorem transfer (F : Type) [Field F] [Fintype F] {k r n : ℕ}
    (hk : 2 ≤ k) (hr : 2 ≤ r)
    (p : V → Option I) (W : V → Finset X) (b : X → B) (a : X → A)
    (merge : Option I → Fin k) (onto : Function.Surjective (merge ∘ p))
    (cross : ∀ v w, p v ≠ p w → ∃ x ∈ W v, x ∈ W w)
    (unique : ∀ v, p v ≠ none → Set.InjOn a ↑(W v))
    (cap : ∀ v i, ((W v).filter (fun x => b x = i)).card < Fintype.card F)
    (budget : Fintype.card B * Fintype.card F ^ 2 + Fintype.card A * 3 ≤ r)
    (rounding : Escape p W b (Fintype.card F) n) :
    ∃ G : Graph k r, G.Spanning ∧ n ≤ G.cost := by
  have hsize : Fintype.card (Palette B A F) ≤ Fintype.card (Fin r) := by
    simpa [Palette,Fintype.card_sum,Fintype.card_prod,pow_two] using budget
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le hsize
  let Y := {u : V × Option F × (X → F) × Fin 3 //
    (u.2.1 = none ↔ p u.1 = none) ∧ Separate b (W u.1) u.2.2.1}
  let P (u : Y) := merge (p u.val.1)
  let U (u : Y) := Use (W u.val.1) u.val.2.1 u.val.2.2.1 u.val.2.2.2
  let Z (u : Y) : Finset (Label X F) := univ.filter (U u)
  have mem (u : Y) (l : Label X F) : l ∈ Z u ↔ U u l := by simp [Z]
  have omissions (i : Fin k) (c : Fin r) :
      ∃ u, P u = i ∧ ∀ l ∈ Z u, code (paint b a l) ≠ c := by
    obtain ⟨v,hv⟩ := onto i
    let d : Option F := if p v = none then none else some 0
    have hd : d = none ↔ p v = none := by simp [d]
    by_cases hc : ∃ q, code q = c
    · obtain ⟨q,rfl⟩ := hc
      obtain ⟨f,j,hf,hg⟩ := avoid (W v) d b a (cap v) q
      let u : Y := ⟨(v,d,f,j),hd,hf⟩
      exact ⟨u,hv,fun l hl e => hg l ((mem u l).mp hl) (code.injective e)⟩
    · have hh (t : B) (J : Finset X) (hJ : J ⊆ (W v).filter (fun x => b x = t))
          (hn : J.Nonempty) : ∃ x ∈ J, (∅ : Finset F).card + J.card ≤ Fintype.card F := by
        obtain ⟨x,hx⟩ := hn
        exact ⟨x,hx,by simpa using (card_le_card hJ).trans (cap v t).le⟩
      obtain ⟨f,hf,_⟩ := assign b (W v) (fun _ => (∅ : Finset F)) hh
      exact ⟨⟨(v,d,f,0),hd,hf⟩,hv,fun _ _ e => hc ⟨_,e⟩⟩
  have ho : Function.Surjective P := by
    intro i
    obtain ⟨u,hu,_⟩ := omissions i ⟨0,by omega⟩
    exact ⟨u,hu⟩
  refine Gap.lift hk hr P ho Z (code ∘ paint b a) ?_ ?_ omissions ?_
  · intro u l hl m hm e
    apply distinct (W u.val.1) u.val.2.1 u.val.2.2.1 u.val.2.2.2 b a u.property.2
      (fun h => unique _ (mt u.property.1.mpr h)) ((mem u l).mp hl) ((mem u m).mp hm)
    exact code.injective e
  · intro u v h
    have hn : p u.val.1 ≠ p v.val.1 := fun e => h (congrArg merge e)
    obtain ⟨l,hl,hm⟩ := common _ _ u.val.2.1 v.val.2.1 u.val.2.2.1 v.val.2.2.1
      u.val.2.2.2 v.val.2.2.2 (cross _ _ hn)
      (fun hu hv => hn ((u.property.1.mp hu).trans (v.property.1.mp hv).symm))
    exact ⟨l,(mem u l).mpr hl,(mem v l).mpr hm⟩
  · intro S hs
    by_contra! h
    obtain ⟨v,d,f,hd,hf,hg⟩ := escape p W b rounding S h
    let u : Y := ⟨(v,d,f,0),hd,hf⟩
    obtain ⟨l,hl,hm⟩ := hs u
    exact hg l hl ((mem u l).mp hm)

theorem prime_transfer {T k r n : ℕ} [Fact T.Prime] (hk : 2 ≤ k) (hr : 2 ≤ r)
    (p : V → Option I) (W : V → Finset X) (b : X → B) (a : X → A)
    (merge : Option I → Fin k) (onto : Function.Surjective (merge ∘ p))
    (cross : ∀ v w, p v ≠ p w → ∃ x ∈ W v, x ∈ W w)
    (unique : ∀ v, p v ≠ none → Set.InjOn a ↑(W v))
    (cap : ∀ v i, ((W v).filter (fun x => b x = i)).card < T)
    (budget : Fintype.card B * T ^ 2 + Fintype.card A * 3 ≤ r)
    (rounding : Escape p W b T n) :
    ∃ G : Graph k r, G.Spanning ∧ n ≤ G.cost := by
  apply transfer (ZMod T) hk hr p W b a merge onto cross unique
  · simpa [ZMod.card] using cap
  · simpa [ZMod.card] using budget
  · simpa [ZMod.card] using rounding
end Gap.Inner
