module
public import AsymmetricCovering.LocalMatching

/-! Common point/line incidence structure for Ye's two matchings.
The second coordinate of a line vertex records the direction.
A disjoint summand of empty offers pads the pool. -/
@[expose] public section
namespace AsymmetricCovering
open Finset
noncomputable section

structure Web (X A L : Type) where
  line : A → X → L
  meet : ∀ a b, a ≠ b → ∀ x y, line a x = line a y → line b x = line b y → x = y

namespace Web
abbrev Vertex (X A L W : Type) := X ⊕ (W × A × L)
abbrev Edge (X W : Type) (p : ℕ) := (X × W) ⊕ Fin p

variable {X A L W : Type} [Fintype A] [DecidableEq A] [DecidableEq X]
  [DecidableEq W] [DecidableEq L] (G : Web X A L) {p : ℕ}

def lines (x : X) (w : W) : Finset (Vertex X A L W) :=
  univ.image fun a => Sum.inr (w,a,G.line a x)
def tile : Edge X W p → Finset (Vertex X A L W)
  | .inl (x,w) => insert (.inl x) (G.lines x w)
  | .inr _ => ∅

@[simp] theorem point {x y : X} {w : W} :
    Sum.inl y ∈ G.tile (p := p) (.inl (x,w)) ↔ y = x := by
  simp [tile,lines]

@[simp] theorem on_line {x : X} {w u : W} {a : A} {l : L} :
    Sum.inr (u,a,l) ∈ G.tile (p := p) (.inl (x,w)) ↔ u = w ∧ l = G.line a x := by
  simp [tile,lines,eq_comm]

theorem size (x : X) (w : W) :
    (G.tile (p := p) (.inl (x,w))).card = Fintype.card A + 1 := by
  rw [tile,card_insert_of_notMem (by simp [lines]),lines,card_image_of_injective,card_univ]
  exact fun _ _ h => congrArg (fun t => t.2.1) (Sum.inr.inj h)

theorem linear {e f : Edge X W p} (hne : e ≠ f) :
    (G.tile e ∩ G.tile f).card ≤ 1 := by
  rcases e with ⟨x,w⟩|i <;> rcases f with ⟨y,u⟩|j
  · apply card_le_one.mpr
    rintro (z|⟨v,a,l⟩) hz (z'|⟨v',b,l'⟩) hz' <;>
      simp only [mem_inter,point,on_line] at hz hz'
    · exact congrArg Sum.inl (hz.1.trans hz'.1.symm)
    · exact (hne (congrArg Sum.inl (Prod.ext (hz.1.symm.trans hz.2)
        (hz'.1.1.symm.trans hz'.2.1)))).elim
    · exact (hne (congrArg Sum.inl (Prod.ext (hz'.1.symm.trans hz'.2)
        (hz.1.1.symm.trans hz.2.1)))).elim
    · by_cases hab : a = b
      · subst b
        rw [hz.1.1,hz'.1.1,hz.1.2,hz'.1.2]
      have hxy := G.meet a b hab x y (hz.1.2.symm.trans hz.2.2)
        (hz'.1.2.symm.trans hz'.2.2)
      exact (hne (congrArg Sum.inl (Prod.ext hxy (hz.1.1.symm.trans hz.2.1)))).elim
  all_goals simp [tile]

variable [Fintype X] [Fintype W]

theorem degree_point (x : X) :
    (univ.filter fun e : Edge X W p => Sum.inl x ∈ G.tile e).card = Fintype.card W := by
  let f : W → Edge X W p := fun w => Sum.inl (x,w)
  have he : (univ.filter fun e : Edge X W p => Sum.inl x ∈ G.tile e) = univ.image f := by
    ext e
    rcases e with ⟨y,w⟩|i
    · simp [f]
    · rw [mem_filter]; simp [tile,f]
  rw [he,card_image_of_injective,card_univ]
  exact fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)

theorem degree_line (w : W) (a : A) (l : L) :
    (univ.filter fun e : Edge X W p => Sum.inr (w,a,l) ∈ G.tile e).card =
      (univ.filter fun x => G.line a x = l).card := by
  let f : X → Edge X W p := fun x => Sum.inl (x,w)
  have he : (univ.filter fun e : Edge X W p => Sum.inr (w,a,l) ∈ G.tile e) =
      (univ.filter fun x => G.line a x = l).image f := by
    ext e
    rcases e with ⟨y,u⟩|i
    · simp [f,eq_comm,and_comm]
    · rw [mem_filter]; simp [tile,f]
  rw [he,card_image_of_injective]
  exact fun _ _ h => congrArg Prod.fst (Sum.inl.inj h)


def pad (X W : Type) [Fintype X] [Fintype W] (d : ℕ) :=
  Fintype.card X * (d - Fintype.card W)

variable {B U : Type} (d : ℕ)
def offers (read : X → W → Finset B)
    (live : (B → U) → Finset (Vertex X A L W))
    (localTest : ∀ x w t t', (∀ b ∈ read x w, t b = t' b) →
      (G.tile (p := pad X W d) (.inl (x,w)) ⊆ live t ↔
        G.tile (p := pad X W d) (.inl (x,w)) ⊆ live t')) :
    Offers (Edge X W (pad X W d)) (Vertex X A L W) B U where
  vertices := G.tile
  reads e := Sum.elim (fun x => read x.1 x.2) (fun _ => ∅) e
  eligible e t := (∃ x w, e = Sum.inl (x,w)) ∧ G.tile e ⊆ live t
  localTest := by
    rintro (⟨x,w⟩ | i) t t' h
    · exact and_congr_right fun _ => localTest x w t t' h
    · simp

omit [Fintype A] [DecidableEq A] [DecidableEq X] [DecidableEq W] [DecidableEq L] in
theorem pool_card (hw : Fintype.card W ≤ d) :
    (univ : Finset (Edge X W (pad X W d))).card = Fintype.card X * d := by
  rw [card_univ]
  unfold Edge
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,pad,
    ← Nat.mul_add,Nat.add_sub_of_le hw]

theorem degree_cap (hw : Fintype.card W ≤ d)
    (hl : ∀ a l, (univ.filter fun x => G.line a x = l).card ≤ d) (v : Vertex X A L W) :
    (univ.filter fun e : Edge X W (pad X W d) => v ∈ G.tile e).card ≤ d := by
  rcases v with x|⟨w,a,l⟩
  · rw [degree_point]; exact hw
  · rw [degree_line]; exact hl a l

theorem scale (read : X → W → Finset B)
    (live : (B → U) → Finset (Vertex X A L W))
    (ht : ∀ x w t t', (∀ b ∈ read x w, t b = t' b) →
      (G.tile (p := pad X W d) (.inl (x,w)) ⊆ live t ↔
        G.tile (p := pad X W d) (.inl (x,w)) ⊆ live t'))
    (t : B → U) (H : ℝ) (hd : 0 < d) (hn : 0 < Fintype.card X)
    (hw : Fintype.card W ≤ d)
    (hl : ∀ a l, (univ.filter fun x => G.line a x = l).card ≤ d)
    (large : 2*(Fintype.card A:ℝ) ≤ Fintype.card X)
    (cap : (d:ℝ) ≤ H*Fintype.card X)
    (count : ((live t).card:ℝ) ≤ H*Fintype.card X) :
    ((G.offers d read live ht).board univ (live t) t).Scale
      (Fintype.card A) d (Fintype.card X) H := by
  classical
  let Q := (G.offers d read live ht).board univ (live t) t
  have ha (e : Edge X W (pad X W d)) (he : e ∈ Q.active) :
      (∃ x w, e = Sum.inl (x,w)) ∧ G.tile e ⊆ live t :=
    (mem_filter.mp he).2
  refine ⟨⟨subset_univ _,fun e he => (ha e he).2,?_,?_,?_⟩,
    by exact_mod_cast hd,by exact_mod_cast hn,?_,cap,count,large⟩
  · intro e he
    obtain ⟨x,w,rfl⟩ := (ha e he).1
    exact G.size (p := pad X W d) x w
  · exact fun _ _ _ _ h => G.linear h
  · intro v
    apply Nat.cast_le.mpr
    apply le_trans _ (G.degree_cap d hw hl v)
    exact card_le_card fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  · change ((univ : Finset (Edge X W (pad X W d))).card:ℝ) = _
    rw [pool_card d hw,Nat.cast_mul]

end Web
end
end AsymmetricCovering
