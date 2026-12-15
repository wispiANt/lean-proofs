module

public import Rainbow.Coins
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset
namespace Rainbow
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def missing : Finset (V × V) :=
  univ.filter fun z => z.1 ≠ z.2 ∧ ¬G.Adj z.1 z.2

def witnesses (x y : V) := G.neighborFinset x ∩ G.neighborFinset y

@[simp] lemma mem_witnesses {x y w : V} :
    w ∈ witnesses G x y ↔ G.Adj x w ∧ G.Adj y w := by simp [witnesses]

/-- A two-colouring of unordered pairs with a rainbow two-edge path for each nonedge. -/
def TwoRainbow : Prop :=
  ∃ c : Sym2 V → Bool, ∀ x y, x ≠ y → ¬G.Adj x y →
    ∃ w, G.Adj x w ∧ G.Adj y w ∧ c s(x,w) ≠ c s(y,w)

def Ore (s : ℕ) : Prop :=
  ∀ x y, x ≠ y → ¬G.Adj x y → Fintype.card V + s ≤ G.degree x + G.degree y

omit [DecidableEq V] in
lemma of_min_degree (s : ℕ) (h : ∀ x, Fintype.card V + 2*s ≤ 2 * G.degree x) :
    Ore G (2*s) := by
  intro x y _ _
  have := h x
  have := h y
  omega

lemma codegree {s : ℕ} (h : Ore G s) {x y : V} (hne : x ≠ y) (hn : ¬G.Adj x y) :
    s ≤ (witnesses G x y).card := by
  have a := card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
  have b := card_le_univ (G.neighborFinset x ∪ G.neighborFinset y)
  have c := h x y hne hn
  unfold SimpleGraph.degree at c
  unfold witnesses
  omega

def loss (p : Sym2 V → ℚ) (z : V × V) : ℚ :=
  ∏ w ∈ witnesses G z.1 z.2, collision (p s(z.1,w)) (p s(z.2,w))

def fail (c : Sym2 V → Bool) (z : V × V) : ℚ :=
  ∏ w ∈ witnesses G z.1 z.2, same (c s(z.1,w)) (c s(z.2,w))

lemma pair_loss (p : Sym2 V → ℚ) (z : V × V) (hz : z ∈ missing G) :
    avg p (fun c => fail G c z) = loss G p z := by
  have h := (mem_filter.mp hz).2
  apply avg_pairs p _ (fun w => s(z.1,w)) (fun w => s(z.2,w))
  · intro u _ v _ huv
    rcases Sym2.eq_iff.mp huv with h | h
    · exact h.2
    · exact h.2.trans h.1
  · intro u _ v _ huv
    rcases Sym2.eq_iff.mp huv with h | h
    · exact h.2
    · exact h.2.trans h.1
  · intro u hu v hv he
    rcases Sym2.eq_iff.mp he with e | e
    · exact h.1 e.1
    · exact ((mem_witnesses G).mp hv).1.ne e.1

theorem by_loss (p : Sym2 V → ℚ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (h : ∑ z ∈ missing G, loss G p z < 1) : TwoRainbow G := by
  classical
  by_contra bad
  unfold TwoRainbow at bad
  push_neg at bad
  have lower (c : Sym2 V → Bool) : 1 ≤ ∑ z ∈ missing G, fail G c z := by
    obtain ⟨x,y,hxy,hn,hc⟩ := bad c
    have hm : (x,y) ∈ missing G := mem_filter.mpr ⟨mem_univ _,hxy,hn⟩
    have hone : fail G c (x,y) = 1 := by
      apply prod_eq_one
      intro w hw
      obtain ⟨a,b⟩ := (mem_witnesses G).mp hw
      simp [same, hc w a b]
    rw [← hone]
    apply single_le_sum _ hm
    intro z _
    apply prod_nonneg
    intro w _
    unfold same
    split <;> norm_num
  apply (not_le.mpr h)
  calc
    1 = ∑ c, wt p c := (total p).symm
    _ ≤ ∑ c, wt p c * ∑ z ∈ missing G, fail G c z := by
      apply sum_le_sum
      intro c _
      apply le_mul_of_one_le_right _ (lower c)
      apply prod_nonneg
      intro e _
      unfold mass
      split
      · exact (hp e).1
      · exact sub_nonneg.mpr (hp e).2
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (pair_loss G p)
