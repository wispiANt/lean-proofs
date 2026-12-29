module
public import Critical.Actual
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany Real Filter Topology
namespace Critical.Tree
variable {r n k l t : ℕ} {p : Fin r → ℝ} {C : Table r k}

theorem accepts_mono {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) {c d : Entry}
    (h : probability a c ≤ probability a d) {x y : ℕ} (e : y ≤ x)
    (g : accepts a r t l x c) : accepts a r t l y d := by
  cases c with
  | neg => exact False.elim g
  | pos =>
    cases d with
    | neg => exact False.elim (zero_lt_one.not_ge h)
    | pos => trivial
    | real b => exact False.elim ((Phi_mem _).2.not_ge h)
  | real b =>
    cases d with
    | neg => exact False.elim ((Phi_mem _).1.not_ge h)
    | pos => trivial
    | real z =>
      have f := (div_le_div_iff_of_pos_right (sigma_pos ha)).mp (Phi_strict.le_iff_le.mp
        (show Φ (b / σ a) ≤ Φ (z / σ a) from h))
      simp only [accepts] at g ⊢
      linarith [mul_le_mul_of_nonneg_left f (sqrt_nonneg l),show (y:ℝ) ≤ x by exact_mod_cast e]

def paid (p : Fin r → ℝ) (t : ℕ) (C : Table r k) (l : ℕ) : Fin r → Family (k+l) := by
  classical
  exact fun i => univ.filter fun X => accepts (p i) r t l X.card (C i (front l X))

@[simp] theorem paid_mem (p : Fin r → ℝ) (t : ℕ) (C : Table r k) (l : ℕ) (i) (X) :
    X ∈ paid p t C l i ↔ accepts (p i) r t l X.card (C i (front l X)) := by simp [paid]

theorem move_card {X : PointSet n} {a b} (ha : a ∈ X) (hb : b ∉ X) :
    (insert b (X.erase a)).card = X.card := by
  rw [card_insert_of_notMem (fun h => hb (mem_of_mem_erase h)),card_erase_of_mem ha]
  have := card_pos.mpr ⟨a,ha⟩
  omega

theorem front_move {y : Cells r k} (h : Ordered y) (i) (X : PointSet (k+l)) (a b)
    (ha : a ∈ X) (ab : a < b) (hb : b ∉ X) :
    y i (front l X) ≤ y i (front l (insert b (X.erase a))) := by
  induction b using Fin.addCases with
  | right b =>
    apply h.1
    intro j hj
    simp [front,sep] at hj
    exact mem_filter.mpr ⟨mem_univ _,hj.2⟩
  | left b =>
    induction a using Fin.addCases with
    | right a => change k+a.val < b.val at ab; omega
    | left a =>
      rw [show front l (insert (Fin.castAdd l b) (X.erase (Fin.castAdd l a))) =
        move a b (front l X) by ext; simp [move,front]]
      exact h.2 i _ a (by simp [front,ha]) b ab (by simp [front,hb])

theorem paid_canonical (hp : Parameters p) (h : Feasible t C) (o : Ordered (probs p C)) (l : ℕ) :
    Canonical t (paid p t C l) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro X hx
    apply lift_cross hp h l X
    intro i
    have hx' := hx i
    rw [mem_dual,paid_mem,show front l (X i)ᶜ = head l (X i) by ext; simp [front,head]] at hx'
    exact mem_filter.mpr ⟨mem_univ _,accepts_mono (hp.valid i) le_rfl
      (by rw [← omissions_split (X i),glue_card]; omega) hx'⟩
  · intro i X hx Y sub
    rw [paid_mem] at hx ⊢
    exact accepts_mono (hp.valid i) (o.1 i (show front l Y ⊆ front l X from fun j hj => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp hj).2⟩))
      (card_le_card sub) hx
  intro i X hx a ha b ab hb
  rw [paid_mem] at hx ⊢
  exact accepts_mono (hp.valid i) (front_move o i X a b ha ab hb) (move_card ha hb).le hx

theorem paid_limit (hp : Parameters p) (t : ℕ) (C : Table r k) (i) (A : PointSet k) :
    Tendsto (fun l => sections p (paid p t C l) i A) atTop (𝓝 (probs p C i A)) := by
  have e (l) (B : PointSet l) : B ∈ fiber (paid p t C l i) A ↔
      accepts (p i) r t l (A.card+B.card) (C i A) := by simp
  unfold sections sectionProb probs
  cases d : C i A with
  | neg =>
    have z (l) : fiber (paid p t C l i) A = ∅ := by ext B; simp only [e,d,accepts,notMem_empty]
    simp [z,μ,probability]
  | pos =>
    have z (l) : fiber (paid p t C l i) A = univ := by ext B; simp only [e,d,accepts,mem_univ]
    simp [z,mass_univ,probability]
  | real c =>
    have z (l : ℕ) : fiber (paid p t C l i) A =
        cutoff l (l*(1-p i)+c*√l+(-((t:ℝ)/r)-A.card)) := by
      ext B
      rw [e,d,accepts,cutoff,mem_filter,and_iff_right (mem_univ _),Nat.cast_add]
      constructor <;> intro w <;> linarith
    simp_rw [z]
    simpa only [probability,normalMass,sigma_compl] using
      fixed_offset (hp.omit i) c (-((t:ℝ)/r)-A.card)
end Critical.Tree
