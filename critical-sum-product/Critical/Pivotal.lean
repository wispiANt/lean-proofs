module
public import Critical.Compact
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany
namespace Critical
variable {r n t : ℕ} {p : Fin r → ℝ} {D : Fin r → Family n}

def unlock (j : Fin n) (U : Family n) : Family n :=
  univ.filter fun Y => Y.erase j ∈ U

def changeBit (j : Fin n) (U : Family n) : Family n :=
  univ.filter fun Y => Y.erase j ∈ U ∧ insert j Y ∉ U

@[simp] theorem mem_unlock (j : Fin n) (U : Family n) (Y) : Y ∈ unlock j U ↔ Y.erase j ∈ U := by
  simp [unlock]

theorem unlock_sub {U : Family n} (h : Downward U) (j : Fin n) : U ⊆ unlock j U :=
  fun _ a => (mem_unlock _ _ _).mpr (h _ a _ (erase_subset _ _))

theorem unlock_cross (h : Cross (t+1) (fun i => dual (D i))) (j : Fin n) :
    Cross t (fun i => dual (unlock j (D i))) := by
  intro X hx
  have e (i) : insert j (X i) ∈ dual (D i) := by
    rw [mem_dual,show (insert j (X i))ᶜ = (X i)ᶜ.erase j by ext; simp]
    simpa using hx i
  have g := h _ e
  have s : (univ.filter fun a => ∀ i, a ∈ insert j (X i)) ⊆
      insert j (univ.filter fun a => ∀ i, a ∈ X i) := by
    intro a ha
    by_cases u : a = j
    · simp [u]
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,fun i =>
      (mem_insert.mp ((mem_filter.mp ha).2 i)).resolve_left u⟩)
  exact Nat.le_of_succ_le_succ (g.trans ((card_le_card s).trans (card_insert_le _ _)))

theorem unlock_mass {U : Family n} (h : Downward U) (j : Fin n) (q : ℝ) :
    μ q (unlock j U) = μ q U + q*μ q (changeBit j U) := by
  let E := unlock j U \ U
  let Z := E.image fun X => X.erase j
  have a (X) (hx : X ∈ E) : j ∈ X := by
    by_contra z
    exact (mem_sdiff.mp hx).2 (by simpa [z] using (mem_sdiff.mp hx).1)
  have b (X) (hx : X ∈ E) : insert j (X.erase j) = X := insert_erase (a X hx)
  have dis : Disjoint E Z := by
    apply disjoint_left.mpr
    intro X hx hz
    obtain ⟨Y,_,rfl⟩ := mem_image.mp hz
    exact notMem_erase _ _ (a _ hx)
  have e : changeBit j U = E ∪ Z := by
    ext X
    rw [changeBit,mem_filter,and_iff_right (mem_univ _),mem_union]
    constructor
    · rintro ⟨x,y⟩
      by_cases z : j ∈ X
      · exact Or.inl (mem_sdiff.mpr ⟨(mem_unlock _ _ _).mpr x,by simpa [z] using y⟩)
      exact Or.inr (mem_image.mpr ⟨insert j X,mem_sdiff.mpr ⟨by simp [z]; simpa [z] using x,y⟩,
        erase_insert z⟩)
    rintro (x|x)
    · exact ⟨(mem_unlock _ _ _).mp (mem_sdiff.mp x).1,by
        rw [insert_eq_of_mem (a X x)]; exact (mem_sdiff.mp x).2⟩
    obtain ⟨Y,y,rfl⟩ := mem_image.mp x
    rw [erase_idem,b Y y]
    exact ⟨(mem_unlock _ _ _).mp (mem_sdiff.mp y).1,(mem_sdiff.mp y).2⟩
  have f : μ q (unlock j U) = μ q U + μ q E := by
    unfold μ E
    rw [add_comm,sum_sdiff (unlock_sub h j)]
  rw [f,e,μ,μ,μ,sum_union dis,sum_image (show Set.InjOn (fun X : PointSet n => X.erase j) ↑E from
    fun X hx Y hy v => by dsimp at v; rw [← b X hx,← b Y hy,v]),← sum_add_distrib,mul_sum]
  congr 1
  apply sum_congr rfl
  intro X hx
  have l := card_pos.mpr ⟨j,a X hx⟩
  have u := card_finset_fin_le X
  rw [card_erase_of_mem (a X hx),show n-(X.card-1) = n-X.card+1 by omega,
    pow_succ,show q^X.card = q^(X.card-1)*q by rw [← pow_succ,Nat.sub_add_cancel l]]
  ring

theorem prod_gap {x y : Fin r → ℝ} (l : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i)
    (u : ∀ i, x i ≤ 1) (i : Fin r) :
    (y i-x i)*(∏ j, x j) ≤ (∏ j, y j)-(∏ j, x j) := by
  have c := prod_nonneg (s := univ.erase i) (fun j _ => l j)
  have e := prod_le_prod₀ (s := univ.erase i) (fun j _ => l j) (fun j _ => h j)
  rw [← mul_prod_erase _ x (mem_univ i),← mul_prod_erase _ y (mem_univ i)]
  linarith only [mul_le_mul_of_nonneg_left e ((l i).trans (h i)),
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left c (u i)) (sub_nonneg.mpr (h i))]

theorem unlock_le (hp : Parameters p) (h : Cross (t+1) (fun i => dual (D i))) (j : Fin n) :
    ∏ i, μ (1-p i) (unlock j (D i)) ≤ M p t := by
  have g := (score_le_Mn hp (unlock_cross h j)).trans (Mn_le_M hp t n)
  simpa only [score,← mass_dual (p _),dual_dual] using g

theorem pivotal (hp : Parameters p) (h : Cross (t+1) (fun i => dual (D i)))
    (d : ∀ i, Downward (D i)) (j : Fin n) (i : Fin r) (e : M p t = G p)
    (pos : 0 < ∏ m, μ (1-p m) (D m)) :
    μ (1-p i) (changeBit j (D i)) ≤ (G p - ∏ m, μ (1-p m) (D m)) /
      ((1-p i)*(∏ m, μ (1-p m) (D m))) := by
  have a := prod_gap (fun m => (mass_mem (hp.omit m) (D m)).1)
    (fun m => mass_mono (hp.omit m) (unlock_sub (d m) j))
    (fun m => (mass_mem (hp.omit m) _).2) i
  rw [unlock_mass (d i),add_sub_cancel_left] at a
  rw [le_div_iff₀ (mul_pos (hp.omit i).1 pos)]
  linarith only [a,(unlock_le hp h j).trans_eq e]
end Critical
