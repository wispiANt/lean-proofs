module

public import FracC4.Defs

@[expose] public section

/-!
# Theorem 1(b): integral C4-packings of Eulerian orientations of K_{r,c}

Definitions are in `FracC4/Defs.lean`. Proof: average over
independent cyclic shifts (one per column) of fixed bijections P_x -> N_x, bound the second moment of
the imbalance D_uv, pick a good realisation, and match paths u->x->v with paths v->y->u.
-/

namespace FracC4

namespace Bipartite

variable {r c : ℕ}

namespace Packing

open Finset

/-! ## Part A helpers (as in `FracC4/Eulerian.lean`) -/

/-- `N A u v = #{x : u → x → v}`. -/
def N (A : Fin r → Fin c → Bool) (u v : Fin r) : ℕ :=
  (univ.filter fun x => A u x = true ∧ A v x = false).card

lemma sum_ite_const {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (a : ℝ) :
    ∑ y, (if P y then a else 0) = ((univ.filter P).card : ℝ) * a := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma rowcount {A : Fin r → Fin c → Bool} (hA : IsEulerian A) (u : Fin r) :
    ∑ x, (if A u x = true then (1 : ℝ) else 0) = c / 2 := by
  rw [sum_ite_const, mul_one]
  have h : (2 : ℝ) * ((univ.filter fun x => A u x = true).card : ℝ) = c := by
    exact_mod_cast hA.1 u
  linarith

lemma N_symm {A : Fin r → Fin c → Bool} (hA : IsEulerian A) (u v : Fin r) :
    (N A u v : ℝ) = N A v u := by
  have key : ∀ x, (if A u x = true ∧ A v x = false then (1 : ℝ) else 0) =
      (if A v x = true ∧ A u x = false then 1 else 0) +
        ((if A u x = true then 1 else 0) - (if A v x = true then 1 else 0)) := by
    intro x
    cases A u x <;> cases A v x <;> norm_num
  have e1 : (N A u v : ℝ) = ∑ x, (if A u x = true ∧ A v x = false then (1 : ℝ) else 0) := by
    rw [sum_ite_const, mul_one]; rfl
  have e2 : (N A v u : ℝ) = ∑ x, (if A v x = true ∧ A u x = false then (1 : ℝ) else 0) := by
    rw [sum_ite_const, mul_one]; rfl
  rw [e1, e2, Finset.sum_congr rfl fun x _ => key x, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, rowcount hA u, rowcount hA v]
  ring

lemma colcount {A : Fin r → Fin c → Bool} (hA : IsEulerian A) (x : Fin c) (b : Bool) :
    2 * (univ.filter fun u => A u x = b).card = r := by
  have h1 := hA.2 x
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
    (fun u => A u x = true)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h3 : (univ.filter fun u => ¬ (fun u => A u x = true) u) =
      univ.filter fun u => A u x = false := by
    ext u; simp
  rw [h3] at h2
  cases b
  · omega
  · exact h1

/-! ## Averaging over `Ω = Fin c → Fin m` -/

lemma sum_prod_eval {m : ℕ} (F : Fin c → Fin m → ℝ) :
    ∑ ω : Fin c → Fin m, ∏ i, F i (ω i) = ∏ i, ∑ j, F i j := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma sum_eval_one {m : ℕ} (hm : (0 : ℝ) < m) (x : Fin c) (g : Fin m → ℝ) :
    ∑ ω : Fin c → Fin m, g (ω x) = (m : ℝ) ^ c * ((∑ j, g j) / m) := by
  have hm' : (m : ℝ) ≠ 0 := hm.ne'
  have key := sum_prod_eval (c := c) (fun i (j : Fin m) => if i = x then g j else (1 : ℝ))
  simp only [Finset.prod_ite_eq', Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte] at key
  rw [key]
  have hpt : ∀ i : Fin c, ∑ j, (if i = x then g j else (1 : ℝ)) =
      (m : ℝ) * (if i = x then (∑ j, g j) / m else 1) := by
    intro i
    by_cases h : i = x
    · simp only [h, ↓reduceIte]; field_simp
    · simp [h]
  rw [Finset.prod_congr rfl (fun i _ => hpt i), Finset.prod_mul_distrib]
  simp

lemma sum_eval_two {m : ℕ} (hm : (0 : ℝ) < m) {x x' : Fin c} (hx : x ≠ x')
    (g h : Fin m → ℝ) :
    ∑ ω : Fin c → Fin m, g (ω x) * h (ω x') =
      (m : ℝ) ^ c * ((∑ j, g j) / m * ((∑ j, h j) / m)) := by
  have hm' : (m : ℝ) ≠ 0 := hm.ne'
  have key := sum_prod_eval (c := c)
    (fun i (j : Fin m) => (if i = x then g j else (1 : ℝ)) * (if i = x' then h j else 1))
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq,
    Finset.mem_univ, ↓reduceIte] at key
  rw [key]
  have hpt : ∀ i : Fin c, ∑ j, (if i = x then g j else (1 : ℝ)) * (if i = x' then h j else 1) =
      (m : ℝ) * ((if i = x then (∑ j, g j) / m else 1) * (if i = x' then (∑ j, h j) / m else 1)) := by
    intro i
    by_cases h1 : i = x
    · subst h1
      simp only [hx, ↓reduceIte, mul_one]; field_simp
    · by_cases h2 : i = x'
      · subst h2
        simp only [h1, ↓reduceIte, one_mul]; field_simp
      · simp [h1, h2]
  rw [Finset.prod_congr rfl (fun i _ => hpt i), Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp

lemma second_moment {m : ℕ} (hm : (0 : ℝ) < m) (z : Fin c → Fin m → ℝ) (B : ℝ)
    (hsum : ∑ x, ∑ s, z x s = 0) (hb : ∀ x, ∑ s, z x s ^ 2 ≤ B) :
    ∑ ω : Fin c → Fin m, (∑ x, z x (ω x)) ^ 2 ≤ (m : ℝ) ^ c * (c * B / m) := by
  have expand : ∑ ω : Fin c → Fin m, (∑ x, z x (ω x)) ^ 2 =
      ∑ x, ∑ x', ∑ ω : Fin c → Fin m, z x (ω x) * z x' (ω x') := by
    simp_rw [sq, Finset.sum_mul_sum]
    refine (Finset.sum_comm).trans ?_
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
  have hpair : ∀ x x', ∑ ω : Fin c → Fin m, z x (ω x) * z x' (ω x') =
      (m : ℝ) ^ c * ((∑ s, z x s) * (∑ s, z x' s) / m ^ 2) +
        (if x = x' then (m : ℝ) ^ c * ((∑ s, z x s ^ 2) / m - (∑ s, z x s) ^ 2 / m ^ 2)
          else 0) := by
    intro x x'
    by_cases h : x = x'
    · subst h
      have e := sum_eval_one hm x (fun s => z x s ^ 2)
      beta_reduce at e
      rw [if_pos rfl, show (∑ ω : Fin c → Fin m, z x (ω x) * z x (ω x)) =
        ∑ ω : Fin c → Fin m, z x (ω x) ^ 2 from Finset.sum_congr rfl (fun ω _ => (sq _).symm), e]
      ring
    · rw [if_neg h, sum_eval_two hm h (z x) (z x')]
      ring
  rw [expand, Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => hpair x x'))]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h0 : ∑ x, ∑ x', (m : ℝ) ^ c * ((∑ s, z x s) * (∑ s, z x' s) / m ^ 2) = 0 := by
    have : ∀ x, ∑ x', (m : ℝ) ^ c * ((∑ s, z x s) * (∑ s, z x' s) / m ^ 2) =
        (m : ℝ) ^ c * (∑ s, z x s) / m ^ 2 * ∑ x', ∑ s, z x' s := by
      intro x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    simp only [this, hsum, mul_zero, Finset.sum_const_zero]
  rw [h0, zero_add]
  calc ∑ x, (m : ℝ) ^ c * ((∑ s, z x s ^ 2) / m - (∑ s, z x s) ^ 2 / m ^ 2)
      ≤ ∑ x : Fin c, (m : ℝ) ^ c * (B / m) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 : 0 ≤ (∑ s, z x s) ^ 2 / (m : ℝ) ^ 2 := by positivity
        have h2 : (∑ s, z x s ^ 2) / (m : ℝ) ≤ B / m := by
          gcongr
          exact hb x
        linarith
    _ = (m : ℝ) ^ c * (c * B / m) := by simp; ring

/-! ## Shifted bijections in one column -/

section shift

variable (A : Fin r → Fin c → Bool) {m : ℕ}
  (eP : ∀ x : Fin c, Fin m ≃ {u : Fin r // A u x = true})
  (eN : ∀ x : Fin c, Fin m ≃ {u : Fin r // A u x = false})

/-- Column `x`, shift `s`: the in-neighbour `u = eP x i` is sent to `eN x (i + s)`. -/
def tau (x : Fin c) (s : Fin m) (u : Fin r) : Fin r :=
  if h : A u x = true then (eN x ((eP x).symm ⟨u, h⟩ + s)).1 else u

lemma tau_false {x : Fin c} {s : Fin m} {u : Fin r} (h : A u x = true) :
    A (tau A eP eN x s u) x = false := by
  unfold tau; rw [dif_pos h]; exact (eN x _).2

lemma tau_inj [NeZero m] {x : Fin c} {s : Fin m} {u u' : Fin r} (h : A u x = true)
    (h' : A u' x = true) (he : tau A eP eN x s u = tau A eP eN x s u') : u = u' := by
  unfold tau at he
  rw [dif_pos h, dif_pos h'] at he
  have h1 := (eN x).injective (Subtype.ext he)
  have h2 := add_right_cancel h1
  have h3 := (eP x).symm.injective h2
  exact congrArg Subtype.val h3

lemma tau_count [NeZero m] {x : Fin c} {u v : Fin r} (hu : A u x = true) (hv : A v x = false) :
    ∑ s : Fin m, (if tau A eP eN x s u = v then (1 : ℝ) else 0) = 1 := by
  have key : ∀ s, tau A eP eN x s u = v ↔
      s = (eN x).symm ⟨v, hv⟩ - (eP x).symm ⟨u, hu⟩ := by
    intro s
    unfold tau
    rw [dif_pos hu]
    constructor
    · intro he
      have this : eN x ((eP x).symm ⟨u, hu⟩ + s) = ⟨v, hv⟩ := Subtype.ext he
      rw [eq_sub_iff_add_eq, ← this, Equiv.symm_apply_apply, add_comm]
    · intro hs
      have e : (eP x).symm ⟨u, hu⟩ + ((eN x).symm ⟨v, hv⟩ - (eP x).symm ⟨u, hu⟩) =
          (eN x).symm ⟨v, hv⟩ := by abel
      rw [hs, e, Equiv.apply_symm_apply]
  simp only [key, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Indicator that the chosen path at column `x` (shift `s`) is `u → x → v`. -/
noncomputable def ind (x : Fin c) (s : Fin m) (u v : Fin r) : ℝ :=
  if A u x = true ∧ tau A eP eN x s u = v then 1 else 0

lemma sum_ind [NeZero m] (x : Fin c) (u v : Fin r) :
    ∑ s, ind A eP eN x s u v = if A u x = true ∧ A v x = false then 1 else 0 := by
  unfold ind
  by_cases hu : A u x = true
  · by_cases hv : A v x = false
    · simp only [hu, hv, true_and, and_self, ↓reduceIte]
      exact tau_count A eP eN hu hv
    · have hne : ∀ s, ¬ (tau A eP eN x s u = v) := by
        intro s he
        apply hv
        rw [← he]
        exact tau_false A eP eN hu
      simp [hu, hv, hne]
  · simp [hu]

lemma sum_ind_v (x : Fin c) (s : Fin m) (u : Fin r) :
    ∑ v, ind A eP eN x s u v = if A u x = true then 1 else 0 := by
  unfold ind
  by_cases hu : A u x = true <;> simp [hu]

lemma sq_ind_le [NeZero m] (x : Fin c) (u v : Fin r) :
    ∑ s, (ind A eP eN x s u v - ind A eP eN x s v u) ^ 2 ≤ 1 := by
  have hpt : ∀ s, (ind A eP eN x s u v - ind A eP eN x s v u) ^ 2 ≤
      ind A eP eN x s u v + ind A eP eN x s v u := by
    intro s; unfold ind; split_ifs <;> norm_num
  calc ∑ s, (ind A eP eN x s u v - ind A eP eN x s v u) ^ 2
      ≤ ∑ s, (ind A eP eN x s u v + ind A eP eN x s v u) :=
        Finset.sum_le_sum (fun s _ => hpt s)
    _ = (if A u x = true ∧ A v x = false then 1 else 0) +
          (if A v x = true ∧ A u x = false then 1 else 0) := by
        rw [Finset.sum_add_distrib, sum_ind, sum_ind]
    _ ≤ 1 := by
        by_cases h1 : A u x = true <;> by_cases h2 : A v x = true <;> simp [h1, h2]

lemma sum_z_zero {A : Fin r → Fin c → Bool} (hA : IsEulerian A)
    (eP : ∀ x : Fin c, Fin m ≃ {u : Fin r // A u x = true})
    (eN : ∀ x : Fin c, Fin m ≃ {u : Fin r // A u x = false}) [NeZero m] (u v : Fin r) :
    ∑ x, ∑ s, (ind A eP eN x s u v - ind A eP eN x s v u) = 0 := by
  simp only [Finset.sum_sub_distrib, sum_ind]
  rw [sum_ite_const, sum_ite_const]
  have := N_symm hA u v
  unfold N at this
  rw [this]
  ring

/-- The imbalance `D_uv(ω) = N_uv - N_vu` of a realisation `ω`. -/
noncomputable def Dv (ω : Fin c → Fin m) (u v : Fin r) : ℝ :=
  ∑ x, (ind A eP eN x (ω x) u v - ind A eP eN x (ω x) v u)

end shift

/-! ## From one realisation to a packing -/

lemma exists_matching {α β : Type*} [DecidableEq α] [DecidableEq β] (n : ℕ) :
    ∀ (P : Finset α) (Q : Finset β), n ≤ P.card → n ≤ Q.card →
      ∃ M ⊆ P ×ˢ Q, M.card = n ∧ (∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b) ∧
        (∀ a ∈ M, ∀ b ∈ M, a.2 = b.2 → a = b) := by
  induction n with
  | zero =>
    intro P Q _ _
    exact ⟨∅, Finset.empty_subset _, rfl, by simp, by simp⟩
  | succ n ih =>
    intro P Q hP hQ
    obtain ⟨a, ha⟩ : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb⟩ : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨M, hMsub, hMcard, h1, h2⟩ := ih (P.erase a) (Q.erase b)
      (by rw [Finset.card_erase_of_mem ha]; omega) (by rw [Finset.card_erase_of_mem hb]; omega)
    have hmem : ∀ q ∈ M, q.1 ≠ a ∧ q.2 ≠ b ∧ q.1 ∈ P ∧ q.2 ∈ Q := by
      intro q hq
      have := hMsub hq
      rw [Finset.mem_product, Finset.mem_erase, Finset.mem_erase] at this
      exact ⟨this.1.1, this.2.1, this.1.2, this.2.2⟩
    have hnot : (a, b) ∉ M := fun h => (hmem _ h).1 rfl
    refine ⟨insert (a, b) M, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rw [Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · exact Finset.mem_product.mpr ⟨ha, hb⟩
      · exact Finset.mem_product.mpr ⟨(hmem q hq).2.2.1, (hmem q hq).2.2.2⟩
    · rw [Finset.card_insert_eq_ite, if_neg hnot, hMcard]
    · intro q hq q' hq' he
      rw [Finset.mem_insert] at hq hq'
      rcases hq with rfl | hq <;> rcases hq' with rfl | hq'
      · rfl
      · exact absurd he.symm (hmem _ hq').1
      · exact absurd he (hmem _ hq).1
      · exact h1 q hq q' hq' he
    · intro q hq q' hq' he
      rw [Finset.mem_insert] at hq hq'
      rcases hq with rfl | hq <;> rcases hq' with rfl | hq'
      · rfl
      · exact absurd he.symm (hmem _ hq').2.1
      · exact absurd he (hmem _ hq).2.1
      · exact h2 q hq q' hq' he

lemma sum_sym {n : ℕ} (g : Fin n → Fin n → ℝ) (hs : ∀ u v, g u v = g v u)
    (hd : ∀ u, g u u = 0) :
    ∑ u, ∑ v, g u v = 2 * ∑ u, ∑ v, (if u < v then g u v else 0) := by
  have hpt : ∀ u v, g u v = (if u < v then g u v else 0) + (if v < u then g v u else 0) := by
    intro u v
    rcases lt_trichotomy u v with h | rfl | h
    · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring
    · simp [hd]
    · rw [if_neg (not_lt.mpr h.le), if_pos h, hs]; ring
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hpt u v))]
  simp only [Finset.sum_add_distrib]
  have hB : ∑ u : Fin n, ∑ v : Fin n, (if v < u then g v u else 0) =
      ∑ u : Fin n, ∑ v : Fin n, (if u < v then g u v else 0) := Finset.sum_comm
  rw [hB]; ring

lemma card_eq_sum2 {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Finset (α × β)) :
    (M.card : ℝ) = ∑ x, ∑ y, if (x, y) ∈ M then (1 : ℝ) else 0 := by
  rw [← Fintype.sum_prod_type' (fun x y => if (x, y) ∈ M then (1 : ℝ) else 0)]
  simp

lemma edgeInd_ne_zero {u v w : Fin r} {x y z : Fin c} (h : edgeInd (u, x, v, y) (w, z) ≠ 0) :
    (w = u ∧ z = x) ∨ (w = v ∧ z = x) ∨ (w = v ∧ z = y) ∨ (w = u ∧ z = y) := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  apply h
  simp only [edgeInd, Prod.mk.injEq, h1, h2, h3, h4, ↓reduceIte]
  norm_num

lemma edgeInd_le_one {u v : Fin r} {x y : Fin c} (huv : u ≠ v) (hxy : x ≠ y)
    (p : Fin r × Fin c) : edgeInd (u, x, v, y) p ≤ 1 := by
  obtain ⟨w, z⟩ := p
  simp only [edgeInd, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- Number of columns `x` whose chosen path is `u → x → v`. -/
def cnt (A : Fin r → Fin c → Bool) (σ : Fin c → Fin r → Fin r) (u v : Fin r) : ℕ :=
  (univ.filter fun x => A u x = true ∧ σ x u = v).card

lemma packing_of_sigma (A : Fin r → Fin c → Bool) (σ : Fin c → Fin r → Fin r)
    (hS1 : ∀ x u, A u x = true → A (σ x u) x = false)
    (hS2 : ∀ x u u', A u x = true → A u' x = true → σ x u = σ x u' → u = u') :
    ∃ S, IsPacking A S ∧
      (S.card : ℝ) * 2 = ∑ u, ∑ v, ((min (cnt A σ u v) (cnt A σ v u) : ℕ) : ℝ) := by
  have hM : ∀ u v : Fin r, ∃ M ⊆ (univ.filter fun x => A u x = true ∧ σ x u = v) ×ˢ
      (univ.filter fun x => A v x = true ∧ σ x v = u),
      M.card = min (cnt A σ u v) (cnt A σ v u) ∧ (∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b) ∧
        (∀ a ∈ M, ∀ b ∈ M, a.2 = b.2 → a = b) :=
    fun u v => exists_matching _ _ _ (min_le_left _ _) (min_le_right _ _)
  choose M hMsub hMcard hM1 hM2 using hM
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin r × Fin c × Fin r × Fin c),
      S = univ.filter (fun t => t.1 < t.2.2.1 ∧ (t.2.1, t.2.2.2) ∈ M t.1 t.2.2.1) := ⟨_, rfl⟩
  have memS : ∀ u x v y, (u, x, v, y) ∈ S → u < v ∧ (x, y) ∈ M u v ∧ A u x = true ∧
      σ x u = v ∧ A v y = true ∧ σ y v = u := by
    intro u x v y ht
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨hlt, hm⟩ := ht
    have := hMsub u v hm
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact ⟨hlt, hm, this.1.1, this.1.2, this.2.1, this.2.2⟩
  refine ⟨S, ?_, ?_⟩
  · unfold IsPacking
    refine ⟨?_, ?_⟩
    · rintro ⟨u, x, v, y⟩ ht
      obtain ⟨hlt, -, hux, hσx, hvy, hσy⟩ := memS u x v y ht
      refine ⟨ne_of_lt hlt, hux, ?_, hvy, ?_⟩
      · rw [← hσx]; exact hS1 x u hux
      · rw [← hσy]; exact hS1 y v hvy
    · rintro ⟨w, z⟩
      have le1 : ∀ t ∈ S, edgeInd t (w, z) ≤ 1 := by
        rintro ⟨u, x, v, y⟩ ht
        obtain ⟨hlt, -, hux, -, hvy, hσy⟩ := memS u x v y ht
        have huy : A u y = false := by rw [← hσy]; exact hS1 y v hvy
        have hxy : x ≠ y := by
          rintro rfl; rw [hux] at huy; exact absurd huy (by decide)
        exact edgeInd_le_one (ne_of_lt hlt) hxy _
      have uniq : ∀ t ∈ S, ∀ t' ∈ S, edgeInd t (w, z) ≠ 0 → edgeInd t' (w, z) ≠ 0 → t = t' := by
        rintro ⟨u, x, v, y⟩ ht ⟨u', x', v', y'⟩ ht' h h'
        obtain ⟨hlt, hm, hux, hσx, hvy, hσy⟩ := memS u x v y ht
        obtain ⟨hlt', hm', hux', hσx', hvy', hσy'⟩ := memS u' x' v' y' ht'
        have hvx : A v x = false := by rw [← hσx]; exact hS1 x u hux
        have huy : A u y = false := by rw [← hσy]; exact hS1 y v hvy
        have hvx' : A v' x' = false := by rw [← hσx']; exact hS1 x' u' hux'
        have huy' : A u' y' = false := by rw [← hσy']; exact hS1 y' v' hvy'
        have bad : ∀ {a b : Fin r} {p q : Fin c}, A a p = true → A b q = false → a = b → p = q →
            False := by
          intro a b p q h1 h2 h3 h4
          subst h3; subst h4
          rw [h1] at h2
          exact absurd h2 (by decide)
        have cA : u = u' → x = x' → (u, x, v, y) = (u', x', v', y') := by
          intro h1 h2; subst h1; subst h2
          have hv := hσx.symm.trans hσx'
          subst hv
          have := Prod.mk.inj (hM1 _ _ _ hm _ hm' rfl)
          rw [this.2]
        have cB : v = v' → y = y' → (u, x, v, y) = (u', x', v', y') := by
          intro h1 h2; subst h1; subst h2
          have hu := hσy.symm.trans hσy'
          subst hu
          have := Prod.mk.inj (hM2 _ _ _ hm _ hm' rfl)
          rw [this.1]
        have cC : v = v' → x = x' → (u, x, v, y) = (u', x', v', y') := by
          intro h1 h2; subst h1; subst h2
          exact cA (hS2 _ _ _ hux hux' (hσx.trans hσx'.symm)) rfl
        have cD : u = u' → y = y' → (u, x, v, y) = (u', x', v', y') := by
          intro h1 h2; subst h1; subst h2
          exact cB (hS2 _ _ _ hvy hvy' (hσy.trans hσy'.symm)) rfl
        have cE : u = v' → x = y' → False := by
          intro h1 h2; subst h1; subst h2
          have e := hσx.symm.trans hσy'
          subst e
          exact lt_asymm hlt hlt'
        have cE' : v = u' → y = x' → False := by
          intro h1 h2; subst h1; subst h2
          have e := hσy.symm.trans hσx'
          subst e
          exact lt_asymm hlt hlt'
        have cF : v = u' → x = y' → False := by
          intro h1 h2; subst h1; subst h2
          have e := hS2 _ _ _ hux hvy' (hσx.trans hσy'.symm)
          subst e
          exact lt_asymm hlt hlt'
        have cF' : u = v' → y = x' → False := by
          intro h1 h2; subst h1; subst h2
          have e := hS2 _ _ _ hux' hvy (hσx'.trans hσy.symm)
          subst e
          exact lt_asymm hlt hlt'
        rcases edgeInd_ne_zero h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases edgeInd_ne_zero h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
        -- (1,1)
        · exact cA (h1.symm.trans h3) (h2.symm.trans h4)
        · exact (bad hux hvx' (h1.symm.trans h3) (h2.symm.trans h4)).elim
        · exact (cE (h1.symm.trans h3) (h2.symm.trans h4)).elim
        · exact (bad hux huy' (h1.symm.trans h3) (h2.symm.trans h4)).elim
        -- (2,_)
        · exact (bad hux' hvx (h3.symm.trans h1) (h4.symm.trans h2)).elim
        · exact cC (h1.symm.trans h3) (h2.symm.trans h4)
        · exact (bad hvy' hvx (h3.symm.trans h1) (h4.symm.trans h2)).elim
        · exact (cF (h1.symm.trans h3) (h2.symm.trans h4)).elim
        -- (3,_)
        · exact (cE' (h1.symm.trans h3) (h2.symm.trans h4)).elim
        · exact (bad hvy hvx' (h1.symm.trans h3) (h2.symm.trans h4)).elim
        · exact cB (h1.symm.trans h3) (h2.symm.trans h4)
        · exact (bad hvy huy' (h1.symm.trans h3) (h2.symm.trans h4)).elim
        -- (4,_)
        · exact (bad hux' huy (h3.symm.trans h1) (h4.symm.trans h2)).elim
        · exact (cF' (h1.symm.trans h3) (h2.symm.trans h4)).elim
        · exact (bad hvy' huy (h3.symm.trans h1) (h4.symm.trans h2)).elim
        · exact cD (h1.symm.trans h3) (h2.symm.trans h4)
      rw [← Finset.sum_filter_ne_zero]
      have hcard : (S.filter fun t => edgeInd t (w, z) ≠ 0).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        rw [Finset.mem_filter] at ha hb
        exact uniq a ha.1 b hb.1 ha.2 hb.2
      calc ∑ t ∈ S.filter (fun t => edgeInd t (w, z) ≠ 0), edgeInd t (w, z)
          ≤ ∑ t ∈ S.filter (fun t => edgeInd t (w, z) ≠ 0), (1 : ℝ) :=
            Finset.sum_le_sum (fun t ht => le1 t (Finset.mem_filter.mp ht).1)
        _ = ((S.filter fun t => edgeInd t (w, z) ≠ 0).card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hcard
  · have hcnt0 : ∀ u, cnt A σ u u = 0 := by
      intro u
      unfold cnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro x - ⟨h1, h2⟩
      have := hS1 x u h1
      rw [h2, h1] at this
      exact absurd this (by decide)
    have hcardS : (S.card : ℝ) = ∑ u, ∑ v, (if u < v then ((M u v).card : ℝ) else 0) := by
      rw [hS, Finset.card_filter]
      push_cast
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      refine (Finset.sum_comm).trans ?_
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases huv : u < v
      · simp only [huv, true_and, ↓reduceIte]
        exact (card_eq_sum2 _).symm
      · simp [huv]
    have hsym : ∑ u, ∑ v, ((min (cnt A σ u v) (cnt A σ v u) : ℕ) : ℝ) =
        2 * ∑ u, ∑ v, (if u < v then ((min (cnt A σ u v) (cnt A σ v u) : ℕ) : ℝ) else 0) :=
      sum_sym _ (fun u v => by rw [min_comm]) (fun u => by rw [hcnt0]; simp)
    rw [hcardS, hsym]
    simp only [hMcard]
    ring

/-! ## Assembly -/

theorem main (A : Fin r → Fin c → Bool) (hA : IsEulerian A) (hr : 0 < r) (hc : 0 < c) :
    ∃ S, IsPacking A S ∧ (r : ℝ) * c / 4 * (1 - Real.sqrt (2 * r / c)) ≤ S.card := by
  classical
  set m := (univ.filter fun u => A u ⟨0, hc⟩ = true).card with hmdef
  have hr2 : 2 * m = r := colcount hA ⟨0, hc⟩ true
  have hm0 : 0 < m := by omega
  have hcardT : ∀ x, (univ.filter fun u => A u x = true).card = m := by
    intro x; have := colcount hA x true; omega
  have hcardF : ∀ x, (univ.filter fun u => A u x = false).card = m := by
    intro x; have := colcount hA x false; omega
  haveI : NeZero m := ⟨by omega⟩
  haveI : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  obtain ⟨eP⟩ : Nonempty (∀ x : Fin c, Fin m ≃ {u : Fin r // A u x = true}) :=
    ⟨fun x => (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hcardT x)).symm⟩
  obtain ⟨eN⟩ : Nonempty (∀ x : Fin c, Fin m ≃ {u : Fin r // A u x = false}) :=
    ⟨fun x => (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hcardF x)).symm⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hrm : (r : ℝ) = 2 * m := by exact_mod_cast hr2.symm
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
  -- second moment for every pair
  have hmom : ∀ u v, ∑ ω : Fin c → Fin m, Dv A eP eN ω u v ^ 2 ≤ (m : ℝ) ^ c * (c * 1 / m) :=
    fun u v => second_moment hmpos
      (fun x s => ind A eP eN x s u v - ind A eP eN x s v u) 1
      (sum_z_zero hA eP eN u v) (fun x => sq_ind_le A eP eN x u v)
  have htot : ∑ ω : Fin c → Fin m, ∑ u, ∑ v, Dv A eP eN ω u v ^ 2 ≤
      ∑ ω : Fin c → Fin m, ((r : ℝ) * r * (c * 1 / m)) := by
    calc ∑ ω : Fin c → Fin m, ∑ u, ∑ v, Dv A eP eN ω u v ^ 2
        = ∑ u, ∑ ω : Fin c → Fin m, ∑ v, Dv A eP eN ω u v ^ 2 := Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ ω : Fin c → Fin m, Dv A eP eN ω u v ^ 2 :=
          Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
      _ ≤ ∑ u : Fin r, ∑ v : Fin r, (m : ℝ) ^ c * (c * 1 / m) :=
          Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hmom u v))
      _ = ∑ ω : Fin c → Fin m, ((r : ℝ) * r * (c * 1 / m)) := by simp; ring
  obtain ⟨ω, -, hω⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htot
  -- the packing from ω
  obtain ⟨S, hSpack, hScard⟩ := packing_of_sigma A (fun x => tau A eP eN x (ω x))
    (fun x u h => tau_false A eP eN h) (fun x u u' h h' he => tau_inj A eP eN h h' he)
  refine ⟨S, hSpack, ?_⟩
  have hn : ∀ u v, ((cnt A (fun x => tau A eP eN x (ω x)) u v : ℕ) : ℝ) =
      ∑ x, ind A eP eN x (ω x) u v := by
    intro u v
    simp only [cnt, ind, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  have hDn : ∀ u v, Dv A eP eN ω u v =
      (cnt A (fun x => tau A eP eN x (ω x)) u v : ℝ) - cnt A (fun x => tau A eP eN x (ω x)) v u := by
    intro u v
    rw [hn u v, hn v u, ← Finset.sum_sub_distrib]
    rfl
  have hmin : ∀ a b : ℕ, ((min a b : ℕ) : ℝ) = ((a : ℝ) + b - |(a : ℝ) - b|) / 2 := by
    intro a b
    push_cast
    rcases le_total (a : ℝ) b with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  have hsumn : ∑ u, ∑ v, (cnt A (fun x => tau A eP eN x (ω x)) u v : ℝ) = c * m := by
    calc ∑ u, ∑ v, (cnt A (fun x => tau A eP eN x (ω x)) u v : ℝ)
        = ∑ u, ∑ v, ∑ x, ind A eP eN x (ω x) u v := by simp only [hn]
      _ = ∑ u, ∑ x, ∑ v, ind A eP eN x (ω x) u v :=
          Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
      _ = ∑ x, ∑ u, ∑ v, ind A eP eN x (ω x) u v := Finset.sum_comm
      _ = ∑ x : Fin c, (m : ℝ) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_congr rfl (fun u _ => sum_ind_v A eP eN x (ω x) u), sum_ite_const,
            mul_one, hcardT x]
      _ = c * m := by simp
  have hsumn' : ∑ u, ∑ v, (cnt A (fun x => tau A eP eN x (ω x)) v u : ℝ) = c * m := by
    rw [Finset.sum_comm]; exact hsumn
  have e1 : ∑ u, ∑ v, ((min (cnt A (fun x => tau A eP eN x (ω x)) u v)
      (cnt A (fun x => tau A eP eN x (ω x)) v u) : ℕ) : ℝ) =
      (c * m + c * m - ∑ u, ∑ v, |Dv A eP eN ω u v|) / 2 := by
    have pt : ∀ u v, ((min (cnt A (fun x => tau A eP eN x (ω x)) u v)
        (cnt A (fun x => tau A eP eN x (ω x)) v u) : ℕ) : ℝ) =
        ((cnt A (fun x => tau A eP eN x (ω x)) u v : ℝ) +
          cnt A (fun x => tau A eP eN x (ω x)) v u - |Dv A eP eN ω u v|) / 2 := by
      intro u v; rw [hmin, hDn]
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => pt u v))]
    simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsumn, hsumn']
  have h4S : (S.card : ℝ) * 4 = r * c - ∑ u, ∑ v, |Dv A eP eN ω u v| := by
    linear_combination 2 * hScard + 2 * e1 - (c : ℝ) * hrm
  -- Cauchy–Schwarz over ordered pairs
  have hCS : (∑ u, ∑ v, |Dv A eP eN ω u v|) ^ 2 ≤
      (r : ℝ) * r * ∑ u, ∑ v, Dv A eP eN ω u v ^ 2 := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r × Fin r))
      (fun p => |Dv A eP eN ω p.1 p.2|) (fun _ => (1 : ℝ))
    have hc1 : ∑ p : Fin r × Fin r, (fun _ => (1 : ℝ)) p ^ 2 = r * r := by simp
    have hc2 : ∑ p : Fin r × Fin r, (fun p => |Dv A eP eN ω p.1 p.2|) p * (fun _ => (1 : ℝ)) p =
        ∑ u, ∑ v, |Dv A eP eN ω u v| := by
      simp only [mul_one]; exact Fintype.sum_prod_type' (fun u v => |Dv A eP eN ω u v|)
    have hc3 : ∑ p : Fin r × Fin r, (fun p => |Dv A eP eN ω p.1 p.2|) p ^ 2 =
        ∑ u, ∑ v, Dv A eP eN ω u v ^ 2 := by
      simp only [sq_abs]; exact Fintype.sum_prod_type' (fun u v => Dv A eP eN ω u v ^ 2)
    rw [hc1, hc2, hc3] at cs
    linarith
  have hT0 : 0 ≤ ∑ u, ∑ v, |Dv A eP eN ω u v| :=
    Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => abs_nonneg _))
  have hT2 : (∑ u, ∑ v, |Dv A eP eN ω u v|) ^ 2 ≤ 2 * (r : ℝ) ^ 3 * c := by
    have e : (r : ℝ) * r * (r * r * (c * 1 / m)) = 2 * (r : ℝ) ^ 3 * c := by
      rw [hrm]; field_simp <;> ring
    calc (∑ u, ∑ v, |Dv A eP eN ω u v|) ^ 2 ≤ (r : ℝ) * r * ∑ u, ∑ v, Dv A eP eN ω u v ^ 2 := hCS
      _ ≤ (r : ℝ) * r * (r * r * (c * 1 / m)) := mul_le_mul_of_nonneg_left hω (by positivity)
      _ = 2 * (r : ℝ) ^ 3 * c := e
  have hX0 : 0 ≤ (r : ℝ) * c * Real.sqrt (2 * r / c) := by positivity
  have hX2 : ((r : ℝ) * c * Real.sqrt (2 * r / c)) ^ 2 = 2 * (r : ℝ) ^ 3 * c := by
    have hs : Real.sqrt (2 * r / c) ^ 2 = 2 * (r : ℝ) / c := Real.sq_sqrt (by positivity)
    calc ((r : ℝ) * c * Real.sqrt (2 * r / c)) ^ 2
        = (r : ℝ) ^ 2 * c ^ 2 * Real.sqrt (2 * r / c) ^ 2 := by ring
      _ = (r : ℝ) ^ 2 * c ^ 2 * (2 * r / c) := by rw [hs]
      _ = 2 * (r : ℝ) ^ 3 * c := by field_simp <;> ring
  have hTX : ∑ u, ∑ v, |Dv A eP eN ω u v| ≤ (r : ℝ) * c * Real.sqrt (2 * r / c) := by
    nlinarith [hT2, hX2, hT0, hX0]
  nlinarith [h4S, hTX]

end Packing

/-- **Theorem 1(b).** If `r ≤ c`, every Eulerian orientation of `K_{r,c}` has an arc-disjoint
`C₄`-packing with at least `(r c / 4) (1 - √(2r/c))` cycles. (If `r = 0` or `c = 0` the bound is
`0`; in Lean `2 * r / c = 0` when `c = 0`.) -/
theorem c4_packing_eulerian_proof (A : Fin r → Fin c → Bool) (hA : IsEulerian A) (hrc : r ≤ c) :
    ∃ S, IsPacking A S ∧ (r : ℝ) * c / 4 * (1 - Real.sqrt (2 * r / c)) ≤ S.card := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · refine ⟨∅, by simp [IsPacking], ?_⟩
    subst hr; simp
  rcases Nat.eq_zero_or_pos c with hc | hc
  · refine ⟨∅, by simp [IsPacking], ?_⟩
    subst hc; simp
  exact Packing.main A hA hr hc

end Bipartite

end FracC4
