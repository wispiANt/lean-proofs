module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
noncomputable section
open Finset
namespace GoodSets

variable {α : Type} [Fintype α] [DecidableEq α]

def Uniform (k : ℕ) (H : Finset (Finset α)) : Prop :=
  ∀ U ∈ H, U.card = k

def Marks (H : Finset (Finset α)) (S e : Finset α) : Prop :=
  e ⊆ S ∧ ∀ x ∈ e, S.erase x ∈ H

def good (k : ℕ) (E H : Finset (Finset α)) : Finset (Finset α) := by
  classical
  exact (univ.powersetCard (k+1)).filter fun S => ∃ e ∈ E, Marks H S e

def deg (H : Finset (Finset α)) (x : α) : ℕ :=
  (H.filter fun U => x ∈ U).card

def ratio (E H : Finset (Finset α)) : ℝ :=
  ((good 3 E H).card : ℝ)^2 / (E.card * (H.card : ℝ)^2)

def other (e : Finset α) (x : α) : α :=
  if h : (e.erase x).Nonempty then h.choose else x

omit [Fintype α] in
lemma other_spec {e : Finset α} {x : α} (h : e.card = 2) (hx : x ∈ e) :
    other e x ≠ x ∧ other e x ∈ e := by
  have h' : (e.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx, h]; decide)
  unfold other
  rw [dite_eq_left h']
  exact mem_erase.mp h'.choose_spec

abbrev Record (α : Type) := Σ _ : Finset α, α × Finset α × Finset α
abbrev Output (α : Type) := Σ _ : α, Finset α × Finset α

def encode : Record α → Output α
  | ⟨e,x,S,T⟩ => ⟨x,S.erase (other e x),T.erase x⟩

def decode (p : Finset α → Finset α) : Output α → Record α
  | ⟨x,U,V⟩ =>
    let T := insert x V
    let e := p T
    ⟨e,x,insert (other e x) U,T⟩

omit [Fintype α] in
lemma recover (p : Finset α → Finset α) (e S T : Finset α) (x : α)
    (ht : p T = e) (hx : x ∈ T) (hy : other e x ∈ S) :
    decode p (encode ⟨e,x,S,T⟩) = ⟨e,x,S,T⟩ := by
  simp [encode, decode, insert_erase hx, ht, insert_erase hy]

variable {k : ℕ} {E H : Finset (Finset α)}

lemma mem_good {S : Finset α} : S ∈ good k E H ↔
    S.card = k+1 ∧ ∃ e ∈ E, Marks H S e := by
  classical
  simp [good]

lemma selectMark (k : ℕ) (E H : Finset (Finset α)) :
    ∃ p : Finset α → Finset α, ∀ S ∈ good k E H, p S ∈ E ∧ Marks H S (p S) := by
  classical
  have h : ∀ S, ∃ e, S ∈ good k E H → e ∈ E ∧ Marks H S e := by
    intro S
    by_cases hs : S ∈ good k E H
    · obtain ⟨e,he⟩ := (mem_good.mp hs).2
      exact ⟨e, fun _ => he⟩
    · exact ⟨∅,fun h => (hs h).elim⟩
  exact Classical.skolem.mp h

def outs (H : Finset (Finset α)) : Finset (Output α) :=
  univ.sigma fun x => (H.filter fun U => x ∈ U) ×ˢ (H.filter fun V => x ∉ V)

lemma count (k : ℕ) (he : Uniform 2 E) (H : Finset (Finset α)) :
    2 * (good k E H).card^2 ≤ E.card * (outs H).card := by
  obtain ⟨p,hp⟩ := selectMark k E H
  let F := fun e => (good k E H).filter fun S => p S = e
  let R : Finset (Record α) := E.sigma fun e => e ×ˢ (F e ×ˢ F e)
  have spec : ∀ r ∈ R, encode r ∈ outs H ∧ decode p (encode r) = r := by
    rintro ⟨e,x,S,T⟩ hr
    simp only [R,F,mem_sigma,mem_product,mem_filter] at hr
    obtain ⟨he',hx,⟨hs,ps⟩,ht,pt⟩ := hr
    have ms := (hp S hs).2
    have mt := (hp T ht).2
    rw [ps] at ms
    rw [pt] at mt
    obtain ⟨hne,hy⟩ := other_spec (he e he') hx
    refine ⟨?_,recover p e S T x pt (mt.1 hx) (ms.1 hy)⟩
    simp only [encode,outs,mem_sigma,mem_product,mem_filter]
    exact ⟨mem_univ _,⟨ms.2 _ hy,mem_erase.mpr ⟨hne.symm,ms.1 hx⟩⟩,
      mt.2 _ hx,notMem_erase _ _⟩
  have inj : R.card ≤ (outs H).card := by
    apply card_le_card_of_injOn encode (fun r hr => (spec r hr).1)
    intro r hr s hs eq
    exact (spec r hr).2.symm.trans ((congrArg (decode p) eq).trans (spec s hs).2)
  have size : R.card = 2 * ∑ e ∈ E, (F e).card^2 := by
    unfold R
    rw [card_sigma, mul_sum]
    exact sum_congr rfl fun e h => by rw [card_product,card_product,he e h,pow_two]
  have tot : (good k E H).card = ∑ e ∈ E, (F e).card :=
    card_eq_sum_card_fiberwise (f := p) fun S hs => (hp S hs).1
  rw [tot]
  have cs := sq_sum_le_card_mul_sum_sq (s := E) (f := fun e => (F e).card)
  simp only [Nat.cast_id] at cs
  rw [size] at inj
  exact (Nat.mul_le_mul_left 2 cs).trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ inj)

lemma incidence (hh : Uniform k H) : ∑ x, deg H x = k * H.card := by
  simp only [deg,card_filter]
  rw [sum_comm, mul_comm]
  calc
    _ = ∑ _U ∈ H, k := by
      apply sum_congr rfl
      intro U hu
      rw [sum_boole, Nat.cast_id, ← hh U hu]
      congr 1
      ext
      simp
    _ = _ := by simp

lemma budget (hh : Uniform k H) :
    (outs H).card + ∑ x, deg H x ^ 2 = k * H.card^2 := by
  unfold outs
  rw [card_sigma, ← sum_add_distrib, pow_two H.card, ← mul_assoc, ← incidence hh, sum_mul]
  apply sum_congr rfl
  intro x _
  unfold deg
  rw [card_product, pow_two, ← mul_add, add_comm, card_filter_add_card_filter_not]

theorem capacity_proof {k : ℕ} (_hk : 2 ≤ k) (E H : Finset (Finset α))
    (he : Uniform 2 E) (hh : Uniform k H) :
    2 * (good k E H).card^2 ≤ E.card * (k * H.card^2 - ∑ x, deg H x ^ 2) := by
  have b := budget hh
  rw [← b, Nat.add_sub_cancel]
  exact count k he H

theorem finite_bound_proof {k : ℕ} (_hk : 2 ≤ k) (E H : Finset (Finset α))
    (he : Uniform 2 E) (hh : Uniform k H) (hn : k ≤ Fintype.card α) :
    2 * Fintype.card α * (good k E H).card^2 ≤
      k * (Fintype.card α - k) * E.card * H.card^2 := by
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := deg H)
  rw [incidence hh,card_univ,Nat.cast_id] at cs
  have aux : Fintype.card α * (outs H).card ≤ k * (Fintype.card α - k) * H.card^2 := by
    apply Nat.le_of_add_le_add_right (b := (k * H.card)^2)
    calc
      _ ≤ Fintype.card α * ((outs H).card + ∑ x, deg H x ^ 2) := by
        rw [mul_add]
        exact Nat.add_le_add_left cs _
      _ = _ := by
        rw [budget hh]
        conv_lhs => lhs; rw [← Nat.sub_add_cancel hn]
        ring
  calc
    _ = Fintype.card α * (2 * (good k E H).card^2) := by ring
    _ ≤ Fintype.card α * (E.card * (outs H).card) := Nat.mul_le_mul_left _ (count k he H)
    _ = E.card * (Fintype.card α * (outs H).card) := by ring
    _ ≤ E.card * (k * (Fintype.card α - k) * H.card^2) := Nat.mul_le_mul_left _ aux
    _ = _ := by ring

theorem strict_bound_proof (E H : Finset (Finset α)) (he : Uniform 2 E) (hh : Uniform 3 H)
    (hm : 0 < E.card) (hp : 0 < H.card) :
    ratio E H ≤ (3/2) * (1 - 3 / (Fintype.card α : ℝ)) ∧ ratio E H < 3/2 := by
  obtain ⟨U,hu⟩ := card_pos.mp hp
  have hn : 3 ≤ Fintype.card α := (hh U hu) ▸ card_le_univ U
  have b := finite_bound_proof (by decide : 2 ≤ 3) E H he hh hn
  have br : 2 * (Fintype.card α : ℝ) * ((good 3 E H).card : ℝ)^2 ≤
      3 * ((Fintype.card α : ℝ) - 3) * E.card * (H.card : ℝ)^2 := by
    have b' := Nat.cast_le (α := ℝ) |>.mpr b
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn] at b'
    exact_mod_cast b'
  have hn' : (0 : ℝ) < Fintype.card α := by exact_mod_cast (show 0 < Fintype.card α by omega)
  have bound : ratio E H ≤ (3/2) * (1 - 3 / (Fintype.card α : ℝ)) := by
    unfold ratio
    field_simp
    nlinarith only [br]
  refine ⟨bound,bound.trans_lt ?_⟩
  have : (0 : ℝ) < 3 / Fintype.card α := by positivity
  linarith

section Parts
variable {q : ℕ}
abbrev Point (k q : ℕ) := Fin k × Fin q

def part (i : Fin k) (q : ℕ) : Finset (Point k q) :=
  univ.image fun j => (i,j)

@[simp] lemma mem_part {i : Fin k} {x : Point k q} :
    x ∈ part i q ↔ x.1 = i := by
  cases x
  simp [part,eq_comm]

def pairs (k q : ℕ) : Finset (Finset (Point k q)) :=
  univ.biUnion fun i => (part i q).powersetCard 2

lemma pair_spec {e : Finset (Point k q)} :
    e ∈ pairs k q ↔ ∃ i, e ⊆ part i q ∧ e.card = 2 := by
  simp [pairs,mem_powersetCard]

lemma pair_bound (k q : ℕ) : 2 * (pairs k q).card ≤ k * q * (q-1) := by
  have b : (pairs k q).card ≤ k * q.choose 2 := by
    unfold pairs
    refine card_biUnion_le.trans ?_
    have sz (i : Fin k) : (part i q).card = q := by
      unfold part
      rw [card_image_of_injective _ (by intro a b h; simpa using h)]
      simp
    simp [card_powersetCard,sz]
  rw [Nat.choose_two_right] at b
  calc
    _ ≤ 2 * (k * (q * (q-1) / 2)) := Nat.mul_le_mul_left _ b
    _ = k * (q * (q-1) / 2 * 2) := by ring
    _ ≤ k * (q * (q-1)) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = _ := by ring

def blocks (k q : ℕ) : Finset (Finset (Point k q)) := by
  classical
  exact (univ.powersetCard k).filter fun U =>
    (∀ i, ∃ y ∈ U, y.1 = i) ∧ Set.InjOn Prod.fst (U : Set (Point k q))

lemma block_spec {U : Finset (Point k q)} :
    U ∈ blocks k q ↔ U.card = k ∧ (∀ i, ∃ y ∈ U, y.1 = i) ∧
      Set.InjOn Prod.fst (U : Set (Point k q)) := by
  classical
  simp [blocks]

lemma exchange {U : Finset (Point k q)} {x : Point k q}
    (hu : U ∈ blocks k q) (hx : x ∉ U) :
    insert x U ∈ good k (pairs k q) (blocks k q) := by
  obtain ⟨sz,cov,inj⟩ := block_spec.mp hu
  obtain ⟨y,hy,ey⟩ := cov x.1
  have ne : x ≠ y := by rintro rfl; contradiction
  have mem : y ∈ insert x U := mem_insert_of_mem hy
  have sz' : (insert x U).card = k+1 := by rw [card_insert_of_notMem hx,sz]
  refine mem_good.mpr ⟨sz', {x,y}, pair_spec.mpr ⟨x.1,?_,by simp [ne]⟩,?_,?_⟩
  · intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> simp [ey]
  · simp [hy]
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · simpa [hx] using hu
    refine block_spec.mpr ⟨by rw [card_erase_of_mem mem,sz']; omega,?_,?_⟩
    · intro i
      by_cases hi : x.1 = i
      · exact ⟨x,mem_erase.mpr ⟨ne,mem_insert_self ..⟩,hi⟩
      obtain ⟨v,hv,ev⟩ := cov i
      exact ⟨v,mem_erase.mpr ⟨by rintro rfl; exact hi (ey.symm.trans ev),
        mem_insert_of_mem hv⟩,ev⟩
    · intro a ha b hb eq
      obtain ⟨na,ha⟩ := mem_erase.mp ha
      obtain ⟨nb,hb⟩ := mem_erase.mp hb
      rcases mem_insert.mp ha with rfl|ua <;> rcases mem_insert.mp hb with rfl|ub
      · rfl
      · exact (nb (inj ub hy (eq.symm.trans ey.symm))).elim
      · exact (na (inj ua hy (eq.trans ey.symm))).elim
      · exact inj ua ub eq

lemma forced {U e : Finset (Point k q)} {x : Point k q}
    (hu : U ∈ blocks k q) (he : e ∈ pairs k q) (hs : e ⊆ insert x U) :
    x ∈ e := by
  obtain ⟨i,sub,sz⟩ := pair_spec.mp he
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp sz
  have ha : a ∈ ({a,b} : Finset _) := by simp
  have hb : b ∈ ({a,b} : Finset _) := by simp
  rcases mem_insert.mp (hs ha) with rfl|ua
  · exact ha
  rcases mem_insert.mp (hs hb) with rfl|ub
  · exact hb
  exact (ne ((block_spec.mp hu).2.2 ua ub
    ((mem_part.mp (sub ha)).trans (mem_part.mp (sub hb)).symm))).elim

lemma extensions (k q : ℕ) :
    (blocks k q).card * (k*q-k) ≤ 2 * (good k (pairs k q) (blocks k q)).card := by
  let H := blocks k q
  let G := good k (pairs k q) H
  obtain ⟨p,hp⟩ := selectMark k (pairs k q) H
  let A : Finset (Σ _ : Finset (Point k q), Point k q) := H.sigma fun U => univ \ U
  let f : (Σ _ : Finset (Point k q), Point k q) → (Σ _ : Finset (Point k q), Point k q) :=
    fun ⟨U,x⟩ => ⟨insert x U,x⟩
  have b : A.card ≤ (G.sigma fun S => p S).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨U,x⟩ h
      obtain ⟨hu,hx⟩ := mem_sigma.mp h
      have g := exchange hu (mem_sdiff.mp hx).2
      exact mem_sigma.mpr ⟨g,forced hu (hp _ g).1 (hp _ g).2.1⟩
    · let d : (Σ _ : Finset (Point k q), Point k q) → (Σ _ : Finset (Point k q), Point k q) :=
        fun ⟨S,x⟩ => ⟨S.erase x,x⟩
      have inv : ∀ a ∈ A, d (f a) = a := by
        rintro ⟨U,x⟩ ha
        have hx : x ∉ U := (mem_sdiff.mp (mem_sigma.mp ha).2).2
        simp [d,f,hx]
      intro a ha b hb h
      exact (inv a ha).symm.trans ((congrArg d h).trans (inv b hb))
  have sa : A.card = H.card * (k*q-k) := by
    unfold A
    rw [card_sigma]
    calc
      _ = ∑ _U ∈ H, (k*q-k) := by
        apply sum_congr rfl
        intro U hu
        rw [card_sdiff_of_subset (subset_univ _), (block_spec.mp hu).1]
        simp [Point]
      _ = _ := by simp
  have sb : (G.sigma fun S => p S).card = 2 * G.card := by
    rw [card_sigma]
    calc
      _ = ∑ _S ∈ G, 2 := by
        apply sum_congr rfl
        intro S hs
        obtain ⟨_,_,sz⟩ := pair_spec.mp (hp S hs).1
        exact sz
      _ = _ := by simp [mul_comm]
  rw [sa,sb] at b
  exact b

lemma blocks_pos (k q : ℕ) (hq : 2 ≤ q) : 0 < (blocks k q).card := by
  let j : Fin q := ⟨0,by omega⟩
  let f := fun i : Fin k => (i,j)
  refine card_pos.mpr ⟨univ.image f, block_spec.mpr ⟨?_,?_,?_⟩⟩
  · rw [card_image_of_injective _ (by intro a b h; simpa [f] using h)]
    simp
  · exact fun i => ⟨f i,mem_image_of_mem f (mem_univ i),rfl⟩
  · intro a ha b hb eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨l,_,rfl⟩ := mem_image.mp hb
    exact congrArg f (show i = l from eq)

lemma lower_arith (k q h m j : ℕ)
    (hm : 2*m ≤ k*q*(q-1)) (hj : h*(k*q-k) ≤ 2*j) :
    k * (k*q-k) * m * h^2 ≤ 2 * (k*q) * j^2 := by
  have eq : k*q-k = k*(q-1) := by rw [Nat.mul_sub, mul_one]
  have b : 2*m ≤ q*(k*q-k) := hm.trans (by rw [eq]; exact le_of_eq (by ring))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = k * (k*q-k) * h^2 * (2*m) := by ring
    _ ≤ k * (k*q-k) * h^2 * (q*(k*q-k)) := Nat.mul_le_mul_left _ b
    _ = k*q * (h*(k*q-k))^2 := by ring
    _ ≤ k*q * (2*j)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _)
    _ = _ := by ring

theorem extremizers_proof (k q : ℕ) (hk : 2 ≤ k) (hq : 2 ≤ q) :
    ∃ E H : Finset (Finset (Fin k × Fin q)), Uniform 2 E ∧ Uniform k H ∧
      0 < E.card ∧ 0 < H.card ∧
      2 * (k*q) * (good k E H).card^2 = k * (k*q - k) * E.card * H.card^2 := by
  have he : Uniform 2 (pairs k q) := by
    intro e h
    obtain ⟨_,_,sz⟩ := pair_spec.mp h
    exact sz
  have hh : Uniform k (blocks k q) := fun _ h => (block_spec.mp h).1
  have hn : k < k*q := by nlinarith
  have hp := blocks_pos k q hq
  have b := finite_bound_proof hk _ _ he hh (by simpa [Point] using hn.le)
  simp only [Point,Fintype.card_prod,Fintype.card_fin] at b
  have low := extensions k q
  refine ⟨_,_,he,hh,?_,hp,le_antisymm b (lower_arith _ _ _ _ _ (pair_bound k q) low)⟩
  have hj : 0 < 2 * (good k (pairs k q) (blocks k q)).card :=
    lt_of_lt_of_le (Nat.mul_pos hp (Nat.sub_pos_of_lt hn)) low
  by_contra! h
  have z := Nat.eq_zero_of_le_zero h
  rw [z,mul_zero,zero_mul] at b
  have hpos : 0 < (good k (pairs k q) (blocks k q)).card := by omega
  exact (not_lt_of_ge b) (by positivity)
end Parts

theorem sharp_proof (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℕ, ∃ E H : Finset (Finset (Fin 3 × Fin q)), Uniform 2 E ∧ Uniform 3 H ∧
      0 < E.card ∧ 0 < H.card ∧ 3/2 - ε < ratio E H := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max (1 : ℝ) (3 / (2*ε)))
  obtain ⟨hq1,hq2⟩ := max_lt_iff.mp hq
  have hq' : 1 < q := by exact_mod_cast hq1
  obtain ⟨E,H,he,hh,hm,hp,eq⟩ := extremizers_proof 3 q (by decide) hq'
  refine ⟨q,E,H,he,hh,hm,hp,?_⟩
  have hn : 3 ≤ 3*q := by omega
  have r := congrArg (Nat.cast : ℕ → ℝ) eq
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hn,Nat.cast_ofNat] at r
  have qe : (0 : ℝ) < q := by positivity
  have val : ratio E H = 3/2 - 3/(2*q) := by
    unfold ratio
    field_simp
    linarith only [r]
  rw [val]
  have lt := (div_lt_iff₀ (by positivity : 0 < 2*ε)).mp hq2
  have ha : (3 : ℝ)/(2*q) < ε := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

end GoodSets
