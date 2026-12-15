module

public import BollobasScott.Thresholds

@[expose] public section

/-! Correlated two-colorings with one exceptional vertex. -/

namespace BollobasScott.Reserve
open Finset
variable {V : Type} [DecidableEq V]

def separated (H : Hypergraph V) (U : Finset V) : Prop :=
  ∀ e ∈ H, (e ∩ U).card ≤ 1

end BollobasScott.Reserve

/-! ## Negatively correlated cuts for a hub and a four-edge layer -/
namespace BollobasScott.Hub
open Finset
noncomputable section
variable {V : Type} [DecidableEq V]

/-- A finite random two-coloring. The outcomes need not be equiprobable. -/
structure Law (V : Type) where
  Ω : Type
  fin : Fintype Ω
  w : Ω → ℝ
  nn : ∀ o, 0 ≤ w o
  total : ∑ o, w o = 1
  color : Ω → V → Bool

attribute [local instance] Law.fin

def hit (c : V → Bool) (i : Bool) (e : Finset V) : ℝ :=
  if ∀ v ∈ e, c v = i then 1 else 0

def mass (P : Law V) (i : Bool) (e : Finset V) :=
  ∑ o, P.w o * hit (P.color o) i e

def Neg (P : Law V) :=
  ∀ i e f, Disjoint e f → mass P i (e ∪ f) ≤ mass P i e * mass P i f

omit [DecidableEq V] in
@[simp] theorem mass_empty (P : Law V) (i : Bool) : mass P i ∅ = 1 := by
  simp [mass,hit,P.total]

omit [DecidableEq V] in
theorem mass_nn (P : Law V) (i : Bool) (e : Finset V) : 0 ≤ mass P i e := by
  exact sum_nonneg fun o _ => mul_nonneg (P.nn o) (by unfold hit; split <;> norm_num)

omit [DecidableEq V] in
theorem mass_le (P : Law V) (i : Bool) (e : Finset V) : mass P i e ≤ 1 := by
  refine le_trans (sum_le_sum fun o _ => mul_le_of_le_one_right (P.nn o) ?_) P.total.le
  unfold hit; split <;> norm_num

theorem Neg.bound {P : Law V} (h : Neg P) (i : Bool) (e : Finset V) :
    mass P i e ≤ ∏ v ∈ e, mass P i {v} := by
  induction e using Finset.induction_on with
  | empty => simp
  | @insert v e hv ih =>
    rw [prod_insert hv,← singleton_union]
    exact (h _ _ _ (disjoint_singleton_left.mpr hv)).trans
      (mul_le_mul_of_nonneg_left ih (mass_nn _ _ _))

def prob (p : ℝ) (i : Bool) := if i then p else 1-p

variable [Fintype V]

def independent (x : V → ℝ) (hx : ∀ v, x v ∈ Set.Icc (0:ℝ) 1) : Law V where
  Ω := V → Bool
  fin := inferInstance
  w c := ∏ v, prob (x v) (c v)
  nn c := prod_nonneg fun v _ => by
    unfold prob; split
    · exact (hx v).1
    · exact sub_nonneg.mpr (hx v).2
  total := by
    rw [← Fintype.prod_sum (fun v i => prob (x v) i)]
    simp [prob]
  color := id

theorem independent_mass (x : V → ℝ) (hx : ∀ v, x v ∈ Set.Icc (0:ℝ) 1)
    (i : Bool) (e : Finset V) :
    mass (independent x hx) i e = ∏ v ∈ e, prob (x v) i := by
  let g (v : V) (j : Bool) := if v ∈ e then (if j = i then prob (x v) j else 0) else prob (x v) j
  have hg (v : V) : ∑ j, g v j = if v ∈ e then prob (x v) i else 1 := by
    by_cases hv : v ∈ e
    · simp [g,hv]
    · simp [g,hv,prob]
  calc
    _ = ∑ c : V → Bool, ∏ v, g v (c v) := by
      change (∑ c : V → Bool, (∏ v, prob (x v) (c v)) * hit c i e) = _
      refine sum_congr rfl fun c _ => ?_
      unfold hit
      split
      · next h =>
        rw [mul_one]
        refine prod_congr rfl fun v _ => ?_
        by_cases hv : v ∈ e
        · simp [g,hv,h v hv]
        · simp [g,hv]
      · next h =>
        push Not at h
        obtain ⟨v,hv,hne⟩ := h
        rw [mul_zero]
        exact (prod_eq_zero (mem_univ v) (by simp [g,hv,hne])).symm
    _ = ∏ v, ∑ j, g v j := (Fintype.prod_sum g).symm
    _ = _ := by simp only [hg, ← prod_filter, filter_mem_eq_inter, univ_inter]

end
end BollobasScott.Hub

namespace BollobasScott.Hub
open Finset
noncomputable section
attribute [local instance] Law.fin
variable {V : Type} [DecidableEq V] {x y : V} {p : ℝ}

def factor (x y : V) (p : ℝ) (i : Bool) (e : Finset V) : ℝ :=
  if x ∈ e then (if y ∈ e then (if i then 0 else 1-2*p) else prob p i)
  else if y ∈ e then prob p i else 1

theorem two_point (P : Law V) (hne : x ≠ y) (hp : 0 ≤ p) (hp' : 2*p ≤ 1) :
    ∃ Q : Law V, ∀ i e, mass Q i e = mass P i (e \ {x,y}) * factor x y p i e := by
  let w (j : Fin 3) : ℝ := if j = 0 then p else if j = 1 then p else 1-2*p
  let act (o : P.Ω) (j : Fin 3) (v : V) :=
    if v = x then decide (j = 0) else if v = y then decide (j = 1) else P.color o v
  have enum : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  have triple (f : Fin 3 → ℝ) : ∑ j, f j = f 0 + (f 1 + f 2) := by
    rw [enum,sum_insert (by decide),sum_insert (by decide),sum_singleton]
  have ht : ∑ j, w j = 1 := by
    norm_num [triple,w]; ring
  let Q : Law V := {
    Ω := P.Ω × Fin 3
    fin := inferInstance
    w := fun z => P.w z.1 * w z.2
    nn := fun z => mul_nonneg (P.nn z.1) (by unfold w; split_ifs <;> linarith)
    total := by rw [Fintype.sum_prod_type]; simp only [← mul_sum,ht,mul_one,P.total]
    color := fun z => act z.1 z.2 }
  refine ⟨Q,fun i e => ?_⟩
  let g (j : Fin 3) : ℝ := if (x ∈ e → decide (j=0) = i) ∧ (y ∈ e → decide (j=1) = i)
    then 1 else 0
  have hit_eq (o : P.Ω) (j : Fin 3) :
      hit (act o j) i e = hit (P.color o) i (e \ {x,y}) * g j := by
    have h : (∀ v ∈ e, act o j v = i) ↔
        (∀ v ∈ e \ {x,y}, P.color o v = i) ∧
          ((x ∈ e → decide (j=0) = i) ∧ (y ∈ e → decide (j=1) = i)) := by
      constructor
      · intro h
        refine ⟨?_,fun hx => by simpa [act] using h x hx,
          fun hy => by simpa [act,hne.symm] using h y hy⟩
        intro v hv
        simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hv
        simpa [act,hv.2.1,hv.2.2] using h v hv.1
      · rintro ⟨h,hx,hy⟩ v hv
        by_cases vx : v = x
        · subst v; simpa [act] using hx hv
        by_cases vy : v = y
        · subst v; simpa [act,hne.symm] using hy hv
        simpa [act,vx,vy] using h v (by simp [hv,vx,vy])
    unfold hit g
    rw [if_congr h rfl rfl,ite_and]
    split <;> simp
  have hf : ∑ j, w j * g j = factor x y p i e := by
    by_cases hx : x ∈ e <;> by_cases hy : y ∈ e <;> cases i <;>
      norm_num [triple,g,w,hx,hy,factor,prob] <;> ring
  change (∑ z : P.Ω × Fin 3, P.w z.1 * w z.2 * hit (act z.1 z.2) i e) = _
  rw [Fintype.sum_prod_type,← hf,mass,sum_mul_sum]
  refine sum_congr rfl fun o _ => sum_congr rfl fun j _ => ?_
  rw [hit_eq]; ring

theorem two_neg {P Q : Law V} (hP : Neg P) (hp : 0 ≤ p) (hp' : 2*p ≤ 1)
    (hQ : ∀ i e, mass Q i e = mass P i (e \ {x,y}) * factor x y p i e) : Neg Q := by
  intro i e f h
  have hf : factor x y p i (e ∪ f) ≤ factor x y p i e * factor x y p i f := by
    have aux : (if i then (0:ℝ) else 1-2*p) ≤ prob p i * prob p i := by
      cases i <;> simp [prob] <;> nlinarith [sq_nonneg p]
    have hx := fun a => disjoint_left.mp h (a : x ∈ e)
    have hy := fun a => disjoint_left.mp h (a : y ∈ e)
    by_cases xe : x ∈ e <;> by_cases ye : y ∈ e <;>
      by_cases xf : x ∈ f <;> by_cases yf : y ∈ f <;>
      first | exact (hx xe xf).elim | exact (hy ye yf).elim |
        (simp [factor,xe,ye,xf,yf] <;> exact aux)
  have hn : 0 ≤ factor x y p i (e ∪ f) := by unfold factor prob; split_ifs <;> linarith
  rw [hQ,hQ,hQ,union_sdiff_distrib,mul_mul_mul_comm (mass P i (e \ {x,y}))]
  exact mul_le_mul (hP _ _ _ (h.mono sdiff_subset sdiff_subset)) hf hn
    (mul_nonneg (mass_nn _ _ _) (mass_nn _ _ _))

end
end BollobasScott.Hub

namespace BollobasScott.Hub
open Finset
noncomputable section
attribute [local instance] Law.fin
variable {V : Type} [DecidableEq V]

def Packed (A U : Finset V) (M : Hypergraph V) :=
  ∀ p u : ℝ, 0 ≤ p → 2*p ≤ 1 → 0 ≤ u → u ≤ p →
    ∃ P : Law V, Neg P ∧
      (∀ i v, mass P i {v} = prob (if v ∈ U then u else p) i) ∧
      ∀ e ∈ M, ∃ x ∈ e ∩ A, ∃ y ∈ e ∩ A, x ≠ y ∧
        ∀ i, mass P i {x,y} = if i then 0 else 1-2*p

/-- Greedily choose two unused vertices of A in a previously unused edge of F.
Mark that edge and split the pair with probability 2p. -/
theorem packing [Fintype V] (F : Hypergraph V) (A : Finset V) :
    ∃ U ⊆ A, ∃ M ⊆ F, A.card = U.card + 2*M.card ∧
      Reserve.separated (F \ M) U ∧ Packed A U M := by
  induction F using Finset.strongInductionOn generalizing A with
  | _ F ih =>
    by_cases h : Reserve.separated F A
    · refine ⟨A,Subset.rfl,∅,empty_subset _,by simp,by simpa using h,?_⟩
      intro p u hp hp' hu hu'
      let z v := if v ∈ A then u else p
      have hz (v : V) : z v ∈ Set.Icc (0 : ℝ) 1 := by
        unfold z; split <;> constructor <;> linarith
      refine ⟨independent z hz, ?_,fun i v => by rw [independent_mass,prod_singleton],
        fun e he => (notMem_empty e he).elim⟩
      intro i e f hef
      rw [independent_mass,independent_mass,independent_mass,prod_union hef]
    unfold Reserve.separated at h
    push Not at h
    obtain ⟨e,he,hxy⟩ := h
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hxy
    obtain ⟨xe,xa⟩ := mem_inter.mp hx
    obtain ⟨ye,ya⟩ := mem_inter.mp hy
    have sub : ({x,y} : Finset V) ⊆ A := insert_subset xa (singleton_subset_iff.mpr ya)
    obtain ⟨U,hu,M,hm,hcard,hsep,hpack⟩ :=
      ih (F.erase e) (erase_ssubset he) (A \ {x,y})
    have hen : e ∉ M := fun hm' => notMem_erase _ _ (hm hm')
    refine ⟨U,hu.trans sdiff_subset,insert e M,insert_subset he (hm.trans (erase_subset _ _)),?_,?_,?_⟩
    · have h₂ := card_sdiff_add_card_eq_card sub
      rw [card_insert_of_notMem (by simpa using hne : x ∉ ({y} : Finset V)), card_singleton] at h₂
      rw [card_insert_of_notMem hen]
      omega
    · intro f hf
      obtain ⟨hf,hfn⟩ := mem_sdiff.mp hf
      simp only [mem_insert,not_or] at hfn
      exact hsep f (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hfn.1,hf⟩,hfn.2⟩)
    intro p u hp hp' hp₁ hp₂
    obtain ⟨P,hP,hmarg,hpair⟩ := hpack p u hp hp' hp₁ hp₂
    obtain ⟨Q,hQ⟩ := two_point P hne hp hp'
    refine ⟨Q,two_neg hP hp hp' hQ,?_,?_⟩
    · intro i v
      rw [hQ]
      by_cases hv : v ∈ ({x,y} : Finset V)
      · have hvu : v ∉ U := fun hv' => (mem_sdiff.mp (hu hv')).2 hv
        have hz : ({v} : Finset V) \ {x,y} = ∅ :=
          sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr hv)
        rw [hz,mass_empty,one_mul,ite_eq_right hvu]
        rcases mem_insert.mp hv with rfl | h
        · simp [factor,hne.symm]
        · rw [mem_singleton.mp h]; simp [factor,hne]
      · have hdiff : ({v} : Finset V) \ {x,y} = {v} := by ext; simp; grind
        rw [hdiff,hmarg]
        simp only [mem_insert,mem_singleton,not_or] at hv
        simp [factor,Ne.symm hv.1,Ne.symm hv.2]
    · intro f hf
      rcases mem_insert.mp hf with rfl | hf
      · refine ⟨x,mem_inter.mpr ⟨xe,xa⟩,y,mem_inter.mpr ⟨ye,ya⟩,hne,fun i => ?_⟩
        rw [hQ]
        simp [factor]
      obtain ⟨v,hv,w,hw,vw,hvw⟩ := hpair f hf
      obtain ⟨fv,hv⟩ := mem_inter.mp hv
      obtain ⟨fw,hw⟩ := mem_inter.mp hw
      obtain ⟨av,hv⟩ := mem_sdiff.mp hv
      obtain ⟨aw,hw⟩ := mem_sdiff.mp hw
      refine ⟨v,mem_inter.mpr ⟨fv,av⟩,w,mem_inter.mpr ⟨fw,aw⟩,vw,fun i => ?_⟩
      simp only [mem_insert,mem_singleton,not_or] at hv hw
      have hdiff : ({v,w} : Finset V) \ {x,y} = {v,w} := by ext; simp; grind
      rw [hQ,hdiff,hvw]
      simp [factor,Ne.symm hv.1,Ne.symm hv.2,Ne.symm hw.1,Ne.symm hw.2]

end
end BollobasScott.Hub

namespace BollobasScott.Hub
open Finset
noncomputable section

private theorem sign_four {p : ℝ} (hu : 2*p ≤ 1) :
    0 ≤ (1 + p^2*(1-p)^2)*(1-16*p^4) - (4*p-1-p^4)*(16*(1-p)^4-1) := by
  let x := 1-2*p
  have hx : 0 ≤ x := by unfold x; linarith
  have h₁ : 0 ≤ x^4*((x-1)^2 + 6) := by positivity
  have h₂ : 0 ≤ (x-1/5)^2*(x+2/5) := by positivity
  have h₃ : 0 ≤ (x-13/75)^2 := sq_nonneg _
  have hb : 0 ≤ x^6-2*x^5+7*x^4+28*x^3+48*x^2-20*x+2 := by linarith only [h₁,h₂,h₃]
  have hz := mul_nonneg hx hb
  unfold x at hz
  linarith only [hz]

/-- Choose a marginal for the large matching case by saturating the
opposite color. All inequalities are uniform in both layer sizes. -/
theorem marginal_four {a m z : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (hz : a ≤ 4*z) :
    ∃ p : ℝ, 0 ≤ p ∧ 2*p ≤ 1 ∧
      a*p + (m-z)*p^4 ≤ a/4 + m/16 ∧
      m*(1-p)^4-z*p^2*(1-p)^2 ≤ a/4 + m/16 := by
  by_cases h0 : a = 0
  · refine ⟨1/2,by norm_num,by norm_num,?_,?_⟩ <;> linarith
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
  let g (p : ℝ) := m*(1-p)^4-a/4*p^2*(1-p)^2
  have hc : Continuous g :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow _)).sub
      ((continuous_const.mul (continuous_id.pow _)).mul ((continuous_const.sub continuous_id).pow _))
  by_cases small : m ≤ a/4+m/16
  · refine ⟨0,le_rfl,by norm_num,?_,?_⟩ <;> linarith
  have gl : g (1/2) < a/4 + m/16 := by unfold g; linarith
  have gr : a/4 + m/16 ≤ g 0 := by unfold g; linarith
  obtain ⟨p,⟨hp,hp'⟩,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/2)
    hc.continuousOn (show a/4+m/16 ∈ Set.Icc (g (1/2)) (g 0) from ⟨gl.le,gr⟩)
  have hlt : p < 1/2 := lt_of_le_of_ne hp' (by rintro rfl; exact gl.ne he)
  have hup : 2*p ≤ 1 := by linarith
  unfold g at he
  refine ⟨p,hp,hup,?_,?_⟩
  · have hd : 0 < 16*(1-p)^4-1 := by
      have h := pow_lt_pow_left₀ (show (1:ℝ)/2 < 1-p by linarith) (by norm_num) (by decide : 4 ≠ 0)
      linarith
    have hb : a*p + (m-a/4)*p^4 ≤ a/4 + m/16 := by
      apply le_of_mul_le_mul_right _ hd
      linarith only [mul_nonneg ha (sign_four hup),
        congrArg (fun b : ℝ => b*(1-16*p^4)) he]
    linarith only [hb,mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ p^4)]
  · linarith only [he,mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ p^2*(1-p)^2)]

/-- When fewer than a/4 pairs are marked there are at least a/2 free leaves.
Move only their marginals. The unmarked edge costs then vary linearly. -/
theorem shift_four {a u t : ℝ} (ha : 0 ≤ a) (hu : a ≤ 2*u) (ht : 0 ≤ t) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1/2 ∧ a/4 = d*(u+t/8) := by
  by_cases h : a = 0
  · exact ⟨0,le_rfl,by norm_num,by simp [h]⟩
  have hpos : 0 < u+t/8 := by linarith [lt_of_le_of_ne ha (Ne.symm h)]
  refine ⟨a/4/(u+t/8),by positivity,(div_le_iff₀ hpos).mpr (by linarith),?_⟩
  exact (div_mul_cancel₀ _ hpos.ne').symm

end
end BollobasScott.Hub

namespace BollobasScott.Hub
open Finset
noncomputable section
attribute [local instance] Law.fin
variable {V : Type} [DecidableEq V] {F M : Hypergraph V} {A U : Finset V}

def mean (P : Law V) (i : Bool) (F : Hypergraph V) := ∑ e ∈ F, mass P i e
def price (A : Finset V) (F : Hypergraph V) : ℝ := A.card / 4 + F.card / 16
def Budget (A : Finset V) (F : Hypergraph V) :=
  ∃ P : Law V, Neg P ∧
    (∑ v ∈ A, mass P true {v}) + mean P true F ≤ price A F ∧
    mean P false F ≤ price A F

private theorem sum_marked (P : Law V) (i : Bool) (hm : M ⊆ F) :
    mean P i F = mean P i (F \ M) + mean P i M :=
  (sum_sdiff hm).symm

private theorem uniform_mass {P : Law V} (hP : Neg P) (i : Bool) {p : ℝ}
    (h : ∀ v, mass P i {v} = p) (e : Finset V) : mass P i e ≤ p^e.card := by
  apply (hP.bound i e).trans
  simp [h]

private theorem pair_bound {P : Law V} (hP : Neg P) (i : Bool) {e : Finset V} {x y : V}
    (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y) {p : ℝ} (h : ∀ v, mass P i {v} = p)
    (he : e.card = 4) :
    mass P i e ≤ mass P i {x,y} * p^2 := by
  have sub : ({x,y} : Finset V) ⊆ e := insert_subset hx (singleton_subset_iff.mpr hy)
  have hn : (e \ {x,y}).card = 2 := by
    rw [card_sdiff_of_subset sub,he,card_insert_of_notMem (by simpa using hxy : x ∉ ({y} : Finset V)),card_singleton]
  have h' := hP i {x,y} (e \ {x,y}) disjoint_sdiff_self_right
  rw [union_sdiff_of_subset sub] at h'
  have h'' := uniform_mass hP i h (e \ {x,y})
  rw [hn] at h''
  exact h'.trans (mul_le_mul_of_nonneg_left h'' (mass_nn _ _ _))

private theorem many_pairs (hf : ∀ e ∈ F, e.card = 4) (hm : M ⊆ F)
    (pack : Packed A U M) (many : A.card ≤ 4*M.card) : Budget A F := by
  obtain ⟨p,hp,hu,red,blue⟩ := marginal_four (Nat.cast_nonneg A.card) (Nat.cast_nonneg F.card)
    (by exact_mod_cast many : (A.card : ℝ) ≤ 4 * M.card)
  obtain ⟨P,hP,hs,hb⟩ := pack p p hp hu hp le_rfl
  have hsingle (i v) : mass P i {v} = prob p i := by simp [hs]
  have regular (i) : mean P i (F \ M) ≤ ((F.card : ℝ)-M.card)*(prob p i)^4 := by
    refine le_trans (b := ∑ _e ∈ F \ M, (prob p i)^4) (sum_le_sum fun e he => ?_) ?_
    · simpa only [hf e (mem_sdiff.mp he).1] using uniform_mass hP i (hsingle i) e
    · rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hm,Nat.cast_sub (card_le_card hm)]
  have marked (i : Bool) : mean P i M ≤ M.card * ((if i then 0 else 1-2*p) * (prob p i)^2) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro e he
    obtain ⟨x,hx,y,hy,hxy,hc⟩ := hb e he
    rw [← hc i]
    exact pair_bound hP i (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy (hsingle i) (hf e (hm he))
  have load : ∑ v ∈ A, mass P true {v} = A.card * p := by simp [hsingle,prob]
  refine ⟨P,hP,?_,?_⟩
  · rw [load, sum_marked P true hm,price]
    have h₁ := regular true
    have h₂ := marked true
    simp [prob] at h₁ h₂
    linarith only [h₁,h₂,red]
  · rw [sum_marked P false hm,price]
    have h₁ := regular false
    have h₂ := marked false
    simp [prob] at h₁ h₂
    linarith only [h₁,h₂,blue]

end
end BollobasScott.Hub

namespace BollobasScott.Hub
open Finset
noncomputable section
attribute [local instance] Law.fin
variable {V : Type} [DecidableEq V] {F M : Hypergraph V} {A U : Finset V}

private theorem few_pairs (hf : ∀ e ∈ F, e.card = 4) (hm : M ⊆ F)
    (pack : Packed A U M) (hu : U ⊆ A) (few : A.card ≤ 2*U.card)
    (sep : Reserve.separated (F \ M) U) : Budget A F := by
  let J := (F \ M).filter fun e => (e ∩ U).card = 1
  obtain ⟨d,hd,hd',heq⟩ := shift_four (Nat.cast_nonneg A.card)
    (by exact_mod_cast few : (A.card : ℝ) ≤ 2*U.card) (Nat.cast_nonneg J.card)
  obtain ⟨P,hP,hs,hb⟩ := pack (1/2) (1/2-d) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have marked (i : Bool) : mean P i M ≤ 0 := by
    apply sum_nonpos
    intro e he
    obtain ⟨x,hx,y,hy,_,hc⟩ := hb e he
    have sub : ({x,y} : Finset V) ⊆ e :=
      insert_subset (mem_inter.mp hx).1 (singleton_subset_iff.mpr (mem_inter.mp hy).1)
    have h' := hP i {x,y} (e \ {x,y}) disjoint_sdiff_self_right
    rw [union_sdiff_of_subset sub,hc] at h'
    norm_num at h'
    exact h'
  let shift (i : Bool) := if i then -d else d
  have reg (i : Bool) (e) (he : e ∈ F \ M) :
      mass P i e ≤ 1/16 + (if (e ∩ U).card = 1 then (1:ℝ) else 0) * (shift i / 8) := by
    refine (hP.bound i e).trans ?_
    have prod : (∏ v ∈ e, mass P i {v}) =
        (prob (1/2-d) i)^(e ∩ U).card * (prob (1/2) i)^(e \ U).card := by
      rw [← prod_inter_mul_prod_sdiff _ U]
      congr 1
      · rw [← prod_const]
        exact prod_congr rfl fun v hv => by rw [hs,ite_eq_left (mem_inter.mp hv).2]
      · rw [← prod_const]
        exact prod_congr rfl fun v hv => by rw [hs,ite_eq_right (mem_sdiff.mp hv).2]
    rw [prod]
    have := sep e he
    have hcard := card_sdiff_add_card_inter e U
    rw [hf e (mem_sdiff.mp he).1] at hcard
    rcases (show (e ∩ U).card = 0 ∨ (e ∩ U).card = 1 by omega) with h | h
    · rw [h,show (e \ U).card = 4 by omega]
      cases i <;> norm_num [prob]
    · rw [h,show (e \ U).card = 3 by omega]
      cases i <;> norm_num [prob,shift] <;> linarith
  have total (i : Bool) : mean P i F ≤ F.card/16 + J.card * (shift i/8) := by
    rw [sum_marked P i hm]
    refine (add_le_add (sum_le_sum (reg i)) (marked i)).trans ?_
    rw [add_zero,sum_add_distrib,← sum_mul,sum_boole,sum_const,nsmul_eq_mul]
    have hl : ((F \ M).card : ℝ) ≤ F.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
    change ((F \ M).card : ℝ)*(1/16) + (J.card : ℝ) * (shift i/8) ≤ _
    linarith
  have load : ∑ v ∈ A, mass P true {v} = A.card/2 - U.card*d := by
    have h (v) : mass P true {v} = 1/2 - (if v ∈ U then (1:ℝ) else 0)*d := by
      rw [hs]; by_cases hv : v ∈ U <;> simp [prob,hv]
    simp_rw [h]
    rw [sum_sub_distrib,← sum_mul,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hu,
      sum_const,nsmul_eq_mul]
    ring
  have h₁ := total true
  have h₂ := total false
  simp only [shift,ite_true,Bool.false_eq_true,ite_false] at h₁ h₂
  refine ⟨P,hP,?_,?_⟩
  · rw [load,price]
    linarith only [h₁,heq]
  · rw [price]
    linarith only [h₂,heq,mul_nonneg hd (Nat.cast_nonneg U.card : (0:ℝ) ≤ U.card)]

theorem budget_four [Fintype V] (A : Finset V) (hf : ∀ e ∈ F, e.card = 4) : Budget A F := by
  obtain ⟨U,hu,M,hm,hcard,sep,pack⟩ := packing F A
  by_cases h : A.card ≤ 4*M.card
  · exact many_pairs hf hm pack h
  · exact few_pairs hf hm pack hu (by omega) sep

end
end BollobasScott.Hub

namespace BollobasScott.Hub
open Finset
noncomputable section
attribute [local instance] Law.fin
variable {V : Type} [DecidableEq V] {F : Hypergraph V} {P : Law V}

def cost (H : Hypergraph V) (c : V → Bool) (i : Bool) := ∑ e ∈ H, hit c i e

private theorem hit_prod (c : V → Bool) (i : Bool) (e f : Finset V) :
    hit c i e * hit c i f = hit c i (e ∪ f) := by
  simp only [hit,forall_mem_union,ite_and]
  split <;> simp

theorem variance_bound (hP : Neg P) (i : Bool) {D : ℝ}
    (hd : 0 ≤ D) (hdeg : ∀ v, (Reserve.degree F v : ℝ) ≤ D)
    (hr : ∀ e ∈ F, e.card ≤ 4) :
    ∑ o, P.w o * (cost F (P.color o) i - mean P i F)^2 ≤ F.card * (4*D) := by
  have hμ : ∑ o, P.w o * cost F (P.color o) i = mean P i F := by
    simp only [cost,mul_sum]
    rw [sum_comm]
    rfl
  have hcov (e f : Finset V) : mass P i (e ∪ f) - mass P i e * mass P i f ≤
      ∑ v ∈ e, (if v ∈ f then (1:ℝ) else 0) := by
    have hn (v : V) (_ : v ∈ e) : 0 ≤ (if v ∈ f then (1:ℝ) else 0) := by split <;> simp
    by_cases h : Disjoint e f
    · exact (sub_nonpos.mpr (hP i e f h)).trans (sum_nonneg hn)
    obtain ⟨v,he,hf⟩ := not_disjoint_iff.mp h
    have hu := single_le_sum hn he
    rw [ite_eq_left hf] at hu
    exact (sub_le_self _ (mul_nonneg (mass_nn _ _ _) (mass_nn _ _ _))).trans
      ((mass_le _ _ _).trans hu)
  rw [Companion.Light.variance _ _ _ P.total hμ]
  calc
    _ = ∑ e ∈ F, ∑ f ∈ F, (mass P i (e ∪ f) - mass P i e * mass P i f) := by
      simp only [mean,cost,sq,sum_mul_sum,sum_sub_distrib,hit_prod]
      simp only [mul_sum]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [sum_comm]; rfl
    _ ≤ ∑ _e ∈ F, 4*D := by
      apply sum_le_sum
      intro e he
      refine (sum_le_sum fun f (_ : f ∈ F) => hcov e f).trans ?_
      rw [sum_comm]
      simp only [sum_boole]
      refine (sum_le_sum fun v (_ : v ∈ e) => hdeg v).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr e he) hd
    _ = _ := by rw [sum_const,nsmul_eq_mul]

omit [DecidableEq V] in
private theorem sample (P : Law V) (X Y : P.Ω → ℝ) {a b E : ℝ}
    (hx : ∑ o, P.w o * (X o)^2 ≤ a) (hy : ∑ o, P.w o * (Y o)^2 ≤ b)
    (he : 0 ≤ E) (hs : a+b ≤ E^2) :
    ∃ o, X o ≤ E ∧ Y o ≤ E := by
  have hne : (univ : Finset P.Ω).Nonempty := by
    by_contra h
    have ht := P.total
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨o,_,ho⟩ := exists_min_image univ (fun o => X o ^ 2 + Y o ^ 2) hne
  have ha : X o ^ 2 + Y o ^ 2 ≤ E^2 := calc
    _ = ∑ j, P.w j * (X o ^ 2 + Y o ^ 2) := by rw [← sum_mul,P.total,one_mul]
    _ ≤ ∑ j, P.w j * (X j ^ 2 + Y j ^ 2) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (ho j hj) (P.nn j)
    _ ≤ _ := by simp only [mul_add,sum_add_distrib]; exact (add_le_add hx hy).trans hs
  exact ⟨o,by nlinarith [sq_nonneg (Y o)],by nlinarith [sq_nonneg (X o)]⟩

def singles (A : Finset V) : Hypergraph V := A.image fun v => {v}

theorem singles_sum {R : Type} [AddCommMonoid R] (A : Finset V) (f : Finset V → R) :
    ∑ e ∈ singles A, f e = ∑ v ∈ A, f {v} := by
  unfold singles
  rw [sum_image (by intro x _ y _; simp)]

theorem singles_degree (A : Finset V) (v : V) : Reserve.degree (singles A) v ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  have h (s) (hs : s ∈ (singles A).filter fun e => v ∈ e) : s = {v} := by
    obtain ⟨hs,hv⟩ := mem_filter.mp hs
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    rw [mem_singleton.mp hv]
  exact (h _ he).trans (h _ hf).symm

/-- The analytic and probabilistic steps give a simultaneous cut with
additive error E whenever E ≥ 0, every degree in F is at most D ≥ 0 and
8 (|A|+|F|) (D+1) ≤ E². -/
theorem star_four [Fintype V] (A : Finset V) (hf : ∀ e ∈ F, e.card = 4)
    {D E : ℝ} (hd : 0 ≤ D) (hdeg : ∀ v, (Reserve.degree F v : ℝ) ≤ D)
    (he : 0 ≤ E) (hs : 8*(A.card + (F.card : ℝ))*(D+1) ≤ E^2) :
    ∃ S : Finset V, (A ∩ S).card + (internal F S : ℝ) ≤ price A F + E ∧
      (internal F Sᶜ : ℝ) ≤ price A F + E := by
  obtain ⟨P,hP,red,blue⟩ := budget_four A hf
  let G := singles A ∪ F
  have hdis : Disjoint (singles A) F := by
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨v,_,rfl⟩ := mem_image.mp he
    have := hf _ he'
    simp at this
  have sz : ∀ e ∈ G, e.card ≤ 4 := by
    intro e he
    rcases mem_union.mp he with h | h
    · obtain ⟨v,_,rfl⟩ := mem_image.mp h; simp
    · exact (hf e h).le
  have gd (v : V) : (Reserve.degree G v : ℝ) ≤ D+1 := by
    have h : Reserve.degree G v ≤ Reserve.degree (singles A) v + Reserve.degree F v := by
      unfold G Reserve.degree
      rw [filter_union]; exact card_union_le _ _
    exact (Nat.cast_le.mpr h).trans (by
      rw [Nat.cast_add,add_comm]
      exact add_le_add (hdeg v) (by exact_mod_cast singles_degree A v))
  have gcard : (G.card : ℝ) = A.card + (F.card : ℝ) := by
    unfold G
    rw [card_union_of_disjoint hdis,singles,card_image_of_injective _ (by intro x y; simp),Nat.cast_add]
  have hv := variance_bound hP true (by positivity) gd sz
  have hw := variance_bound hP false hd hdeg (fun e he => (hf e he).le)
  obtain ⟨o,ho,ho'⟩ := sample P _ _ hv hw he (by
    rw [gcard]
    nlinarith [mul_nonneg (Nat.cast_nonneg A.card : (0:ℝ) ≤ A.card) hd,
      Nat.cast_nonneg A.card (α := ℝ), Nat.cast_nonneg F.card (α := ℝ)])
  let S := univ.filter fun v => P.color o v = true
  have mr : mean P true G = (∑ v ∈ A, mass P true {v}) + mean P true F := by
    unfold G mean
    rw [sum_union hdis,singles_sum]
  have hb : cost F (P.color o) false = internal F Sᶜ := by
    rw [internal,← sum_boole]
    refine sum_congr rfl fun e _ => ?_
    have hiff : e ⊆ Sᶜ ↔ ∀ v ∈ e, P.color o v = false := by simp [S,Finset.subset_iff]
    unfold hit
    split_ifs <;> first | rfl | solve_by_elim [hiff.mp,hiff.mpr]
  have hr : cost G (P.color o) true = (A ∩ S).card + (internal F S : ℝ) := by
    unfold cost G
    rw [sum_union hdis,singles_sum,internal,← sum_boole]
    congr 1
    · rw [show A ∩ S = A.filter (fun v => P.color o v = true) by ext; simp [S],← sum_boole]
      simp [hit]
    · refine sum_congr rfl fun e _ => ?_
      have hiff : e ⊆ S ↔ ∀ v ∈ e, P.color o v = true := by simp [S,Finset.subset_iff]
      unfold hit
      split_ifs <;> first | rfl | solve_by_elim [hiff.mp,hiff.mpr]
  rw [mr,hr] at ho
  rw [hb] at ho'
  exact ⟨S,by linarith only [ho,red],by linarith only [ho',blue]⟩

end
end BollobasScott.Hub

namespace BollobasScott.Hub
open Finset

theorem star_four_epsilon {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (A : Finset V) (F : Hypergraph V), (∀ e ∈ F, e.card = 4) →
      M ≤ A.card + F.card →
      (∀ v, (Reserve.degree F v : ℝ) ≤ δ*(A.card + (F.card : ℝ))) →
      ∃ S : Finset V, (A ∩ S).card + (internal F S : ℝ) ≤
        price A F + ε*(A.card + (F.card : ℝ)) ∧
        (internal F Sᶜ : ℝ) ≤ price A F + ε*(A.card + (F.card : ℝ)) := by
  let δ := ε^2/16
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (1/δ)
  refine ⟨δ,hδ,M,?_⟩
  intro V _ _ A F hf hm hd
  let m := (A.card : ℝ) + F.card
  have hm' : (M : ℝ) ≤ m := by unfold m; exact_mod_cast hm
  have h : 1 ≤ m*δ := (div_le_iff₀ hδ).mp (hM.le.trans hm')
  refine star_four A hf (by positivity) hd (by positivity) ?_
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ m by unfold m; positivity)
  change 8*m*(δ*m+1) ≤ (ε*m)^2
  unfold δ at *
  linarith only [h']

end BollobasScott.Hub

namespace BollobasScott.Hub
open Finset
noncomputable section
attribute [local instance] Law.fin
variable {V : Type} [DecidableEq V] {A U : Finset V} {F G M : Hypergraph V}

/-- F contains ordinary edges and G contains traces of edges through the hub
with at least two other vertices. The hub pairs are indexed by A. -/
def mixedPrice (A : Finset V) (F G : Hypergraph V) : ℝ :=
  A.card/4 + target 2 F + target 2 G / 2

def MixedBudget (A : Finset V) (F G : Hypergraph V) :=
  ∃ P : Law V, Neg P ∧
    (∑ v ∈ A, mass P true {v}) + mean P true F + mean P true G ≤ mixedPrice A F G ∧
    mean P false F ≤ mixedPrice A F G

private def rate (x : ℝ) := 1-4*x+2*x^2

private theorem chain {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (d : ℕ) :
    x^(d+1) ≤ x^d := by
  rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hu

set_option maxHeartbeats 800000 in
private theorem shift_poly {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 3/10) (d : ℕ)
    (hd : 1 ≤ d ∧ d ≤ 4) (b : Bool) :
    let z := if b then 3*x else x
    ((1-z)/2)*((1-x)/2)^(d-1) + rate x * (((1+z)/2)*((1+x)/2)^(d-1)) ≤
      (1+rate x)*(1/(2:ℝ)^d) := by
  have c := chain hx (by linarith : x ≤ 1)
  have h₃ := c 2
  have h₄ := c 3
  have h₅ := c 4
  have h₆ := c 5
  have h' : x^6 ≤ (3/10)*x^5 := by linarith only [mul_le_mul_of_nonneg_right hu (pow_nonneg hx 5)]
  have h'' : x^5 ≤ (3/10)*x^4 := by linarith only [mul_le_mul_of_nonneg_right hu (pow_nonneg hx 4)]
  norm_num at h₃ h₄ h₅ h₆
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl|rfl|rfl|rfl <;>
    cases b <;> norm_num [rate] <;>
    linarith only [h₃,h₄,h₅,h₆,h',h'',pow_nonneg hx 6,pow_nonneg hx 2]

private theorem shift_mark {x : ℝ} (_hx : 0 ≤ x) (hu : x ≤ 3/10) {d : ℕ}
    (hd : d ≤ 4) :
    rate x * x ≤ (1+rate x)*(1/(2:ℝ)^d) := by
  have h : 0 ≤ 1+rate x := by unfold rate; nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
    (by positivity : 0 < (2:ℝ)^d) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd)) h)
  unfold rate
  linarith only [sq_nonneg (5*x-1),sq_nonneg x,
    mul_le_mul_of_nonneg_right hu (sq_nonneg x)]

private theorem shift_hub {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 3/10) {d : ℕ}
    (hd : 2 ≤ d ∧ d ≤ 3) :
    ((1-x)/2)^d ≤ (1+rate x)*(1/(2:ℝ)^d)/2 := by
  rw [div_pow, ← mul_one_div ( (1-x)^d )]
  have h := pow_le_pow_of_le_one (show 0 ≤ 1-x by linarith) (by linarith : 1-x ≤ 1) hd.1
  unfold rate
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1/(2:ℝ)^d)]

end
end BollobasScott.Hub

namespace BollobasScott.Hub
open Finset
noncomputable section
attribute [local instance] Law.fin
variable {V : Type} [DecidableEq V] {A U : Finset V} {F G M : Hypergraph V}

private def shifted (U : Finset V) (M : Hypergraph V) (x : ℝ) (e : Finset V) :=
  if e ∈ M then x else
    ((1 + (if (e ∩ U).card = 1 then 3*x else x))/2) * ((1+x)/2)^(e.card-1)

private theorem shift_edge (hm : M ⊆ F) (sep : Reserve.separated (F \ M) U)
    (hf : ∀ e ∈ F, 1 ≤ e.card ∧ e.card ≤ 4)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 3/10) {P : Law V} (hP : Neg P)
    (hs : ∀ i v, mass P i {v} = prob (if v ∈ U then (1-3*x)/2 else (1-x)/2) i)
    (hb : ∀ e ∈ M, ∃ v ∈ e ∩ A, ∃ w ∈ e ∩ A, v ≠ w ∧
      ∀ i, mass P i {v,w} = if i then 0 else 1-2*((1-x)/2))
    (e : Finset V) (he : e ∈ F) :
    mass P false e ≤ shifted U M x e ∧
    mass P true e + rate x * shifted U M x e ≤ (1+rate x)*(1/(2:ℝ)^e.card) := by
  by_cases h : e ∈ M
  · obtain ⟨v,hv,w,hw,_,hc⟩ := hb e h
    have sub : ({v,w} : Finset V) ⊆ e :=
      insert_subset (mem_inter.mp hv).1 (singleton_subset_iff.mpr (mem_inter.mp hw).1)
    have hh (i) : mass P i e ≤ mass P i {v,w} := by
      have h' := hP i {v,w} (e \ {v,w}) disjoint_sdiff_self_right
      rw [union_sdiff_of_subset sub] at h'
      exact h'.trans (mul_le_of_le_one_right (mass_nn _ _ _) (mass_le _ _ _))
    rw [shifted,ite_eq_left h]
    have h₁ := hh true
    have h₂ := hh false
    rw [hc] at h₁ h₂
    simp at h₁ h₂
    exact ⟨by linarith, by linarith only [h₁,shift_mark hx hu (hf _ (hm h)).2]⟩
  have reg (i : Bool) : mass P i e ≤
      (prob ((1-3*x)/2) i)^(e ∩ U).card * (prob ((1-x)/2) i)^(e \ U).card := by
    refine (hP.bound i e).trans (le_of_eq ?_)
    rw [← prod_inter_mul_prod_sdiff _ U]
    congr 1
    · rw [← prod_const]
      exact prod_congr rfl fun v hv => by rw [hs,ite_eq_left (mem_inter.mp hv).2]
    · rw [← prod_const]
      exact prod_congr rfl fun v hv => by rw [hs,ite_eq_right (mem_sdiff.mp hv).2]
  have h₁ := reg true
  have h₂ := reg false
  have hj := sep e (mem_sdiff.mpr ⟨he,h⟩)
  have hs' := card_sdiff_add_card_inter e U
  have hd := hf e he
  simp only [prob,ite_true,Bool.false_eq_true,ite_false,
    show 1-(1-3*x)/2 = (1+3*x)/2 by ring,show 1-(1-x)/2 = (1+x)/2 by ring] at h₁ h₂
  rw [shifted,ite_eq_right h]
  rcases (show (e ∩ U).card = 0 ∨ (e ∩ U).card = 1 by omega) with hz|hz
  · have poly := shift_poly hx hu e.card hd false
    simp only [Bool.false_eq_true,ite_false] at poly
    rw [hz,pow_zero,one_mul,show (e \ U).card = e.card-1+1 by omega,pow_succ'] at h₁ h₂
    rw [ite_eq_right (by omega : ¬(e ∩ U).card = 1)]
    exact ⟨h₂,by linarith only [h₁,poly]⟩
  have poly := shift_poly hx hu e.card hd true
  simp only [ite_true] at poly
  rw [hz,pow_one,show (e \ U).card = e.card-1 by omega] at h₁ h₂
  rw [ite_eq_left hz]
  exact ⟨h₂,by linarith only [h₁,poly]⟩

private theorem high_shift {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 3/10)
    (hg : ∀ e ∈ G, 2 ≤ e.card ∧ e.card ≤ 3) {P : Law V} (hP : Neg P)
    (hs : ∀ v, mass P true {v} ≤ (1-x)/2) :
    mean P true G ≤ (1+rate x)*target 2 G/2 := by
  unfold mean target
  rw [mul_sum,div_eq_mul_one_div, sum_mul]
  refine sum_le_sum fun e he => ?_
  refine (hP.bound true e).trans ?_
  have h : ∏ v ∈ e, mass P true {v} ≤ ((1-x)/2)^e.card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => mass_nn _ _ _) (fun v _ => hs v)
  push_cast
  exact h.trans ((shift_hub hx hu (hg e he)).trans_eq (by ring))

end
end BollobasScott.Hub

namespace BollobasScott.Hub
open Finset
noncomputable section
attribute [local instance] Law.fin
variable {V : Type} [DecidableEq V] {A U : Finset V} {F G M : Hypergraph V}

private theorem small_mixed (hf : ∀ e ∈ F, 1 ≤ e.card ∧ e.card ≤ 4)
    (hg : ∀ e ∈ G, 2 ≤ e.card ∧ e.card ≤ 3) (hm : M ⊆ F)
    (pack : Packed A U M) (hu : U ⊆ A) (few : A.card ≤ 2*U.card)
    (sep : Reserve.separated (F \ M) U) : MixedBudget A F G := by
  let g (x : ℝ) := ∑ e ∈ F, shifted U M x e
  let T := mixedPrice A F G
  have hc : Continuous g := by
    apply continuous_finsetSum
    intro e _
    unfold shifted
    split
    · exact continuous_id
    split <;> fun_prop
  have h₀ : g 0 ≤ T := by
    have hl : g 0 ≤ target 2 F := by
      apply sum_le_sum
      intro e he
      have hj := hf e he
      unfold shifted
      split
      · positivity
      rcases (show e.card = 1 ∨ e.card = 2 ∨ e.card = 3 ∨ e.card = 4 by omega) with h|h|h|h <;>
        norm_num [h]
    have hn : 0 ≤ target 2 G := sum_nonneg fun _ _ => by positivity
    unfold T mixedPrice
    linarith [Nat.cast_nonneg A.card (α := ℝ)]
  have ex : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 3/10 ∧ g x ≤ T ∧ rate x * (T-g x) ≤ 0 := by
    rcases le_total (g (3/10)) T with h | h
    · exact ⟨3/10,by norm_num,le_rfl,h,mul_nonpos_of_nonpos_of_nonneg
        (by norm_num [rate]) (sub_nonneg.mpr h)⟩
    obtain ⟨x,⟨hx,hx'⟩,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 3/10)
      hc.continuousOn (show T ∈ Set.Icc (g 0) (g (3/10)) from ⟨h₀,h⟩)
    exact ⟨x,hx,hx',he.le,by rw [he,sub_self,mul_zero]⟩
  obtain ⟨x,hx,hx',hle,hbal⟩ := ex
  obtain ⟨P,hP,hs,hb⟩ := pack ((1-x)/2) ((1-3*x)/2) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have both := shift_edge hm sep hf hx hx' hP hs hb
  have high := high_shift hx hx' hg hP (by
    intro v
    rw [hs]
    simp only [prob,ite_true]
    split_ifs <;> linarith)
  have pairs : ∑ v ∈ A, mass P true {v} ≤ (1+rate x)*(A.card/4) := by
    have h (v : V) : mass P true {v} = (1-x)/2 - (if v ∈ U then (1:ℝ) else 0)*x := by
      rw [hs]; by_cases hv : v ∈ U <;> simp [prob,hv]; ring
    simp_rw [h]
    rw [sum_sub_distrib,← sum_mul,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hu,
      sum_const,nsmul_eq_mul,rate]
    have hy : (A.card:ℝ) ≤ 2*U.card := by exact_mod_cast few
    linarith only [mul_le_mul_of_nonneg_right hy hx,
      mul_nonneg (Nat.cast_nonneg A.card (α := ℝ)) (sq_nonneg x)]
  have tot : mean P true F + rate x*g x ≤ (1+rate x)*target 2 F := by
    unfold mean g target
    rw [mul_sum,mul_sum,← sum_add_distrib]
    push_cast
    exact sum_le_sum fun e he => (both e he).2
  refine ⟨P,hP,?_,(sum_le_sum fun e he => (both e he).1).trans hle⟩
  unfold T mixedPrice at hbal
  unfold mixedPrice
  linarith only [tot,hbal,pairs,high]

end
end BollobasScott.Hub

namespace BollobasScott.Hub
open Finset
noncomputable section
attribute [local instance] Law.fin
variable {V : Type} {A U : Finset V} {F G M : Hypergraph V}

private def leftW (p : ℝ) := 16*(1-p)^4-1
private def rightW (p : ℝ) := 1-16*p^4
private def poly (F : Hypergraph V) (p : ℝ) := ∑ e ∈ F, p^e.card

set_option maxHeartbeats 800000 in
private theorem ordinary_poly {p : ℝ} (hp : 0 ≤ p) (hu : 2*p ≤ 1)
    (hf : ∀ e ∈ F, 1 ≤ e.card ∧ e.card ≤ 4) :
    leftW p * poly F p + rightW p * poly F (1-p) ≤
      (leftW p + rightW p) * target 2 F := by
  unfold poly target
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  let x := 1-2*p
  have hx : 0 ≤ x := by unfold x; linarith
  have hx' : x ≤ 1 := by unfold x; linarith
  have h := chain hx hx'
  have h₁ := h 3
  have h₂ := h 4
  norm_num at h₁ h₂
  have hd := hf e he
  unfold leftW rightW
  rw [show p = (1-x)/2 by unfold x; ring]
  rcases (show e.card = 1 ∨ e.card = 2 ∨ e.card = 3 ∨ e.card = 4 by omega) with h|h|h|h <;>
    norm_num [h] <;> linarith only [h₁,h₂,pow_nonneg hx 3,pow_nonneg hx 5,pow_nonneg hx 7]

private theorem high_poly {p : ℝ} (hp : 0 ≤ p) (hu : 2*p ≤ 1)
    (hg : ∀ e ∈ G, 2 ≤ e.card ∧ e.card ≤ 3) :
    leftW p * poly G p ≤ (leftW p + rightW p) * target 2 G / 2 := by
  have h : 0 ≤ leftW p := by
    unfold leftW
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (by linarith : 1/2 ≤ 1-p) 4]
  have hj : leftW p *(2*p)^2 * 2 ≤ leftW p + rightW p := by
    let x := 1-2*p
    have hx : 0 ≤ x := by unfold x; linarith
    have hx' : x ≤ 1 := by unfold x; linarith
    have h' := chain hx hx'
    have h₁ := h' 3
    have h₂ := h' 4
    have h₃ := h' 5
    norm_num at h₁ h₂ h₃
    unfold leftW rightW
    rw [show p = (1-x)/2 by unfold x; ring]
    linarith only [h₁,h₂,h₃,pow_nonneg hx 2,pow_nonneg hx 3]
  unfold poly target
  rw [mul_sum,mul_sum,div_eq_mul_one_div,sum_mul]
  refine sum_le_sum fun e he => ?_
  push_cast
  have hn := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (show 0 ≤ 2*p by positivity) hu (hg e he).1) h
  rw [mul_pow] at hn
  field_simp
  linarith only [hn,hj]

private theorem many_param (hf : ∀ e ∈ F, 1 ≤ e.card ∧ e.card ≤ 4)
    (hg : ∀ e ∈ G, 2 ≤ e.card ∧ e.card ≤ 3)
    {a : ℝ} (ha : 0 < a) :
    let T := a/4 + target 2 F + target 2 G/2
    ∃ p : ℝ, 0 ≤ p ∧ 2*p ≤ 1 ∧ a*p + poly F p - a/4*p^4 + poly G p ≤ T ∧
      poly F (1-p) - a/4*p^2*(1-p)^2 ≤ T := by
  intro T
  let g (p : ℝ) := poly F (1-p) - a/4*p^2*(1-p)^2
  have hc : Continuous g := by unfold g poly; fun_prop
  have hn : 0 ≤ target 2 G := sum_nonneg fun _ _ => by positivity
  have ht : 0 ≤ T := by
    have : 0 ≤ target 2 F := sum_nonneg fun _ _ => by positivity
    unfold T; positivity
  by_cases low : g 0 ≤ T
  · have hz (H : Hypergraph V) (hs : ∀ e ∈ H, 0 < e.card) : poly H 0 = 0 :=
      sum_eq_zero fun e he => zero_pow (hs e he).ne'
    refine ⟨0,le_rfl,by norm_num,?_,low⟩
    rw [hz F (fun e he => (hf e he).1),hz G (fun e he => by have := hg e he; omega)]
    linarith
  have hq : poly F (1/2) = target 2 F := by simp [poly,target,one_div]
  have hl : g (1/2) < T := by
    unfold g T
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num,hq]
    linarith
  obtain ⟨p,⟨hp,hu⟩,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/2)
    hc.continuousOn (show T ∈ Set.Icc (g (1/2)) (g 0) from ⟨hl.le,le_of_not_ge low⟩)
  have hu' : p < 1/2 := lt_of_le_of_ne hu (by rintro rfl; exact hl.ne he)
  have hw : 0 < leftW p := by
    unfold leftW
    linarith [pow_lt_pow_left₀ (show (1:ℝ)/2 < 1-p by linarith) (by norm_num) (by decide : 4 ≠ 0)]
  have hpu : 2*p ≤ 1 := by linarith
  refine ⟨p,hp,hpu,?_,he.le⟩
  have hsign : 0 ≤ (1+p^2*(1-p)^2)*rightW p - (4*p-1-p^4)*leftW p :=
    sign_four hpu
  have hbal := congrArg (fun b => rightW p*b) he
  dsimp only [g,T] at hbal
  unfold T
  apply le_of_mul_le_mul_left _ hw
  linarith only [ordinary_poly hp hpu hf,high_poly hp hpu hg,hbal,mul_nonneg ha.le hsign]

end
end BollobasScott.Hub

namespace BollobasScott.Hub
open Finset
noncomputable section
attribute [local instance] Law.fin
variable {V : Type} [DecidableEq V] {A U : Finset V} {F G M : Hypergraph V}

private theorem save_marked {P : Law V} (hP : Neg P) (i : Bool) {p : ℝ}
    (hp : 0 ≤ p) (hu : 2*p ≤ 1) (hs : ∀ v, mass P i {v} = prob p i)
    {e : Finset V} (he : e.card ≤ 4) {v w : V} (hv : v ∈ e) (hw : w ∈ e) (hne : v ≠ w)
    (h : mass P i {v,w} = if i then 0 else 1-2*p) :
    mass P i e + p^2 * (prob p i)^2 ≤ (prob p i)^e.card := by
  have sub : ({v,w} : Finset V) ⊆ e := insert_subset hv (singleton_subset_iff.mpr hw)
  have hj : ({v,w} : Finset V).card = 2 := by simp [hne]
  have hj' := card_le_card sub
  have h' := hP i {v,w} (e \ {v,w}) disjoint_sdiff_self_right
  rw [union_sdiff_of_subset sub,h] at h'
  let q := prob p i
  have hq : 0 ≤ q := by cases i <;> simp [q,prob] <;> linarith
  have hq' : q ≤ 1 := by cases i <;> simp [q,prob] <;> linarith
  have h₁ : mass P i (e \ {v,w}) ≤ q^(e.card-2) := by
    refine (hP.bound i _).trans ?_
    simp [hs,card_sdiff_of_subset sub,hj,q]
  have h₂ : (if i then 0 else 1-2*p) = q^2 - p^2 := by cases i <;> simp [q,prob]; ring
  have h₃ : 0 ≤ (if i then 0 else 1-2*p) := by split <;> linarith
  have h₄ := h'.trans (mul_le_mul_of_nonneg_left h₁ h₃)
  rw [h₂] at h₄
  have hl := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hq hq' (by omega : e.card-2 ≤ 2)) (sq_nonneg p)
  have heq : q^e.card = q^2 * q^(e.card-2) := by rw [← pow_add,show 2+(e.card-2) = e.card by omega]
  change mass P i e + p^2*q^2 ≤ q^e.card
  linarith only [heq,h₄,hl]

private theorem large_mixed (hf : ∀ e ∈ F, 1 ≤ e.card ∧ e.card ≤ 4)
    (hg : ∀ e ∈ G, 2 ≤ e.card ∧ e.card ≤ 3) (hm : M ⊆ F)
    (pack : Packed A U M) (many : A.card ≤ 4*M.card) (ha : 0 < A.card) :
    MixedBudget A F G := by
  obtain ⟨p,hp,hu,red,blue⟩ := many_param hf hg (Nat.cast_pos.mpr ha)
  obtain ⟨P,hP,hs,hb⟩ := pack p p hp hu hp le_rfl
  have hsingle (i v) : mass P i {v} = prob p i := by simp [hs]
  have lower (i : Bool) :
      mean P i F + A.card/4 * (p^2 * (prob p i)^2) ≤ poly F (prob p i) := by
    have aux (e : Finset V) (he : e ∈ F) :
        mass P i e + (if e ∈ M then (1:ℝ) else 0)*(p^2*(prob p i)^2) ≤ (prob p i)^e.card := by
      split
      next h =>
        obtain ⟨v,hv,w,hw,hne,hc⟩ := hb e h
        rw [one_mul]
        exact save_marked hP i hp hu (hsingle i) (hf e he).2 (mem_inter.mp hv).1
          (mem_inter.mp hw).1 hne (hc i)
      next =>
        rw [zero_mul,add_zero]
        exact (hP.bound i _).trans (by simp [hsingle])
    have hh := sum_le_sum aux
    rw [sum_add_distrib,← sum_mul,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hm] at hh
    have hl : (A.card:ℝ) ≤ 4*M.card := by exact_mod_cast many
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by linarith : (A.card:ℝ)/4 ≤ M.card) (by positivity))).trans hh
  have hg' : mean P true G ≤ poly G p := by
    exact sum_le_sum fun e _ => (hP.bound true e).trans (by simp [hsingle,prob])
  have h₁ := lower true
  have h₂ := lower false
  simp only [prob,ite_true,Bool.false_eq_true,ite_false] at h₁ h₂
  have hl : ∑ v ∈ A, mass P true {v} = A.card*p := by simp [hsingle,prob]
  refine ⟨P,hP,?_,?_⟩
  · rw [hl,mixedPrice]; linarith only [red,h₁,hg']
  · rw [mixedPrice]; linarith only [blue,h₂]

/-- Mixed rank four, with any number of ordinary layers, pairs through
the hub, and arbitrary triples and four-edges through the same hub. -/
theorem budget_mixed_four [Fintype V] (A : Finset V)
    (hf : ∀ e ∈ F, 1 ≤ e.card ∧ e.card ≤ 4)
    (hg : ∀ e ∈ G, 2 ≤ e.card ∧ e.card ≤ 3) : MixedBudget A F G := by
  obtain ⟨U,hu,M,hm,hcard,sep,pack⟩ := packing F A
  by_cases h : A.card ≤ 2*U.card
  · exact small_mixed hf hg hm pack hu h sep
  exact large_mixed hf hg hm pack (by omega) (by omega)

end
end BollobasScott.Hub

namespace BollobasScott.Hub
open Finset
noncomputable section
attribute [local instance] Law.fin
variable {V : Type} [DecidableEq V] {A U : Finset V} {F G M : Hypergraph V}

omit [DecidableEq V] in
private theorem combine_three (P : Law V) {X Y Z : P.Ω → ℝ} {a b c : ℝ}
    (hx : ∑ o, P.w o * (X o)^2 ≤ a) (hy : ∑ o, P.w o * (Y o)^2 ≤ b)
    (hz : ∑ o, P.w o * (Z o)^2 ≤ c) :
    ∑ o, P.w o * (X o + Y o + Z o)^2 ≤ 3*(a+b+c) := by
  calc
    _ ≤ ∑ o, 3*(P.w o * (X o)^2 + P.w o * (Y o)^2 + P.w o * (Z o)^2) := by
      refine sum_le_sum fun o _ => ?_
      have h : (X o + Y o + Z o)^2 ≤ 3*((X o)^2 + (Y o)^2 + (Z o)^2) := by
        linarith [sq_nonneg (X o - Y o),sq_nonneg (Y o - Z o),sq_nonneg (X o - Z o)]
      linarith only [mul_le_mul_of_nonneg_left h (P.nn o)]
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hx hy) hz) (by norm_num)

theorem star_mixed_four [Fintype V] (A : Finset V)
    (hf : ∀ e ∈ F, 1 ≤ e.card ∧ e.card ≤ 4)
    (hg : ∀ e ∈ G, 2 ≤ e.card ∧ e.card ≤ 3)
    {D E : ℝ} (hd : 0 ≤ D) (df : ∀ v, (Reserve.degree F v : ℝ) ≤ D)
    (dg : ∀ v, (Reserve.degree G v : ℝ) ≤ D) (he : 0 ≤ E)
    (hs : 16*((A.card:ℝ)+F.card+G.card)*(D+1) ≤ E^2) :
    ∃ S : Finset V,
      (A ∩ S).card + (internal F S : ℝ) + internal G S ≤ mixedPrice A F G + E ∧
      (internal F Sᶜ : ℝ) ≤ mixedPrice A F G + E := by
  obtain ⟨P,hP,red,blue⟩ := budget_mixed_four A hf hg
  have hv := variance_bound hP true (D := 1) zero_le_one
    (F := singles A) (fun v => by exact_mod_cast singles_degree A v)
    (by intro e he; obtain ⟨v,_,rfl⟩ := mem_image.mp he; simp)
  rw [show (singles A).card = A.card by
    unfold singles; rw [card_image_of_injective _ (by intro v w; simp)]] at hv
  have hr := combine_three P hv (variance_bound hP true hd df (fun e he => (hf e he).2))
    (variance_bound hP true hd dg (fun e he => by have := hg e he; omega))
  have hw := variance_bound hP false hd df (fun e he => (hf e he).2)
  obtain ⟨o,ho,ho'⟩ := sample P _ _ hr hw he (by
    linarith only [hs,mul_nonneg (Nat.cast_nonneg A.card (α := ℝ)) hd,
      mul_nonneg (Nat.cast_nonneg G.card (α := ℝ)) hd,
      Nat.cast_nonneg A.card (α := ℝ),Nat.cast_nonneg F.card (α := ℝ),Nat.cast_nonneg G.card (α := ℝ)])
  let S := univ.filter fun v => P.color o v = true
  have mr : mean P true (singles A) = ∑ v ∈ A, mass P true {v} :=
    singles_sum A _
  have ha : cost (singles A) (P.color o) true = (A ∩ S).card := by
    rw [cost,singles_sum,show A ∩ S = A.filter (fun v => P.color o v = true) by ext; simp [S],← sum_boole]
    simp [hit]
  have hb : cost F (P.color o) false = internal F Sᶜ := by
    rw [internal,← sum_boole]
    refine sum_congr rfl fun e _ => ?_
    have hiff : e ⊆ Sᶜ ↔ ∀ v ∈ e, P.color o v = false := by simp [S,Finset.subset_iff]
    unfold hit
    split_ifs <;> first | rfl | solve_by_elim [hiff.mp,hiff.mpr]
  have hr' (H : Hypergraph V) : cost H (P.color o) true = internal H S := by
    rw [internal,← sum_boole]
    refine sum_congr rfl fun e _ => ?_
    have hiff : e ⊆ S ↔ ∀ v ∈ e, P.color o v = true := by simp [S,Finset.subset_iff]
    unfold hit
    split_ifs <;> first | rfl | solve_by_elim [hiff.mp,hiff.mpr]
  rw [ha,mr,hr',hr'] at ho
  rw [hb] at ho'
  exact ⟨S,by linarith only [ho,red],by linarith only [ho',blue]⟩

end
end BollobasScott.Hub

namespace BollobasScott.Hub
open Finset
noncomputable section
attribute [local instance] Law.fin
variable {V : Type} [DecidableEq V] {A U : Finset V} {F G M : Hypergraph V}

private theorem decompose [Fintype V] (H : Hypergraph V) (v : V)
    (hr : ∀ e ∈ H, 1 ≤ e.card ∧ e.card ≤ 4) :
    ∃ (A : Finset V) (F G : Hypergraph V) (z : ℝ),
      v ∉ A ∧ (∀ e ∈ F, v ∉ e) ∧ (∀ e ∈ G, v ∉ e) ∧
      (∀ e ∈ F, 1 ≤ e.card ∧ e.card ≤ 4) ∧ (∀ e ∈ G, 2 ≤ e.card ∧ e.card ≤ 3) ∧
      z ∈ Set.Icc (0:ℝ) 1 ∧
      ∀ f : Finset V → ℝ, ∑ e ∈ H, f e = (∑ e ∈ F, f e) +
        (∑ u ∈ A, f {v,u}) + (∑ e ∈ G, f (insert v e)) + z*f {v} := by
  let B := H.filter (v ∈ ·)
  let J := B.image fun e => e.erase v
  let K := J.erase ∅
  let A := univ.filter fun u => {u} ∈ K
  let F := H.filter (v ∉ ·)
  let G := K.filter fun e => e.card ≠ 1
  have hk (e) (he : e ∈ K) : v ∉ e ∧ 0 < e.card ∧ e.card ≤ 3 := by
    obtain ⟨hne,h⟩ := mem_erase.mp he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    have hb' := mem_filter.mp hb
    have := hr _ hb'.1
    exact ⟨notMem_erase _ _,card_pos.mpr (nonempty_iff_ne_empty.mpr hne),
      by rw [card_erase_of_mem hb'.2]; omega⟩
  have heq : K.filter (fun e => e.card = 1) = singles A := by
    ext e
    constructor
    · intro he
      obtain ⟨h,h'⟩ := mem_filter.mp he
      obtain ⟨u,rfl⟩ := card_eq_one.mp h'
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    intro he
    obtain ⟨u,h,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp h).2,card_singleton _⟩
  let z : ℝ := if ∅ ∈ J then 1 else 0
  refine ⟨A,F,G,z,fun h => (hk {v} (mem_filter.mp h).2).1 (mem_singleton_self _),
    fun _ he => (mem_filter.mp he).2,fun e he => (hk e (mem_filter.mp he).1).1,
    fun e he => hr e (mem_filter.mp he).1,?_,by unfold z; split <;> simp,?_⟩
  · intro e he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    have := hk e h
    omega
  intro f
  let g (e : Finset V) := f (insert v e)
  have h₁ : (∑ e ∈ J, g e) = ∑ e ∈ B, f e := by
    unfold J
    rw [sum_image (by
      intro e he b hb h
      simpa [insert_erase (mem_filter.mp he).2,insert_erase (mem_filter.mp hb).2] using
        congrArg (insert v) h)]
    exact sum_congr rfl fun e he => by simp only [g,insert_erase (mem_filter.mp he).2]
  have h₂ : (∑ e ∈ K, g e) + z*f {v} = ∑ e ∈ J, g e := by
    unfold K z
    split
    next h => simpa [g] using sum_erase_add J g h
    next h => simp [erase_eq_of_notMem h]
  have h₃ := sum_filter_add_sum_filter_not K (fun e => e.card = 1) g
  rw [heq,singles_sum] at h₃
  have h₄ : ∑ e ∈ B, f e + ∑ e ∈ F, f e = ∑ e ∈ H, f e :=
    sum_filter_add_sum_filter_not H (v ∈ ·) f
  change _ = (∑ e ∈ F, f e) + (∑ u ∈ A, g {u}) + (∑ e ∈ G, g e) + z*f {v}
  change (∑ u ∈ A, g {u}) + (∑ e ∈ G, g e) = _ at h₃
  linarith only [h₁,h₂,h₃,h₄]

end
end BollobasScott.Hub

namespace BollobasScott.Hub
open Finset
noncomputable section
attribute [local instance] Law.fin
variable {V : Type} [DecidableEq V] {A U : Finset V} {F G M : Hypergraph V}

set_option maxHeartbeats 700000 in
/-- A finite estimate with no restriction on the degree of one vertex.
The additive unit covers a possible singleton edge at the hub. -/
theorem one_exception [Fintype V] (H : Hypergraph V) (v : V)
    (hr : ∀ e ∈ H, 1 ≤ e.card ∧ e.card ≤ 4)
    {D E : ℝ} (hd : 0 ≤ D) (hdeg : ∀ w, w ≠ v → (Reserve.degree H w : ℝ) ≤ D)
    (he : 0 ≤ E) (hs : 16*H.card*(D+1) ≤ E^2) : Feasible 2 H (E+1) := by
  obtain ⟨A,F,G,z,ha,nf,ng,hf,hg,hz,eq⟩ := decompose H v hr
  have hc := eq (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc
  have hdeg' (w) : (Reserve.degree F w : ℝ) ≤ D ∧ (Reserve.degree G w : ℝ) ≤ D := by
    by_cases h : w = v
    · subst w
      simp only [Reserve.degree,filter_eq_empty_iff.mpr nf,filter_eq_empty_iff.mpr ng,
        card_empty,Nat.cast_zero,and_self]
      exact hd
    have e := eq (fun s => if w ∈ s then 1 else 0)
    simp only [mem_insert,h,false_or,mem_singleton,ite_false,mul_zero,add_zero,sum_boole] at e
    have hh := hdeg w h
    unfold Reserve.degree at *
    rw [e] at hh
    constructor <;> linarith [Nat.cast_nonneg ((F.filter (w ∈ ·)).card) (α := ℝ),
      Nat.cast_nonneg ((G.filter (w ∈ ·)).card) (α := ℝ),
      Nat.cast_nonneg ((A.filter (fun u => w = u)).card) (α := ℝ)]
  obtain ⟨S,red,blue⟩ := star_mixed_four A hf hg hd (fun w => (hdeg' w).1)
    (fun w => (hdeg' w).2) he (by
      linarith only [hs,mul_nonneg hz.1 (show 0 ≤ D+1 by positivity),
        congrArg (fun x => x*(D+1)) hc])
  have hprice : target 2 H = mixedPrice A F G + z/2 := by
    unfold mixedPrice target
    rw [eq]
    have pa : (∑ u ∈ A, 1 / ((↑(2:ℕ):ℝ)^({v,u} : Finset V).card)) = (A.card:ℝ)/4 := by
      refine (sum_congr rfl (g := fun _ => (1:ℝ)/4) ?_).trans ?_
      · intro u hu
        have h : v ≠ u := by rintro rfl; contradiction
        norm_num [h]
      rw [sum_const,nsmul_eq_mul]; ring
    have pg : (∑ e ∈ G, 1 / ((↑(2:ℕ):ℝ)^(insert v e).card)) =
        (∑ e ∈ G, 1 / ((↑(2:ℕ):ℝ)^e.card))/2 := by
      rw [div_eq_mul_one_div,sum_mul]
      refine sum_congr rfl fun e h => ?_
      rw [card_insert_of_notMem (ng e h),pow_succ]
      push_cast; ring
    rw [pa,pg,card_singleton,pow_one]
    push_cast; ring
  let R := insert v S
  have hs' (e : Finset V) (h : v ∉ e) : e ⊆ R ↔ e ⊆ S := by
    unfold R
    rw [subset_insert_iff,erase_eq_of_notMem h]
  have hr' : (internal H R : ℝ) = (internal F S : ℝ) + (A ∩ S).card + internal G S + z := by
    rw [internal,← sum_boole,eq]
    congr 1
    · congr 1
      · congr 1
        · rw [internal,← sum_boole]
          exact sum_congr rfl fun e h => if_congr (hs' _ (nf e h)) rfl rfl
        rw [show A ∩ S = A.filter (· ∈ S) by ext; simp,← sum_boole]
        refine sum_congr rfl fun u hu => ?_
        have hn : v ≠ u := by rintro rfl; contradiction
        refine if_congr ?_ rfl rfl
        rw [insert_subset_iff,hs' {u} (by simp [hn])]
        simp [R]
      rw [internal,← sum_boole]
      refine sum_congr rfl fun e h => ?_
      refine if_congr ?_ rfl rfl
      rw [insert_subset_iff,hs' _ (ng e h)]
      simp [R]
    simp [R]
  have hb : (internal H Rᶜ : ℝ) ≤ internal F Sᶜ := by
    rw [internal,← sum_boole,eq,internal,← sum_boole]
    have hn : v ∉ Rᶜ := by simp [R]
    simp only [insert_subset_iff,singleton_subset_iff,hn,false_and,ite_false,sum_const_zero,
      mul_zero,add_zero]
    refine sum_le_sum fun e _ => ?_
    split
    next h =>
      rw [ite_eq_left (h.trans (compl_le_compl (subset_insert v S)))]
    next => split <;> norm_num
  refine ⟨fun w => if w ∈ R then 0 else 1,fun i => ?_⟩
  rw [hprice]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [show univ.filter (fun w => (if w ∈ R then 0 else 1 : Fin 2) = 0) = R by ext; simp]
    linarith only [hr',red,hz.2]
  rw [show univ.filter (fun w => (if w ∈ R then 0 else 1 : Fin 2) = 1) = Rᶜ by ext; simp]
  linarith only [hb,blue,hz.1]

end
end BollobasScott.Hub

namespace BollobasScott.Hub
open Finset
noncomputable section
attribute [local instance] Law.fin
variable {V : Type} [DecidableEq V] {A U : Finset V} {F G M : Hypergraph V}

theorem one_heavy_four_epsilon {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∀ (X : Type) [Fintype X] [DecidableEq X]
      (H : Hypergraph X) (v : X), M ≤ H.card →
      (∀ e ∈ H, 1 ≤ e.card ∧ e.card ≤ 4) →
      (∀ w, w ≠ v → (Reserve.degree H w : ℝ) ≤ δ*H.card) →
      Feasible 2 H (ε*H.card) := by
  let δ := (ε/2)^2/32
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (max (1/δ) (1/(ε/2)))
  refine ⟨δ,hδ,M,?_⟩
  intro X _ _ H v hm hs hd
  have h := hM.le.trans (Nat.cast_le.mpr hm)
  have h₁ := (div_le_iff₀ hδ).mp ((le_max_left _ _).trans h)
  have h₂ := (div_le_iff₀ (by positivity : 0 < ε/2)).mp ((le_max_right _ _).trans h)
  obtain ⟨c,hc⟩ := one_exception H v hs (by positivity) hd
    (show 0 ≤ ε/2*H.card by positivity) (by
      have h' := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg H.card (α := ℝ))
      unfold δ at *
      linarith only [h'])
  exact ⟨c,fun i => by linarith only [hc i,h₂]⟩

end
end BollobasScott.Hub
