module
public import Inducibility.Cutoff
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
@[expose] public section
noncomputable section
namespace Inducibility.Symm
open Finset
open scoped Classical
variable {α : Type} [Fintype α] (M : Model α) {n : ℕ} (a b : α)

def sign (i : α) : ℝ := (if i = a then 1 else 0) - (if i = b then 1 else 0)
def path (u : α → ℝ) (s : ℝ) (i : α) := u i + s * sign a b i

def avg (u : α → ℝ) (f : (Fin n → α) → ℝ) :=
  ∑ x, (∏ i, u (x i)) * f x

def Sym (f : (Fin n → α) → ℝ) := ∀ x (e : Equiv.Perm (Fin n)), f (x ∘ e) = f x

def D (f : (Fin (n+1) → α) → ℝ) (x : Fin n → α) :=
  f (Fin.cons a x) - f (Fin.cons b x)

omit [Fintype α] in
lemma sym_D {f : (Fin (n+1) → α) → ℝ} (h : Sym f) : Sym (D a b f) := by
  intro x e
  let E : Equiv.Perm (Fin (n+1)) := {
    toFun := Fin.cases 0 fun i => (e i).succ
    invFun := Fin.cases 0 fun i => (e.symm i).succ
    left_inv := by intro i; cases i using Fin.cases <;> simp
    right_inv := by intro i; cases i using Fin.cases <;> simp }
  have H (v : α) : f (Fin.cons v (x ∘ e)) = f (Fin.cons v x) := by
    refine Eq.trans ?_ (h _ E)
    congr 1
    ext i
    cases i using Fin.cases <;> simp [E]
  simp [D,H]

variable (u : α → ℝ)
def slice (f : (Fin (n+1) → α) → ℝ) (i : Fin (n+1)) :=
  ∑ x, ((∏ j ∈ univ.erase i, u (x j)) * sign a b (x i)) * f x

lemma slice_eq {f : (Fin (n+1) → α) → ℝ} (h : Sym f) (i : Fin (n+1)) :
    slice a b u f i = avg u (D a b f) := by
  trans slice a b u f (0 : Fin (n+1))
  · let e := Equiv.swap i 0
    apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl α))
    intro x
    change _ = ((∏ j ∈ univ.erase 0, u (x (e.symm j))) * sign a b (x (e.symm 0))) *
      f (x ∘ e.symm)
    rw [h, show e.symm 0 = i by simp [e]]
    congr 2
    apply prod_equiv e
    · intro j
      simp only [mem_erase, mem_univ, and_true]
      rw [Ne, Ne, ← e.eq_symm_apply, show e.symm 0 = i by simp [e]]
    · intro j _
      simp
  · rw [slice, ← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.univ_succ n,
      erase_cons, prod_map, Function.Embedding.coeFn_mk, Fin.cons_succ]
    rw [sum_comm]
    simp [sign, avg, D, mul_sub, sub_mul, sum_sub_distrib, ite_mul]

lemma derivative {f : (Fin (n+1) → α) → ℝ} (h : Sym f) (s : ℝ) :
    HasDerivAt (fun r => avg (path a b u r) f)
      (((n+1:ℕ):ℝ) * avg (path a b u s) (D a b f)) s := by
  have hd (i : α) : HasDerivAt (fun r => path a b u r i) (sign a b i) s := by
    simpa [path] using (((hasDerivAt_id' s).mul_const (sign a b i)).const_add (u i))
  have H := HasDerivAt.fun_sum (u := (univ : Finset (Fin (n+1) → α))) fun x _ =>
    (HasDerivAt.fun_finsetProd (u := univ) fun j _ => hd (x j)).mul_const (f x)
  convert H using 1
  · rfl
  simp only [smul_eq_mul, sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin (n+1) → α)))]
  change _ = ∑ i, slice a b (path a b u s) f i
  simp only [slice_eq a b _ h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]


def diff : {t : ℕ} → ((Fin t → α) → ℝ) → (Fin (t-1) → α) → ℝ
 | 0, _ => fun _ => 0
 | t+1, f => fun x => ((t+1:ℕ):ℝ) * D a b f x

omit [Fintype α] in
lemma sym_diff {f : (Fin n → α) → ℝ} (h : Sym f) : Sym (diff a b f) := by
  intro x e
  cases n with
  | zero => rfl
  | succ n => exact congrArg (((n+1:ℕ):ℝ) * ·) (sym_D a b h x e)

lemma differentiate {f : (Fin n → α) → ℝ} (h : Sym f) (s : ℝ) :
    HasDerivAt (fun r => avg (path a b u r) f)
      (avg (path a b u s) (diff a b f)) s := by
  cases n with
  | zero => simp [avg,diff, hasDerivAt_const]
  | succ n =>
    convert derivative a b u h s using 1
    simp only [avg,diff,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def score (μ : ℝ) (l : ℕ) := (Z l).2 + μ * (Z l).1
def obj (μ : ℝ) (t : ℕ) (x : Fin t → α) := score μ (M.pairs x).card

lemma sym_obj (μ : ℝ) (t : ℕ) : Sym (obj M μ t) := by
  intro x e
  simp only [obj,M.pairs_perm]

lemma hits_cons (v w : α) (x : Fin n → α) :
    (M.hits v (Fin.cons w x : Fin (n+1) → α)).card =
      (M.hits v x).card + if M.rel v w then 1 else 0 := by
  simp only [Model.hits, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_comm]

lemma score_succ (μ : ℝ) (l : ℕ) : score μ (l+1) = if l = 0 then 1 else 0 := by
  cases l <;> simp [score,Z]

lemma D2 (μ : ℝ) (x : Fin n → α) :
    D a b (D a b (obj M μ (n+2))) x =
      let k := (M.pairs x).card
      let i := (M.hits a x).card
      let j := (M.hits b x).card
      let e := if M.rel a b then 1 else 0
      score μ (k+i+i+1) - score μ (k+i+j+e) -
      (score μ (k+j+i+e) - score μ (k+j+j+1)) := by
  have h : M.rel b a ↔ M.rel a b := ⟨M.symm,M.symm⟩
  simp only [D,obj,M.pairs_cons,hits_cons,M.refl,ite_true,h,← add_assoc]

lemma D2_pos (μ : ℝ) (hab : M.rel a b) (x : Fin n → α) :
    0 ≤ D a b (D a b (obj M μ (n+2))) x := by
  rw [D2]
  simp only [hab,ite_true,score_succ,Nat.add_eq_zero_iff]
  split_ifs <;> first | linarith | tauto

lemma D3_zero (μ : ℝ) (hab : ¬ M.rel a b) (x : Fin n → α) :
    D a b (D a b (D a b (obj M μ (n+3)))) x = 0 := by
  have h : ¬ M.rel b a := fun h => hab (M.symm h)
  rw [D,D2,D2]
  simp only [M.pairs_cons,hits_cons,M.refl,hab,h,ite_true,ite_false,add_zero]
  generalize (M.pairs x).card = k
  generalize (M.hits a x).card = i
  generalize (M.hits b x).card = j
  simp only [Nat.add_right_comm _ 1, ← add_assoc, score_succ, Nat.add_eq_zero_iff]
  simp [and_comm,and_assoc,and_left_comm]


lemma second_nonneg (μ : ℝ) (t : ℕ) (h : M.rel a b) (hu : ∀ i, 0 ≤ u i) :
    0 ≤ avg u (diff a b (diff a b (obj M μ t))) := by
  rcases t with _|_|t
  · simp [avg,diff]
  · simp [avg,diff]
  refine sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => hu _) ?_
  change 0 ≤ ((((t+1:ℕ):ℝ) * ((((t+2:ℕ):ℝ) * D a b (obj M μ (t+2)) (Fin.cons a x)) -
     (((t+2:ℕ):ℝ) * D a b (obj M μ (t+2)) (Fin.cons b x)))))
  rw [← mul_sub]
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (D2_pos M a b μ h x))

lemma third_zero (μ : ℝ) (t : ℕ) (h : ¬ M.rel a b) :
    avg u (diff a b (diff a b (diff a b (obj M μ t)))) = 0 := by
  rcases t with _|_|_|t
  · simp [avg,diff]
  · simp [avg,diff]
  · simp [avg,diff]
  refine sum_eq_zero fun x _ => mul_eq_zero_of_right _ ?_

  let G := D a b (obj M μ (t+3))
  let H := fun y => ((t+3:ℕ):ℝ) * G y
  change (((t+1:ℕ):ℝ) * (((t+2:ℕ):ℝ) * D a b H (Fin.cons a x) -
    ((t+2:ℕ):ℝ) * D a b H (Fin.cons b x))) = 0
  simp only [D,H,← mul_sub]
  exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (mul_eq_zero_of_right _
    (D3_zero M a b μ h x)))

lemma neg_point {f g h : ℝ → ℝ} {z : ℝ} (hz : 0 < z)
    (df : ∀ x, HasDerivAt f (g x) x) (dg : ∀ x, HasDerivAt g (h x) x)
    (hm : IsLocalMax f 0) (he : f z < f 0) :
    ∃ x ∈ Set.Icc 0 z, h x < 0 := by
  by_contra! H
  have mono : MonotoneOn g (Set.Icc 0 z) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun x _ => (dg x).continuousAt.continuousWithinAt)
      (fun x _ => (dg x).hasDerivWithinAt)
      (fun x hx => H x (interior_subset hx))
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope f g hz
    (fun x _ => (df x).continuousAt.continuousWithinAt) (fun x _ => df x)
  have hp := mono (Set.left_mem_Icc.mpr hz.le) (Set.Ioo_subset_Icc_self hc) hc.1.le
  rw [hm.hasDerivAt_eq_zero (df 0),hc'] at hp
  exact (not_lt.mpr hp) (div_neg_of_neg_of_pos (sub_neg.mpr he) (sub_pos.mpr hz))

lemma unique_peak {f g h : ℝ → ℝ} {y x : ℝ}
    (df : ∀ z, HasDerivAt f (g z) z) (dg : ∀ z, HasDerivAt g (h z) z)
    (dh : ∀ z, HasDerivAt h 0 z) (hx : h x < 0)
    (hm : IsLocalMax f 0) (hy : IsLocalMax f y) : y = 0 := by
  have mono := monotone_of_hasDerivAt_nonneg (f' := fun _ => 0) dh (fun _ => le_rfl)
  have anti := antitone_of_hasDerivAt_nonpos (f' := fun _ => 0) dh (fun _ => le_rfl)
  have hneg (z : ℝ) : h z < 0 := by
    rcases le_total x z with H|H
    · exact (anti H).trans_lt hx
    · exact (mono H).trans_lt hx
  exact (strictAnti_of_hasDerivAt_neg dg hneg).injective
    ((hy.hasDerivAt_eq_zero (df y)).trans (hm.hasDerivAt_eq_zero (df 0)).symm)

open Cutoff
def supp (v : α → ℝ) := univ.filter fun i => 0 < v i

lemma optimum (f : (Fin n → α) → ℝ) (hne : (simplex α).Nonempty) :
    ∃ u ∈ simplex α, IsMaxOn (fun v => avg v f) (simplex α) u ∧
      ∀ v ∈ simplex α, (supp v).card < (supp u).card → avg v f < avg u f := by
  have hc : Continuous (fun v => avg v f) := by unfold avg; fun_prop
  let P (m : ℕ) := ∃ u ∈ simplex α, IsMaxOn (fun v => avg v f) (simplex α) u ∧
    (supp u).card = m
  have h : ∃ m, P m := by
    obtain ⟨w,hw,hm⟩ := (compact_simplex α).exists_isMaxOn hne hc.continuousOn
    exact ⟨_,w,hw,hm,rfl⟩
  obtain ⟨w,hw,hm,e⟩ := Nat.find_spec h
  refine ⟨w,hw,hm,?_⟩
  intro v hv hv'
  by_contra! hle
  rw [e] at hv'
  exact hv'.not_ge (Nat.find_min' h (show P (supp v).card from
    ⟨v,hv,fun i hi => (hm hi).trans hle,rfl⟩))


omit [Fintype α] in
lemma path_zero : path a b u 0 = u := by ext; simp [path]

lemma path_simplex (hu : u ∈ simplex α) {s : ℝ} (hs : s ∈ Set.Icc (-u a) (u b)) :
    path a b u s ∈ simplex α := by
  constructor
  · intro i
    obtain ⟨hl,hr⟩ := hs
    have hi := hu.1 i
    unfold path sign
    split_ifs <;> subst_vars <;> linarith
  · simp [path, sign, sum_add_distrib, ← mul_sum, sum_sub_distrib,hu.2]

lemma endpoint (hab : a ≠ b) (ha : 0 < u a) (hb : 0 < u b) :
    (supp (path a b u (u b))).card < (supp u).card := by
  apply card_lt_card
  constructor
  · intro i hi
    replace hi := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold path sign at hi
    split_ifs at hi <;> subst_vars <;> linarith
  · intro h
    have hi := h (show b ∈ supp u by simp [supp,hb])
    replace hi := (mem_filter.mp hi).2
    simp [path,sign,hab.symm] at hi

lemma path_local {f : (Fin n → α) → ℝ} (hu : u ∈ simplex α)
    (hm : IsMaxOn (fun v => avg v f) (simplex α) u)
    {s : ℝ} (hs : s ∈ Set.Ioo (-u a) (u b))
    (he : avg (path a b u s) f = avg u f) :
    IsLocalMax (fun r => avg (path a b u r) f) s := by
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  change avg (path a b u r) f ≤ avg (path a b u s) f
  rw [he]
  exact hm (path_simplex a b u hu (Set.Ioo_subset_Icc_self hr))

def IsBest (f : (Fin n → α) → ℝ) := u ∈ simplex α ∧
  IsMaxOn (fun v => avg v f) (simplex α) u ∧
  ∀ v ∈ simplex α, (supp v).card < (supp u).card → avg v f < avg u f

lemma curvature {f : (Fin n → α) → ℝ} (h : Sym f) (ho : IsBest u f)
    (hab : a ≠ b) (ha : 0 < u a) (hb : 0 < u b) :
    ∃ s ∈ Set.Icc 0 (u b), avg (path a b u s) (diff a b (diff a b f)) < 0 := by
  have hs : (0 : ℝ) ∈ Set.Ioo (-u a) (u b) := ⟨neg_neg_of_pos ha,hb⟩
  have hp := path_local a b u ho.1 ho.2.1 hs (by rw [path_zero])
  refine neg_point hb (differentiate a b u h) (differentiate a b u (sym_diff a b h)) hp ?_
  rw [path_zero]
  exact ho.2.2 _ (path_simplex a b u ho.1 ⟨hs.1.le.trans hb.le,le_rfl⟩)
    (endpoint a b u hab ha hb)

def Indep := ∀ i j, 0 < u i → 0 < u j → (M.rel i j ↔ i = j)

lemma independent (μ : ℝ) (t : ℕ) (ho : IsBest u (obj M μ t)) : Indep M u := by
  intro i j hi hj
  refine ⟨fun hij => ?_, by rintro rfl; exact M.refl _⟩
  by_contra hne
  obtain ⟨s,hs,hs'⟩ := curvature i j u (sym_obj M μ t) ho hne hi hj
  have hw := path_simplex i j u ho.1 (s := s) ⟨(neg_nonpos.mpr hi.le).trans hs.1,hs.2⟩
  exact hs'.not_ge (second_nonneg M i j _ μ t hij hw.1)

lemma exchange (μ : ℝ) (t : ℕ) (hu : u ∈ simplex α) (h : Indep M u)
    (hab : a ≠ b) (ha : 0 < u a) (hb : 0 < u b) :
    avg (path a b u (u b - u a)) (obj M μ t) = avg u (obj M μ t) := by
  let e := Equiv.swap a b
  have he (i : α) : path a b u (u b - u a) i = u (e i) := by
    simp only [e,Equiv.swap_apply_def,path,sign]
    split_ifs <;> subst_vars <;> first | contradiction | ring
  apply Fintype.sum_equiv ((Equiv.refl (Fin t)).arrowCongr e)
  intro x
  change _ = (∏ j, u (e (x j))) * obj M μ t (e ∘ x)
  simp only [he]
  by_cases hz : ∏ j, u (e (x j)) = 0
  · rw [hz,zero_mul,zero_mul]
  have hp (i : Fin t) : 0 < u (e (x i)) :=
    lt_of_le_of_ne (hu.1 _) fun H => hz (prod_eq_zero (mem_univ i) H.symm)
  have hp' (i : Fin t) : 0 < u (x i) := by
    by_cases hi : x i = a
    · rwa [hi]
    by_cases hj : x i = b
    · rwa [hj]
    simpa [e, Equiv.swap_apply_def,hi,hj] using hp i
  have hpairs : M.pairs x = M.pairs (e ∘ x) := by
    unfold Model.pairs
    apply filter_congr
    intro s _
    simp only [Function.comp_apply,h _ _ (hp' _) (hp' _), h _ _ (hp _) (hp _),
      EmbeddingLike.apply_eq_iff_eq]
  rw [obj,obj,hpairs]


lemma equal_weights (μ : ℝ) (t : ℕ) (ho : IsBest u (obj M μ t))
    (ha : 0 < u a) (hb : 0 < u b) : u a = u b := by
  by_cases hab : a = b
  · rw [hab]
  have h := independent M u μ t ho
  have hn : ¬ M.rel a b := fun hr => hab ((h a b ha hb).mp hr)
  obtain ⟨s,_,hs⟩ := curvature a b u (sym_obj M μ t) ho hab ha hb
  have hs' : (0 : ℝ) ∈ Set.Ioo (-u a) (u b) := ⟨neg_neg_of_pos ha,hb⟩
  have ht : u b - u a ∈ Set.Ioo (-u a) (u b) := ⟨by linarith,by linarith⟩
  have hp := path_local a b u ho.1 ho.2.1 hs' (by rw [path_zero])
  have hp' := path_local a b u ho.1 ho.2.1 ht (exchange M a b u μ t ho.1 h hab ha hb)
  have hf := sym_obj M μ t
  have h1 := sym_diff a b hf
  have h2 := sym_diff a b h1
  have dh (r : ℝ) := differentiate a b u h2 r
  simp only [third_zero M a b _ μ t hn] at dh
  exact (sub_eq_zero.mp (unique_peak (differentiate a b u hf) (differentiate a b u h1)
    dh hs hp hp')).symm

lemma avg_obj (t : ℕ) (μ : ℝ) :
    avg M.w (obj M μ t) = M.S t + μ * M.B t := by
  simp only [avg,obj,score,Model.S,Model.B,Model.H,Prod.snd_sum,Prod.fst_sum,
    Model.mass,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end Inducibility.Symm

namespace Inducibility.Model
open Symm
variable {α : Type} [Fintype α]

/-- A linear tilt of the single-pair probability by the zero-pair probability
admits a maximizer with independent, equally weighted support. -/
theorem symmetrize (M : Model α) (t : ℕ) (μ : ℝ) :
    ∃ N : Model α, M.S t + μ * M.B t ≤ N.S t + μ * N.B t ∧
      (∀ i j, 0 < N.w i → 0 < N.w j → (N.rel i j ↔ i = j)) ∧
      ∀ i j, 0 < N.w i → 0 < N.w j → N.w i = N.w j := by
  obtain ⟨u,hu,hm,hs⟩ := optimum (obj M μ t) ⟨M.w,M.pos,M.total⟩
  have ho : IsBest u (obj M μ t) := ⟨hu,hm,hs⟩
  let N : Model α := { M with w := u, pos := hu.1, total := hu.2 }
  refine ⟨N,?_,independent M u μ t ho,fun i j => equal_weights M i j u μ t ho⟩
  rw [← avg_obj,← avg_obj]
  exact hm (show M.w ∈ Cutoff.simplex α from ⟨M.pos,M.total⟩)

end Inducibility.Model
