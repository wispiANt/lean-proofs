module
public import Clique.Pilot
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section
noncomputable section
open Finset Polynomial
namespace Clique
variable {n k L N a : ℕ}

lemma color_comp (c : Fin n → Fin a) (d : Fin a → Fin N) (S : Graph n k) :
    quotGraph (d ∘ c) S = quotGraph d (quotGraph c S) := by
  ext E
  simp only [quotGraph, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨e,he,h⟩
    rw [← image_image] at h
    have hcard : (e.val.image c).card = k := by
      apply le_antisymm (card_image_le.trans_eq e.property)
      exact le_trans (show k ≤ ((e.val.image c).image d).card by rw [h,E.property]) card_image_le
    exact ⟨⟨_, hcard⟩, ⟨e,he,rfl⟩, h⟩
  · rintro ⟨e,⟨f,hf,h⟩,he⟩
    exact ⟨f,hf, by rw [← image_image,h,he]⟩

lemma color_inj_card (c : Fin n → Fin N) (S : Graph n k) (V : Finset (Fin n))
    (hS : ∀ d ∈ S, d.val ⊆ V) (hi : Set.InjOn c V) :
    (quotGraph c S).card = S.card := by
  symm
  refine card_bij (fun e he => ⟨e.val.image c,
    (card_image_iff.mpr (hi.mono (hS e he))).trans e.property⟩)
    (fun e he => mem_filter.mpr ⟨mem_univ _,e,he,rfl⟩) ?_ ?_
  · intro e he f hf h
    have h' : e.val.image c = f.val.image c := congrArg Subtype.val h
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,hyx⟩ := mem_image.mp (h' ▸ mem_image_of_mem c hx : c x ∈ f.val.image c)
      exact hi (hS f hf hy) (hS e he hx) hyx ▸ hy
    · intro hx
      obtain ⟨y,hy,hyx⟩ := mem_image.mp (h'.symm ▸ mem_image_of_mem c hx : c x ∈ e.val.image c)
      exact hi (hS e he hy) (hS f hf hx) hyx ▸ hy
  · intro e he
    obtain ⟨f,hf,h⟩ := (mem_filter.mp he).2
    exact ⟨f,hf,Subtype.ext h⟩

private def merge (i j : Fin n) := Function.update id i j

private def test (S : Graph n k) (φ : ℕ → ℝ) (e : Fin a ↪ Fin N) (c : Fin n → Fin a) :=
  φ (quotGraph (e ∘ c) S).card

open scoped Classical in
private def gated (F : Finset (Fin n)) (f : (Fin n → Fin a) → ℝ) (c : Fin n → Fin a) :=
  if Set.InjOn c F then f c else 0

private lemma gate_insert (F : Finset (Fin n)) (i : Fin n) (hi : i ∉ F)
    (f : (Fin n → Fin a) → ℝ) (c : Fin n → Fin a) :
    gated F f c - gated (insert i F) f c =
      ∑ j ∈ F, if c i = c j then gated F f c else 0 := by
  classical
  simp only [gated, coe_insert, Set.injOn_insert (show i ∉ (F : Set (Fin n)) from hi)]
  by_cases h : Set.InjOn c F
  · by_cases hm : c i ∈ c '' (F : Set (Fin n))
    · obtain ⟨j,hj,hij⟩ := hm
      rw [sum_eq_single_of_mem j hj]
      · simp [h, hij]; exact fun hn => (hn j hj hij).elim
      · intro b hb hbj
        exact ite_eq_right (fun hh => hbj (h hb hj (hh.symm.trans hij.symm)))
    · have hne : ∀ j ∈ F, c i ≠ c j := fun j hj hh => hm ⟨j,hj,hh.symm⟩
      rw [sum_eq_zero (fun j hj => ite_eq_right (hne j hj))]
      simp [h,hm]
  · simp [h]

private lemma gate_update (S : Graph n k) (φ : ℕ → ℝ) (e : Fin a ↪ Fin N)
    (F : Finset (Fin n)) (i j : Fin n) (hi : i ∉ F) (c : Fin n → Fin a) :
    gated F (test S φ e) (Function.update c i (c j)) =
      gated F (test (quotGraph (merge i j) S) φ e) c := by
  classical
  have hu : Function.update c i (c j) = c ∘ merge i j := by
    ext x
    by_cases h : x = i <;> simp [merge,h]
  have he : Set.EqOn (c ∘ merge i j) c F := by
    intro x hx
    have hn : x ≠ i := fun h => hi (h ▸ hx)
    simp [merge,hn]
  simp only [gated, test, hu, he.injOn_iff, ← Function.comp_assoc, color_comp (merge i j)]

private lemma avg_gate (S : Graph n k) (φ : ℕ → ℝ) (e : Fin a ↪ Fin N) (ha : 0 < a)
    (F : Finset (Fin n)) (i : Fin n) (hi : i ∉ F) :
    avg (gated F (test S φ e)) - avg (gated (insert i F) (test S φ e)) =
    (1/(a : ℝ)) * ∑ j ∈ F, avg (gated F (test (quotGraph (merge i j) S) φ e)) := by
  let f := test S φ e
  have h : avg (gated F f) - avg (gated (insert i F) f) =
      ∑ j ∈ F, avg (fun c => if c i = c j then gated F f c else 0) := by
    unfold avg
    rw [← sub_div, ← sum_sub_distrib]
    simp_rw [gate_insert F i hi]
    rw [sum_comm, sum_div]
  rw [h, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [overwrite ha i j (fun hh => hi (hh ▸ hj))]
  simp only [f, gate_update S φ e F i j hi]

private def approx (N L : ℕ) (ε : ℕ → ℝ) (S : Graph n k) (F : Finset (Fin n))
    (φ : ℕ → ℝ) (p : ℝ[X]) : Prop :=
  p.degree < (L : WithBot ℕ) ∧ ∀ (a : ℕ), 0 < a → ∀ (e : Fin a ↪ Fin N),
    |avg (gated F (test S φ e)) - p.eval (1 / (a:ℝ))| ≤ ε a

private def children (N L : ℕ) (ε : ℕ → ℝ) (S : Graph n k) (H : Finset (Fin n))
    (φ : ℕ → ℝ) : Prop :=
  ∀ i ∈ H, ∀ F ⊆ H, i ∉ F → ∀ j ∈ F, ∃ p,
    approx N L ε (quotGraph (merge i j) S) F φ p

private lemma repeat_poly {ε : ℕ → ℝ} {K : ℕ} (hε : ∀ a, 0 ≤ ε a)
    (S : Graph n k) (φ : ℕ → ℝ) (H : Finset (Fin n)) (hH : H.card ≤ K)
    (hc : children N L ε S H φ) :
    ∃ p : ℝ[X], p.degree < (L : WithBot ℕ) ∧
    ∀ (a : ℕ), 0 < a → ∀ (e : Fin a ↪ Fin N),
      |avg (test S φ e) - avg (gated H (test S φ e)) - (1/(a:ℝ)) * p.eval (1/(a:ℝ))| ≤
        (1/(a:ℝ)) * H.card * K * ε a := by
  induction H using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, fun a _ e => ?_⟩
    simp [avg,gated]
  | @insert i H hi ih =>
    rw [card_insert_of_notMem hi] at hH
    obtain ⟨p,hp,hep⟩ := ih (by omega) (fun x hx F hF => hc x (mem_insert_of_mem hx) F
      (hF.trans (subset_insert i H)))
    have hq : ∀ j : H, ∃ q, approx N L ε (quotGraph (merge i j) S) H φ q :=
      fun j => hc i (mem_insert_self _ _) H (subset_insert i H) hi j j.property
    choose q hq using hq
    refine ⟨p + ∑ j ∈ H.attach, q j, (degree_add_le _ _).trans_lt (max_lt hp
      ((degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
        (fun j _ => (hq j).1)))), fun a ha e => ?_⟩
    let x := 1/(a:ℝ)
    have hx : 0 ≤ x := by unfold x; positivity
    let g := fun j => avg (gated H (test (quotGraph (merge i j) S) φ e))
    have hg : |(∑ j ∈ H, g j) - (∑ j ∈ H.attach, q j).eval x| ≤ H.card * ε a := by
      rw [← sum_attach H g, eval_finsetSum, ← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      exact (sum_le_sum fun j _ => (hq j).2 a ha e).trans_eq (by simp)
    have h1 := avg_gate S φ e ha H i hi
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, eval_add]
    rw [show avg (gated (insert i H) (test S φ e)) =
      avg (gated H (test S φ e)) - x * ∑ j ∈ H, g j by rw [← show _ = x * ∑ j ∈ H, g j from h1]; ring]
    rw [show ∀ u v w r s : ℝ, u - (v - x*w) - x*(r+s) =
      (u-v-x*r) + x*(w-s) by intros; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hx]
    refine (add_le_add (hep a ha e) (mul_le_mul_of_nonneg_left hg hx)).trans ?_
    have hk : (H.card : ℝ) ≤ K := by exact_mod_cast (show H.card ≤ K by omega)
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (hε a)) hx
    unfold x at *
    linarith

private lemma step_poly {ε : ℕ → ℝ} {K : ℕ} (hε : ∀ a, 0 ≤ ε a)
    (S : Graph n k) (φ : ℕ → ℝ) (H F : Finset (Fin n)) (hH : H.card ≤ K) (hF : F.card ≤ K)
    (hconst : ∀ (a : ℕ) (e : Fin a ↪ Fin N) (c : Fin n → Fin a), Set.InjOn c H →
        test S φ e c = φ S.card)
    (hc : children N L ε S H (fun r => φ r - φ S.card)) (hf : children N L ε S F φ) :
    ∃ p, approx N (L+1) (fun a => (2*(K:ℝ)^2/a)*ε a) S F φ p ∧ p.eval 0 = φ S.card := by
  obtain ⟨p,hp,ep⟩ := repeat_poly hε _ _ _ hH hc
  obtain ⟨q,hq,eq⟩ := repeat_poly hε _ _ _ hF hf
  refine ⟨C (φ S.card) + (p - q) * X, ⟨?_, fun a ha e => ?_⟩, by simp⟩
  · refine (degree_add_le _ _).trans_lt (max_lt (degree_C_le.trans_lt ?_)
      ((degree_mul_le _ _).trans_lt ?_))
    · exact WithBot.coe_lt_coe.mpr (Nat.succ_pos L)
    rw [degree_X]
    exact WithBot.add_lt_add_right (show (1 : WithBot ℕ) ≠ ⊥ by simp) ((degree_sub_le _ _).trans_lt
      (max_lt hp hq))
  · let : NeZero a := ⟨ha.ne'⟩
    have h0 : (Fintype.card (Fin n → Fin a) : ℝ) ≠ 0 := by positivity
    have hg : avg (gated H (test S (fun r => φ r - φ S.card) e)) = 0 := by
      have hz : ∀ c, gated H (test S (fun r => φ r - φ S.card) e) c = 0 := by
        intro c
        unfold gated
        split
        · rename_i hi
          exact sub_eq_zero.mpr (hconst a e c hi)
        · rfl
      simp [avg,hz]
    have ht : avg (test S (fun r => φ r - φ S.card) e) = avg (test S φ e) - φ S.card := by
      simp only [avg,test,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
      field_simp
    specialize ep a ha e
    rw [hg,ht,sub_zero] at ep
    rw [eval_add,eval_C,eval_mul,eval_X,eval_sub]
    let x := 1/(a:ℝ)
    rw [(show ∀ u v w r s : ℝ, v - (w+(r-s)*x) = (u-w-x*r) - (u-v-x*s) by intros; ring
      ) (avg (test S φ e))]
    refine (abs_sub _ _).trans ((add_le_add ep (eq a ha e)).trans ?_)
    have hk : (H.card : ℝ) + F.card ≤ 2*K := by
      exact_mod_cast (show H.card + F.card ≤ 2*K by omega)
    have he := hε a
    have h := mul_le_mul_of_nonneg_right hk (show 0 ≤ (1/(a:ℝ))*K*ε a by positivity)
    simp only [div_eq_mul_inv] at h ⊢
    linarith

private lemma small_aux (S : Graph n k) (V F : Finset (Fin n))
    (hS : ∀ d ∈ S, d.val ⊆ V) (hV : V.card < L) (hF : F ⊆ V) (φ : ℕ → ℝ) :
    ∃ p, approx N L (fun _ => 0) S F φ p ∧ p.eval 0 = φ S.card := by
  induction L generalizing S V F φ with
  | zero => omega
  | succ L ih =>
    have hc : ∀ H ⊆ V, ∀ ψ, children N L (fun _ => 0) S H ψ := by
      intro H hH ψ i hi G hG hni j hj
      have hs : ∀ d ∈ quotGraph (merge i j) S, d.val ⊆ V.erase i := by
        intro d hd x hx
        obtain ⟨b,hb,r⟩ := (mem_filter.mp hd).2
        rw [← r] at hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        by_cases h : y = i
        · simp only [h,merge,Function.update_self]
          exact mem_erase.mpr ⟨fun he => hni (he ▸ hj),hH (hG hj)⟩
        · simp only [merge, Function.update_of_ne h, id_eq]
          exact mem_erase.mpr ⟨h,hS b hb hy⟩
      have hv : (V.erase i).card < L := by
        have ht := card_erase_lt_of_mem (hH hi)
        omega
      obtain ⟨p,hp,_⟩ := ih _ _ G hs hv
        (fun x hx => mem_erase.mpr ⟨fun he => hni (he ▸ hx),hH (hG hx)⟩) ψ
      exact ⟨p,hp⟩
    have ht : ∀ (a : ℕ) (e : Fin a ↪ Fin N) (c : Fin n → Fin a), Set.InjOn c V →
        test S φ e c = φ S.card := by
      intro a e c hi
      exact congrArg φ (color_inj_card _ S V hS
        (fun _ hx _ hy he => hi hx hy (e.injective he)))
    simpa only [mul_zero] using step_poly (ε := fun _ => 0) (fun _ => le_rfl) S φ V F
      le_rfl (card_le_card hF) ht (hc V (Subset.refl _) _) (hc F hF _)

lemma color_small (S : Graph n k) (V : Finset (Fin n)) (hS : ∀ d ∈ S, d.val ⊆ V)
    (hV : V.card < L) (φ : ℕ → ℝ) :
    ∃ p : ℝ[X], p.degree < (L : WithBot ℕ) ∧ p.eval 0 = φ S.card ∧
      ∀ (a : ℕ) (_ha : 0 < a) (e : Fin a ↪ Fin N),
        avg (fun c : Fin n → Fin a => φ (quotGraph (e ∘ c) S).card) = p.eval (1 / (a:ℝ)) := by
  obtain ⟨p,⟨hp,hep⟩,h0⟩ := small_aux (N := N) S V ∅ hS hV (empty_subset _) φ
  refine ⟨p,hp,h0,fun a ha e => ?_⟩
  simpa [avg,gated,test,sub_eq_zero] using hep a ha e

private def ztest (r : ℕ) : ℝ := if r = 0 then 1 else 0

private lemma empty_aux (S : Graph n k) (F : Finset (Fin n)) (hF : F.card ≤ k) :
    ∃ p, approx N L (fun a => (2*(k:ℝ)^2/a)^L) S F ztest p ∧
      (S.Nonempty → p.eval 0 = 0) := by
  induction L generalizing S F with
  | zero =>
    refine ⟨0, ⟨by simp, fun a ha e => ?_⟩, by simp⟩
    simp only [eval_zero,sub_zero,pow_zero]
    let f := gated F (test S ztest e)
    have hf : ∀ c, |f c| ≤ 1 := by
      intro c
      unfold f gated test ztest
      split_ifs <;> simp
    let : NeZero a := ⟨ha.ne'⟩
    unfold avg
    rw [abs_div,abs_of_nonneg (a := (Fintype.card (Fin n → Fin a) : ℝ)) (Nat.cast_nonneg (Fintype.card (Fin n → Fin a))),div_le_iff₀ (by positivity)]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun c _ => hf c)).trans_eq (by simp))
  | succ L ih =>
    let ε := fun a : ℕ => (2*(k:ℝ)^2/a)^L
    have he : ∀ a, 0 ≤ ε a := by intro a; unfold ε; positivity
    have hc : ∀ H : Finset (Fin n), H.card ≤ k → children N L ε S H ztest := by
      intro H hH i _ G hG _ j _
      obtain ⟨p,hp,_⟩ := ih (quotGraph (merge i j) S) G ((card_le_card hG).trans hH)
      exact ⟨p,hp⟩
    have hex : ∃ H : Finset (Fin n), H.card ≤ k ∧
        (∀ (a : ℕ) (e : Fin a ↪ Fin N) (c : Fin n → Fin a), Set.InjOn c H →
          test S ztest e c = ztest S.card) ∧
        children N L ε S H (fun r => ztest r - ztest S.card) := by
      by_cases hS : S.Nonempty
      · obtain ⟨d,hd⟩ := hS
        have hz : ztest S.card = 0 := by simp [ztest, ne_empty_of_mem hd]
        refine ⟨d.val,d.property.le,?_,by simp only [hz,sub_zero]; exact hc _ d.property.le⟩
        intro a e c hi
        have hq : (quotGraph (e ∘ c) S).Nonempty := by
          have hh : (d.val.image (e ∘ c)).card = k :=
            (card_image_iff.mpr (fun _ hx _ hy he => hi hx hy (e.injective he))).trans d.property
          exact ⟨⟨_,hh⟩,mem_filter.mpr ⟨mem_univ _,d,hd,rfl⟩⟩
        rw [hz]
        simp [test,ztest,nonempty_iff_ne_empty.mp hq]
      · rw [not_nonempty_iff_eq_empty.mp hS]
        exact ⟨∅,by simp,by simp [test,quotGraph],fun _ h => False.elim (notMem_empty _ h)⟩
    obtain ⟨H,hH,ht,hr⟩ := hex
    obtain ⟨p,hp,h0⟩ := step_poly he S ztest H F hH hF ht hr (hc F hF)
    refine ⟨p,?_,fun hs => by simpa [ztest,nonempty_iff_ne_empty.mp hs] using h0⟩
    simpa only [ε,pow_succ'] using hp

lemma color_empty (S : Graph n k) (hS : S.Nonempty) :
    ∃ p : ℝ[X], p.degree < (L : WithBot ℕ) ∧ p.eval 0 = 0 ∧
    ∀ (a : ℕ) (_ha : 0 < a) (e : Fin a ↪ Fin N),
      |avg (fun c : Fin n → Fin a => if quotGraph (e ∘ c) S = ∅ then (1:ℝ) else 0) -
        p.eval (1 / (a:ℝ))| ≤ (2*(k:ℝ)^2/a)^L := by
  obtain ⟨p,⟨hp,hep⟩,h0⟩ := empty_aux (L := L) (N := N) S ∅ (by simp)
  refine ⟨p,hp,h0 hS,fun a ha e => ?_⟩
  simpa [avg,gated,test,ztest] using hep a ha e

end Clique
