module

public import FiveUniform.Crossing

@[expose] public section

section

open Finset Function
noncomputable section
namespace RankFive.Rebias
variable {V : Type*} [DecidableEq V]

def paint (H : Finset V) (p : V → ℝ) (t : ℝ) (i : V) := if i ∈ H then p i else t

def base (F : Family V) (H : Finset V) (p : V → ℝ) (i : V) (k t : ℝ) :=
  k * mass F (paint H (update p i 0) t) - 1/999

def coeff (F : Family V) (H : Finset V) (p : V → ℝ) (i : V) (k t : ℝ) :=
  k * slope F (paint H p t) i

variable {F : Family V} {H : Finset V} {p : V → ℝ} {i : V} {t k : ℝ}

theorem boxpaint (hp : box p) (H : Finset V) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    box (paint H p t) := by
  intro j
  unfold paint
  split
  · exact hp j
  · exact ht

theorem flip_paint (H : Finset V) (p : V → ℝ) (t : ℝ) :
    flip (paint H p t) = paint H (flip p) (1-t) := by
  funext j
  simp [flip,paint]
  split <;> rfl

theorem evaluate (F : Family V) (hi : i ∈ H) (p : V → ℝ) (k t x : ℝ) :
    base F H p i k t + x * coeff F H p i k t =
    k * mass F (update (paint H p t) i x) - 1/999 := by
  have he : paint H (update p i 0) t = update (paint H p t) i 0 := by
    funext j
    by_cases h : j = i
    · subst j; simp [paint,hi]
    simp [paint,h]
  unfold base coeff
  rw [he,mass_update,mass_update]
  ring

def wt (H : Finset V) (p : V → ℝ) (e : Finset V) := ∏ j ∈ e with j ∈ H, p j
def countOut (H e : Finset V) := (e.filter (· ∉ H)).card

theorem factor (H : Finset V) (p : V → ℝ) (e : Finset V) (t : ℝ) :
    ∏ j ∈ e, paint H p t j = wt H p e * t^countOut H e := by
  unfold wt countOut
  rw [← prod_filter_mul_prod_filter_not e (· ∈ H),← prod_const]
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun j hj => ite_eq_left (mem_filter.mp hj).2)
    (prod_congr rfl fun j hj => ite_eq_right (mem_filter.mp hj).2)

theorem wt_nn (H : Finset V) (hp : box p) (e : Finset V) : 0 ≤ wt H p e :=
  prod_nonneg fun j _ => (hp j).1

theorem base_formula (F : Family V) (H : Finset V) (p : V → ℝ) (i : V) (k : ℝ) :
    base F H p i k =
    fun t => (k * mass (internal F H) (update p i 0) - 1/999) +
      ∑ e ∈ F with ¬ e ⊆ H, k * wt H (update p i 0) e * t ^ countOut H e := by
  funext t
  let q := update p i 0
  have hs : mass F (paint H q t) = mass (internal F H) q +
      ∑ e ∈ F with ¬ e ⊆ H, wt H q e * t ^ countOut H e := by
    unfold mass internal
    rw [← sum_filter_add_sum_filter_not F (· ⊆ H)]
    apply congrArg₂ (· + ·)
    · exact sum_congr rfl fun e he => prod_congr rfl fun j hj =>
        ite_eq_left ((mem_filter.mp he).2 hj)
    · exact sum_congr rfl fun e _ => factor H q e t
  change k * mass F (paint H q t) - 1/999 =
    (k * mass (internal F H) q - 1/999) +
      ∑ e ∈ F with ¬ e ⊆ H, k * wt H q e * t ^ countOut H e
  rw [hs,mul_add,mul_sum]
  simp_rw [← mul_assoc]
  ring

theorem coeff_formula (F : Family V) (H : Finset V) (p : V → ℝ) (i : V) (k : ℝ) :
    coeff F H p i k =
    fun t => ∑ e ∈ F with i ∈ e, k * wt H p (e.erase i) * t ^ countOut H (e.erase i) := by
  funext t
  unfold coeff slope
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by rw [factor,mul_assoc]

theorem count_bounds {e : Finset V} (he : ¬ e ⊆ H) (hc : e.card ≤ 5) :
    countOut H e ∈ Set.Icc 1 5 := by
  obtain ⟨j,hj,hj'⟩ := not_subset.mp he
  exact ⟨card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,hj'⟩⟩,(card_filter_le _ _).trans hc⟩

theorem side (hF : Uniform F) (hi : i ∈ H)
    (hmix : ∀ e ∈ F, i ∈ e → ¬ e ⊆ H) (hp : box p)
    (hk : 0 ≤ k) (hres : k * ((internal F H).card : ℝ) ≤ 1/999) :
    CrossSide (base F H p i k) (coeff F H p i k) := by
  have hq := hp.upd i (x:=0) (by simp)
  rw [base_formula,coeff_formula]
  apply crossSide_sum
  · refine sub_nonpos.mpr (le_trans (mul_le_mul_of_nonneg_left ?_ hk) hres)
    unfold mass
    simpa using (sum_le_sum (s:=internal F H) fun e _ =>
      prod_le_one₀ (s:=e) (fun j _ => (hq j).1) (fun j _ => (hq j).2))
  · intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    exact ⟨mul_nonneg hk (wt_nn H hq e),count_bounds h (hF e he).le⟩
  · intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    refine ⟨mul_nonneg hk (wt_nn H hp _),count_bounds ?_
      (card_erase_le.trans (hF e he).le)⟩
    intro hh
    apply hmix e he h
    intro j hj
    by_cases hji : j=i
    · exact hji ▸ hi
    exact hh (mem_erase.mpr ⟨hji,hj⟩)


theorem budget (hF : Uniform F) (hi : i ∈ H)
    (hmix : ∀ e ∈ F, i ∈ e → ¬ e ⊆ H)
    (hp : box p) (ht : t ∈ Set.Ioo (0:ℝ) 1) (hk : 0 ≤ k) :
    coeff F H p i k t / t + coeff F H (flip p) i k (1-t) / (1-t) ≤
      k * degree F i := by
  unfold coeff
  rw [mul_div_assoc,mul_div_assoc,← mul_add,← flip_paint]
  apply mul_le_mul_of_nonneg_left _ hk
  let r := paint H p t
  have hq := boxpaint hp H (Set.Ioo_subset_Icc_self ht)
  have ht' := sub_pos.mpr ht.2
  unfold slope degree
  rw [sum_div,sum_div,← sum_add_distrib]
  calc
    _ ≤ ∑ _e ∈ F.filter (i ∈ ·), (1:ℝ) := by
      apply sum_le_sum
      intro e he
      obtain ⟨he,hie⟩ := mem_filter.mp he
      obtain ⟨j,hj,hj'⟩ := not_subset.mp (hmix e he hie)
      have hji : j ≠ i := by rintro rfl; contradiction
      have hj'' := mem_erase.mpr ⟨hji,hj⟩
      have hcard : ((e.erase i).erase j).card = 3 := by
        rw [card_erase_of_mem hj'',card_erase_of_mem hie,hF e he]
      obtain ⟨l,hl⟩ := card_pos.mp (show 0 < ((e.erase i).erase j).card by omega)
      have hrj : r j = t := ite_eq_right hj'
      have hbj : flip r j = 1-t := congrArg (fun z => 1-z) hrj
      change (∏ j ∈ e.erase i, r j) / t + (∏ j ∈ e.erase i, flip r j) / (1-t) ≤ 1
      rw [← mul_prod_erase _ r hj'',← mul_prod_erase _ (flip r) hj'',hrj,hbj,
          mul_div_cancel_left₀ _ ht.1.ne',mul_div_cancel_left₀ _ ht'.ne']
      exact (add_le_add (prod_le_coord hq hl) (prod_le_coord hq.flip' hl)).trans
        (by unfold flip; linarith)
    _ = _ := by simp

end RankFive.Rebias

open RankFive.Rebias
namespace RankFive
variable {V : Type*} [DecidableEq V]
theorem rebias (F : Family V) (hF : Uniform F) (H : Finset V) (i : V) (hi : i ∈ H)
    (hmix : ∀ e ∈ F, i ∈ e → ¬ e ⊆ H)
    (p : V → ℝ) (hp : box p) (P : ℝ) (hP : P ∈ Set.Icc (0:ℝ) 1)
    (hin : ∀ j ∈ H, j ≠ i → fixed p j) (hout : ∀ j ∉ H, p j = P)
    (m τ L : ℝ) (hm : 0 < m)
    (hres : 32 * ((internal F H).card : ℝ) ≤ (1/1000) * m)
    (hd : (degree F i : ℝ) ≤ (999/1000)*τ*m)
    (ht : τ ∈ Set.Icc (0:ℝ) (15/100)) (hl : L ∈ Set.Icc (0:ℝ) (1/10))
    (he : L*(1-L)^2 = 18/5 * τ^2)
    (hr : 32 * mass F p ≤ (1-L)*m) (hb : 32 * mass F (flip p) ≤ (1-L)*m) :
    ∃ q, box q ∧ (∀ j ∈ H, fixed q j) ∧
      mass F q ≤ m/32 ∧ mass F (flip q) ≤ m/32 := by
  let k := 32/((999/1000)*m)
  have hk : 0 < k := by unfold k; positivity
  have hs : k * ((internal F H).card : ℝ) ≤ 1/999 := by
    unfold k
    field_simp
    linarith only [hres]
  have hbd : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      coeff F H p i k t / t + coeff F H (flip p) i k (1-t) / (1-t) ≤ 32*τ := by
    intro t ht'
    apply le_trans (budget hF hi hmix hp ht' hk.le)
    unfold k
    field_simp
    linarith only [hd]
  have start : ∀ w : ℝ, 32*w ≤ (1-L)*m → k*w-1/999 ≤ 1-L := by
    intro w hw
    unfold k
    field_simp
    linarith only [hw,mul_nonneg hl.1 hm.le]
  have finish : ∀ w : ℝ, k*w-1/999 ≤ 1 → w ≤ m/32 := by
    intro w hw
    unfold k at hw
    field_simp at hw
    linarith only [hw]
  have hpaint : paint H p P = p := by
    funext j
    unfold paint
    split
    · rfl
    · exact (hout j ‹_›).symm
  have hr' : base F H p i k P + p i * coeff F H p i k P ≤ 1-L := by
    rw [evaluate F hi,hpaint,update_eq_self]
    exact start _ hr
  have hb' : base F H (flip p) i k (1-P) + (1-p i) * coeff F H (flip p) i k (1-P) ≤ 1-L := by
    rw [evaluate F hi,← flip_paint,hpaint,← flip_update,update_eq_self]
    exact start _ hb
  obtain ⟨y,hy,t,ht',h₁,h₂⟩ := crossing
    (side hF hi hmix hp hk.le hs) (side hF hi hmix hp.flip' hk.le hs)
    ht hl he hbd (hp i) hP hr' hb'
  have hy' : y = 0 ∨ y = 1 := by simpa using hy
  have hy'' : y ∈ Set.Icc (0:ℝ) 1 := by rcases hy' with rfl|rfl <;> simp
  refine ⟨update (paint H p t) i y, (boxpaint hp H ht').upd i hy'', ?_, ?_, ?_⟩
  · intro j hj
    by_cases hji : j=i
    · subst j; simpa [fixed] using hy'
    unfold fixed
    rw [update_of_ne hji,paint,ite_eq_left hj]
    exact hin j hj hji
  · rw [evaluate F hi] at h₁
    exact finish _ h₁
  · rw [evaluate F hi,← flip_paint,← flip_update] at h₂
    exact finish _ h₂
end RankFive
end

end

section

/-! The two rounding stages for a simple family of five-element sets. -/
open Finset
namespace RankFive
variable {V : Type*}

/-- After discarding a controlled number of edges, all hubs are integral
and neither expected count exceeds the original target. -/
theorem integral_hubs [DecidableEq V] (E : Family V) (hE : Uniform E) (hm : 64^5 < E.card) :
    ∃ (G : Family V) (H : Finset V) (q : V → ℝ), G ⊆ E ∧
      ((E \ G).card : ℝ) ≤ (E.card : ℝ) ^ (4/5:ℝ) / 8 ∧
      (∀ i ∉ H, (degree E i : ℝ) ≤ 31/2 * (E.card : ℝ) ^ (4/5:ℝ)) ∧
      box q ∧ (∀ j ∈ H, fixed q j) ∧
      mass G q ≤ E.card / (32:ℝ) ∧ mass G (flip q) ≤ E.card / (32:ℝ) := by
  obtain ⟨H,K,D,hKH,hlo,hhi,hD,hs,hres,hdel⟩ := hubs E hE hm
  have hpos : 0 < E.card := by omega
  have hm' : (0 : ℝ) < E.card := Nat.cast_pos.mpr hpos
  obtain ⟨τ,L,ht,hl,he,hd,havg⟩ := margin E K D hE hpos hD hs
  obtain ⟨p,P,hP,hp,hK,hout,hr,hb⟩ := initial E K hE hpos τ L ht.1 hl he havg
  let F := E \ internal E K
  have hf : F ⊆ E := sdiff_subset
  have hdrop : (E \ F).card = (internal E K).card := by
    unfold F
    exact congrArg Finset.card (Finset.sdiff_sdiff_eq_self (show internal E K ⊆ E from filter_subset _ _))
  obtain ⟨q,hq,hr',hb',hfix,hex⟩ := round_except F (H \ K) hp
  have hqK (j : V) (hj : j ∈ K) : fixed q j := by
    unfold fixed
    rw [hfix j (by simp [hj])]
    exact hK j hj
  change 32 * mass F p ≤ _ at hr
  change 32 * mass F (flip p) ≤ _ at hb
  rcases get_exception hex with hall|⟨i,hi,hall⟩
  · refine ⟨F,H,q,hf,?_,hlo,hq,?_,?_,?_⟩
    · rw [hdrop]
      linarith only [hdel,Nat.cast_nonneg (α := ℝ) (internal E K).card,
        Nat.cast_nonneg (α := ℝ) (H.card.choose 4)]
    · intro j hj
      by_cases hk : j ∈ K
      · exact hqK j hk
      exact hall j (mem_sdiff.mpr ⟨hj,hk⟩)
    · linarith only [hr,hr',mul_nonneg hl.1 hm'.le]
    · linarith only [hb,hb',mul_nonneg hl.1 hm'.le]
  have hiH := (mem_sdiff.mp hi).1
  have hreserve := hres.resolve_left (fun h => (mem_sdiff.mp hi).2 (h ▸ hiH))
  obtain ⟨G,hG,hmix,hdeg,hcount⟩ := prune E F hE hf H i hiH D (internal E K).card (hhi i hi)
  have hGE := hG.trans hf
  have hresG : 32 * ((internal G H).card : ℝ) ≤ 1/1000 * E.card := by
    apply le_trans _ hreserve
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ hGE))) (by norm_num)
  have hin (j : V) (hj : j ∈ H) (hne : j ≠ i) : fixed q j := by
    by_cases hk : j ∈ K
    · exact hqK j hk
    exact hall j (mem_sdiff.mpr ⟨hj,hk⟩) hne
  have hqout (j : V) (hj : j ∉ H) : q j = P :=
    (hfix j (fun h => hj (mem_sdiff.mp h).1)).trans (hout j (fun h => hj (hKH h)))
  obtain ⟨r,hbox,hi',har,hbl⟩ := rebias G (fun e h => hE e (hGE h)) H i hiH hmix
    q hq P hP hin hqout E.card τ L hm' hresG ((Nat.cast_le.mpr hdeg).trans hd) ht hl he
    (by linarith only [mass_sub hG hq,hr',hr])
    (by linarith only [mass_sub hG hq.flip',hb',hb])
  refine ⟨G,H,r,hGE,?_,hlo,hbox,hi',har,hbl⟩
  have hcount' : (E \ G).card ≤ 2 * (internal E K).card + H.card.choose 4 := by
    rw [card_sdiff_of_subset hGE]
    rw [card_sdiff_of_subset hG] at hcount
    rw [card_sdiff_of_subset hf] at hdrop
    omega
  exact (show ((E \ G).card : ℝ) ≤ 2 * ((internal E K).card : ℝ) + H.card.choose 4 by
    exact_mod_cast hcount').trans hdel

/-- Every finite simple five-uniform family, including the empty family. -/
theorem explicit (V : Type*) : Explicit V := by
  classical
  intro E hE
  rcases le_or_gt E.card (64^5) with hm|hm
  · obtain ⟨c,hc⟩ := fair hE
    exact ⟨c,fun b => (hc b).trans (small_arith E.card hm)⟩
  obtain ⟨G,H,q,hG,hdel,hdeg,hq,hh,hr,hb⟩ := integral_hubs E hE hm
  let t := (E.card : ℝ) ^ (4/5:ℝ)
  have hd (i : V) (hi : i ∉ H) : (degree G i : ℝ) ≤ 31/2 * t :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter (i ∈ ·) hG))).trans (hdeg i hi)
  obtain ⟨r,_,hi,ha,hb'⟩ := round_low (E := G) (fun e h => hE e (hG h))
    hq H hh (by unfold t; positivity : 0 ≤ 31/2 * t) hd
  have hbound : Bound G (E.card / (32:ℝ) + 31/8 * t) :=
    bound_fixed hi (by linarith only [ha,hr]) (by linarith only [hb',hb])
  obtain ⟨c,hc⟩ := restore hG hbound
  refine ⟨c,fun b => ?_⟩
  unfold t at hc
  linarith only [hc b,hdel]

theorem little_o.{u} : Asymptotic.{u} := asymptotic explicit

end RankFive

end
