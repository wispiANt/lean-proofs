module
public import KSUrectContact
public import KSUordinary
public import KSUrole
public import KSUcolor
@[expose] public section

noncomputable section
namespace URect
open Finset KS KSLocal KSScalar U ULocal KSAttachment KSRandom Filter Topology
variable {V : Type} [Fintype V] [LinearOrder V]
-- Pairs of forbidden exterior sets Y Z, depending only on exterior.
def Far (E : V → V → Prop) (W : Finset V) (L : ℕ) : Prop :=
  ∀ Y ⊆ W, Y.Nonempty → (∀ i ∈ W, ∀ j ∈ W, E i j → (i ∈ Y ↔ j ∈ Y)) → L ≤ Y.card
open scoped Classical in
def exEvent (c δ : ℝ) (L u : ℕ) (W : Finset V) (E : V → V → Prop) :=
  let n := Fintype.card V
  let Y := active (root (2*u+1)) (ext E W) \ W
  let Z := active (root (2*u+1+1)) (ext E W) \ W
  (alpha c - δ)*n ≤ Y.card ∧ (beta c - δ)*n ≤ Z.card ∧
  Far E W L ∧ (inside W E).card ≤ 2*W.card ∧
  ((W.filter (fun v => ¬ highDeg W E v)).card:ℝ) ≤ δ*W.card ∧
  ∃ S ⊆ W, W.card ≤ 2*S.card ∧
    (((inside W E).filter (fun e => e.1 ∈ S ↔ e.2 ∈ S)).card:ℝ) ≤ δ*W.card ∧
    ∃ D ⊆ W, (D.card:ℝ) ≤ δ*W.card ∧
    (∀ x ∈ S, x ∉ D → ∀ y ∈ Z, ¬ E y x) ∧
    (∀ x ∈ W, x ∉ S → x ∉ D → ∀ y ∈ Y, ¬ E y x)

variable {S D W Y Z : Finset V} {c δ ε ρ θ τ : ℝ} {L u n : ℕ}
local notation "BoardV" => Finset (V × V)

private def mixEx (W : Finset V) (s t : BoardV) := mix (patch (univ \ W) W) s t

private theorem core_mix (W : Finset V) (s t : BoardV) (i : V) (hi : i ∈ W)
    (j : V) (hj : j ∈ W) : U.net (mixEx W s t) i j ↔ U.net s i j := by
  have no : U.key i j ∉ patch (univ \ W) W := by simp [hi,hj]
  simp [mixEx,U.net,no]

private theorem inside_mix (W : Finset V) (s t : BoardV) :
    inside W (U.net (mixEx W s t)) = inside W (U.net s) := by
  classical
  apply filter_congr
  rintro ⟨i,j⟩ h
  obtain ⟨hi,hj⟩ := mem_product.mp h
  exact and_congr Iff.rfl (core_mix _ _ _ _ hi _ hj)

private theorem ext_mix (W : Finset V) (s t : BoardV) :
    ext (U.net (mixEx W s t)) W = ext (U.net s) W := by
  funext i j
  by_cases hi : i ∈ W
  · simp [ext,outside,hi]
  by_cases hj : j ∈ W
  · simp [ext,outside,hj]
  have no : U.key i j ∉ patch (univ \ W) W := by simp [hi,hj]
  simp [mixEx,ext,outside,U.net,no]

private theorem far_mix (s t : BoardV) (h : Far (U.net (mixEx W s t)) W L) :
    Far (U.net s) W L := by
  intro Y sub pos cl
  exact h _ sub pos fun i hi j hj e => cl _ hi _ hj ((core_mix _ _ _ _ hi _ hj).mp e)

private theorem reg_mix (W : Finset V) (s t : BoardV) :
    reg θ ρ W (U.net (mixEx W s t)) = reg θ ρ W (U.net s) := by
  classical
  have eq : (W.filter (fun i => ¬ highDeg W (U.net (mixEx W s t)) i)) =
      W.filter (fun i => ¬ highDeg W (U.net s) i) := by
    apply filter_congr
    intro i hi
    apply not_congr
    constructor
    · rintro ⟨x,hx,y,hy,ne,ex,ey⟩
      exact ⟨x,hx,y,hy,ne,(core_mix _ _ _ _ hi _ hx).mp ex,(core_mix _ _ _ _ hi _ hy).mp ey⟩
    rintro ⟨x,hx,y,hy,ne,ex,ey⟩
    exact ⟨x,hx,y,hy,ne,(core_mix _ _ _ _ hi _ hx).mpr ex,(core_mix _ _ _ _ hi _ hy).mpr ey⟩
  unfold reg
  rw [inside_mix,eq]

private theorem event_reg (s : BoardV) (event : exEvent c δ L u W (U.net s))
    (hδ : δ ≤ θ) (hρ : 1 ≤ (L:ℝ)*ρ) :
    reg θ ρ W (U.net s) := by
  obtain ⟨_,_,far,_,few,_⟩ := event
  obtain ⟨f,a⟩ := U.color_bound _ (U.rev_net s) _ L far
  have b : L*W.card ≤ L*(inside W (U.net s)).card + W.card :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) a
  refine ⟨?_,few.trans (mul_le_mul_of_nonneg_right hδ (by positivity))⟩
  have l : 0 < (L:ℝ) := by
    by_contra! no
    have e := le_antisymm no (Nat.cast_nonneg _)
    rw [e,zero_mul] at hρ
    norm_num at hρ
  apply le_of_mul_le_mul_left _ l
  have b' : (L:ℝ)*W.card ≤ L*(inside W (U.net s)).card + W.card := by exact_mod_cast b
  linarith [mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg W.card : (0:ℝ) ≤ _)]

private def forbid (Y Z W S D : Finset V) :=
  ((Z ×ˢ (S \ D)) ∪ (Y ×ˢ ((W \ S) \ D))).image (fun e => U.key e.1 e.2)

omit [Fintype V] in
private theorem forbid_card (ys : Disjoint Y W) (zs : Disjoint Z W) (sw : S ⊆ W) :
    (forbid Y Z W S D).card = Z.card * (S \ D).card + Y.card * ((W \ S) \ D).card := by
  let Q := (Z ×ˢ (S \ D)) ∪ (Y ×ˢ ((W \ S) \ D))
  have labels (e : V × V) (he : e ∈ Q) : e.1 ∉ W ∧ e.2 ∈ W := by
    rcases mem_union.mp he with a | a
    · obtain ⟨i,j⟩ := mem_product.mp a
      exact ⟨disjoint_left.mp zs i,sw (Finset.mem_sdiff.mp j).1⟩
    obtain ⟨i,j⟩ := mem_product.mp a
    exact ⟨disjoint_left.mp ys i,(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp j).1).1⟩
  have dis : Disjoint (Z ×ˢ (S \ D)) (Y ×ˢ ((W \ S) \ D)) := by
    apply disjoint_left.mpr
    intro e a b
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (mem_product.mp b).2).1).2
      (Finset.mem_sdiff.mp (mem_product.mp a).2).1
  have inj : Set.InjOn (fun e : V × V => U.key e.1 e.2) ↑Q := by
    intro e he f hf eq
    rcases (key_eq _ _ _ _).mp eq with ⟨a,b⟩|⟨a,_⟩
    · exact Prod.ext a b
    exact False.elim ((labels e he).1 (a.symm ▸ (labels f hf).2))
  rw [forbid,card_image_of_injOn inj,card_union_of_disjoint dis,card_product,card_product]

private theorem charge_size (hc : 0 < c) (hn : Fintype.card V = n)
    (ys : Disjoint Y W) (zs : Disjoint Z W) (sw : S ⊆ W) (big : W.card ≤ 2*S.card)
    (few : (D.card:ℝ) ≤ δ*W.card)
    (y : (alpha c - δ)*n ≤ Y.card) (z : (beta c - δ)*n ≤ Z.card) :
    ((alpha c + beta c)/2 - 3*δ)*n*W.card ≤ ((forbid Y Z W S D).card:ℝ) := by
  have loss (A B : Finset V) :
      (A.card:ℝ)*B.card - n*D.card ≤ A.card * ((B \ D).card:ℝ) := by
    have lt : (B.card:ℝ) ≤ (B \ D).card + (D.card:ℝ) := by
      exact_mod_cast (show B.card ≤ (B \ D).card + D.card by
        rw [card_sdiff_add_card]; exact card_le_card subset_union_left)
    have a : (A.card:ℝ) ≤ n := Nat.cast_le.mpr ((card_le_univ A).trans_eq hn)
    linarith [mul_le_mul_of_nonneg_left lt (Nat.cast_nonneg A.card : (0:ℝ) ≤ _),
      mul_le_mul_of_nonneg_right a (Nat.cast_nonneg D.card : (0:ℝ) ≤ _)]
  rw [forbid_card ys zs sw]
  push_cast
  refine le_trans ?_ (add_le_add (loss Z S) (loss Y (W \ S)))
  have l := mul_le_mul_of_nonneg_right z (Nat.cast_nonneg S.card : (0:ℝ) ≤ _)
  have r := mul_le_mul_of_nonneg_right y (Nat.cast_nonneg (W \ S).card : (0:ℝ) ≤ _)
  rw [card_sdiff_of_subset sw,Nat.cast_sub (card_le_card sw)] at r ⊢
  have h : (W.card:ℝ) ≤ 2*S.card := by exact_mod_cast big
  have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (sub_nonneg.mpr (alpha_le_beta hc))
    (Nat.cast_nonneg n : (0:ℝ) ≤ _))
  linarith only [l,r,h',mul_le_mul_of_nonneg_left few (Nat.cast_nonneg n : (0:ℝ) ≤ _)]

private theorem avoid_links {s t : BoardV}
    (ys : Disjoint Y W) (zs : Disjoint Z W) (sw : S ⊆ W)
    (a : ∀ x ∈ S, x ∉ D → ∀ y ∈ Z, ¬ U.net (mixEx W s t) y x)
    (b : ∀ x ∈ W, x ∉ S → x ∉ D → ∀ y ∈ Y, ¬ U.net (mixEx W s t) y x) :
    Disjoint (forbid Y Z W S D) t := by
  have link (i : V) (hi : i ∉ W) (j : V) (hj : j ∈ W) (e : U.key i j ∈ t) :
      U.net (mixEx W s t) i j := by
    have h : U.key i j ∈ patch (univ \ W) W := by simp [hi,hj]
    exact ⟨fun eq => hi (eq.symm ▸ hj),by simp [mixEx,h,e]⟩
  apply disjoint_left.mpr
  intro e he et
  obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp he
  rcases mem_union.mp h with g | g
  · obtain ⟨iz,jd⟩ := mem_product.mp g
    obtain ⟨js,nd⟩ := Finset.mem_sdiff.mp jd
    exact a j js nd i iz (link _ (disjoint_left.mp zs iz) _ (sw js) et)
  obtain ⟨iy,jd⟩ := mem_product.mp g
  obtain ⟨jw,nd⟩ := Finset.mem_sdiff.mp jd
  obtain ⟨jw,ns⟩ := Finset.mem_sdiff.mp jw
  exact b j jw ns nd i iy (link _ (disjoint_left.mp ys iy) _ jw et)

private def exponent (c δ ε : ℝ) := 2*ε - c*((alpha c + beta c)/2 - 3*δ)

private theorem mass_avoid (hc : 0 < c) (hn : 0 < (n:ℝ)) (hp : c/n ≤ 1) (hnv : Fintype.card V = n)
    (ys : Disjoint Y W) (zs : Disjoint Z W) (sw : S ⊆ W) (big : W.card ≤ 2*S.card)
    (few : (D.card:ℝ) ≤ δ*W.card)
    (y : (alpha c - δ)*n ≤ Y.card) (z : (beta c - δ)*n ≤ Z.card) :
    mass (c/n) (fun t => Disjoint (forbid Y Z W S D) t) ≤
      Real.exp (-c*((alpha c + beta c)/2 - 3*δ)*W.card) := by
  let A := forbid Y Z W S D
  have le : 1 - c/n ≤ Real.exp (-(c/n)) := by linarith [Real.add_one_le_exp (-(c/n))]
  rw [← avg_ind,avg_zero]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hp) le A.card).trans ?_
  rw [← Real.exp_natCast_mul,Real.exp_le_exp]
  refine le_trans ?_ (le_of_eq (by field_simp :
    (((alpha c + beta c)/2 - 3*δ)*n*W.card)*(-(c/n)) = -c*((alpha c + beta c)/2 - 3*δ)*W.card))
  exact mul_le_mul_of_nonpos_right (charge_size hc hnv ys zs sw big few y z) (neg_nonpos.mpr (by positivity))

open scoped Classical in
private def roles (W : Finset V) (E : V → V → Prop) (δ : ℝ) :=
  W.powerset.filter fun S => W.card ≤ 2*S.card ∧
    (((inside W E).filter (fun e => e.1 ∈ S ↔ e.2 ∈ S)).card:ℝ) ≤ δ*W.card

private def smalls (W : Finset V) (δ : ℝ) :=
  W.powerset.filter fun D => (D.card:ℝ) ≤ δ*W.card

private theorem ex_fixed (hc : 0 < c) (hn : 0 < (n:ℝ)) (hp : c/n ≤ 1) (hnv : Fintype.card V = n)
    (hδ : δ ≤ θ) (hρ : 1 ≤ (L:ℝ)*ρ)
    (hs : ((smalls W δ).card:ℝ) ≤ Real.exp (ε*W.card))
    (hr : ∀ E, rev E = E → (inside W E).card ≤ 2*W.card → Far E W L →
      ((roles W E δ).card:ℝ) ≤ Real.exp (ε*W.card)) (u : ℕ) :
    mass (c/n) (fun s => exEvent c δ L u W (U.net s)) ≤
      mass (c/n) (fun s => reg θ ρ W (U.net s)) * Real.exp (W.card * exponent c δ ε) := by
  classical
  have hp0 : 0 ≤ c/n := by positivity
  rw [← avg_ind,← resample (c/n) (patch (univ \ W) W),← avg_ind,← avg_mul_right]
  apply avg_mono hp0 hp
  intro s
  by_cases existsT : ∃ t, exEvent c δ L u W (U.net (mixEx W s t))
  swap
  · push Not at existsT
    refine le_trans (b := 0) ?_ (mul_nonneg (ind_bounds _).1 (Real.exp_pos _).le)
    rw [← avg_const (V:=V × V) (c/n) 0]
    exact avg_mono hp0 hp fun t => (ind_no (existsT t)).le
  obtain ⟨t₀,event⟩ := existsT
  have g := event_reg _ event hδ hρ
  rw [reg_mix] at g
  rw [ind_yes g,one_mul,avg_ind]
  let Y := active (root (2*u+1)) (ext (U.net s) W) \ W
  let Z := active (root (2*u+1+1)) (ext (U.net s) W) \ W
  have ys : Disjoint Y W := sdiff_disjoint
  have zs : Disjoint Z W := sdiff_disjoint
  obtain ⟨y,z,far,card,_⟩ := event
  rw [ext_mix,hnv] at y z
  rw [inside_mix] at card
  have bound := hr _ (U.rev_net s) card (far_mix _ _ far)
  let A := roles W (U.net s) δ ×ˢ smalls W δ
  let B := fun x : Finset V × Finset V => fun t => Disjoint (forbid Y Z W x.1 x.2) t
  refine (KSRect.union_bound hp0 hp A B ?_).trans ?_
  · intro t h
    obtain ⟨_,_,_,_,_,S,sw,big,mono,D,dw,few,a,b⟩ := h
    change ∀ x ∈ S, x ∉ D → ∀ y ∈ active (root (2*u+1+1)) (ext (U.net (mixEx W s t)) W) \ W,
        ¬ U.net (mixEx W s t) y x at a
    change ∀ x ∈ W, x ∉ S → x ∉ D → ∀ y ∈ active (root (2*u+1)) (ext (U.net (mixEx W s t)) W) \ W,
        ¬ U.net (mixEx W s t) y x at b
    rw [ext_mix] at a b
    change (((inside W (U.net (mixEx W s t))).filter
      (fun e => e.1 ∈ S ↔ e.2 ∈ S)).card:ℝ) ≤ δ*W.card at mono
    rw [inside_mix] at mono
    exact ⟨(S,D),mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr sw,big,mono⟩,
      mem_filter.mpr ⟨mem_powerset.mpr dw,few⟩⟩,avoid_links ys zs sw a b⟩
  refine le_trans (b := ∑ _ ∈ A, Real.exp (-c*((alpha c + beta c)/2 - 3*δ)*W.card)) ?_ ?_
  · apply sum_le_sum
    rintro ⟨S,D⟩ h
    obtain ⟨r,d⟩ := mem_product.mp h
    obtain ⟨sw,big,_⟩ := mem_filter.mp r
    exact mass_avoid hc hn hp hnv ys zs (mem_powerset.mp sw) big (mem_filter.mp d).2 y z
  rw [sum_const,nsmul_eq_mul,show A.card = _ from card_product _ _,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul bound hs (by positivity) (by positivity))
    (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add]
  exact le_of_eq (by unfold exponent; congr 1; ring)

theorem no_ex {c : ℝ} (hc : 0 < c) (hne : c ≠ Real.exp 1) :
    ∃ δ > (0:ℝ), ∃ ε > (0:ℝ), ∀ κ > (0:ℝ), ∃ L : ℕ, 0 < L ∧ ∀ u : ℕ,
    Tendsto (fun n : ℕ => mass (c/n) (fun s : Board n =>
      ∃ W, κ*n ≤ W.card ∧ (W.card : ℝ) ≤ ε*n ∧ exEvent c δ L u W (U.net s))) atTop (𝓝 0) := by
  classical
  let f := fun x : ℝ => c * Real.exp (exponent c x x)
  have strict : f 0 < 1 := by
    have sq : f 0 ^ 2 = c^2 * alpha c * beta c := by
      unfold f exponent
      rw [mul_pow,← Real.exp_natCast_mul]
      have a : Real.exp (-c*beta c) = alpha c := g_beta hc
      have b : Real.exp (-c*alpha c) = beta c := rfl
      rw [show ((2:ℕ):ℝ)*(2*0-c*((alpha c+beta c)/2-3*0)) =
        -c*beta c + -c*alpha c by push_cast; ring,Real.exp_add,a,b,mul_assoc]
    nlinarith [stable hc hne]
  have cont : Continuous f := by unfold f exponent; fun_prop
  have good : ∀ᶠ x : ℝ in 𝓝[>] 0, f x < 1 :=
    (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds strict)
  obtain ⟨η,hη,b⟩ := (eventually_mem_nhdsWithin.and good).exists
  change 0 < η at hη
  obtain ⟨ε,he,θ,ht,limit⟩ := ULocal.ord_union hc (show c * Real.exp (exponent c η η) < 1 from b)
  obtain ⟨a,ha,L₀,hl,roles₀⟩ := U.role_count hη
  obtain ⟨b,hb,small₀⟩ := U.few_sets hη
  let δ := min (min a b) (min η θ)
  have hd : 0 < δ := lt_min (lt_min ha hb) (lt_min hη ht)
  have da : δ ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have db : δ ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have de : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have dt : δ ≤ θ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hd,ε,he,?_⟩
  intro κ hk
  obtain ⟨ρ,hρ,go⟩ := limit κ hk
  obtain ⟨l,hl'⟩ := exists_nat_gt (1/ρ)
  let L := L₀ + l
  have L₀L : L₀ ≤ L := Nat.le_add_right _ _
  have high : 1 ≤ (L:ℝ)*ρ :=
    (div_le_iff₀ hρ).mp (hl'.le.trans (Nat.cast_le.mpr (Nat.le_add_left _ _)))
  refine ⟨L,hl.trans_le L₀L,?_⟩
  intro u
  apply go (fun n W s => exEvent c δ L u W (U.net s))
  filter_upwards [valid hc.le] with n hn
  intro W _ _
  have hs : ((smalls W δ).card:ℝ) ≤ Real.exp (η*W.card) := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (small₀ W)
    intro D h
    obtain ⟨dw,few⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨dw,few.trans (mul_le_mul_of_nonneg_right db (by positivity))⟩
  have hr (E : Fin n → Fin n → Prop) (sym : rev E = E)
      (card : (inside W E).card ≤ 2*W.card) (far : Far E W L) :
      ((roles W E δ).card:ℝ) ≤ Real.exp (η*W.card) := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
      (roles₀ E sym W card (fun Y hy yn y => L₀L.trans (far Y hy yn y)))
    intro S h
    obtain ⟨sw,_,mono⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨sw,mono.trans (mul_le_mul_of_nonneg_right da (by positivity))⟩
  refine (ex_fixed hc hn.1 hn.2.2.le (Fintype.card_fin n) dt high hs hr u).trans ?_
  apply mul_le_mul_of_nonneg_left
  · apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold exponent
    linarith [mul_le_mul_of_nonneg_left de hc.le]
  rw [← avg_ind]
  exact le_trans (avg_const (V := Fin n × Fin n) (c/n) 0).symm.le
    (avg_mono hn.2.1 hn.2.2.le fun _ => (ind_bounds _).1)

#print axioms no_ex
end URect
end
