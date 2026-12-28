module

public import Joined.Leaf.Row
public import Joined.Long.Shift
public import Joined.TrialUniformOrder

@[expose] public section

/-! Inclusion probabilities of the designs: a design with product weights on its marks and
uniform further labels, as an average over orders, and the exact mean of the row shifts. -/

open Finset Window WindowTree WindowRanks WindowShort WindowLong Window.Pairs LastTools
open scoped BigOperators Pointwise

namespace WindowMean

theorem smul_eq_map {n : ℕ} (π : Equiv.Perm (Fin n)) (Y : Row n) : π • Y = Y.map π.toEmbedding := by
  ext x
  simp only [mem_smul_finset,mem_map,Equiv.coe_toEmbedding]
  rfl

/-- Product weights on the image of `M` give the weighted mean over sets. -/
theorem order_wmean {n : ℕ} (M : Row n) (w : Fin n → ℝ) (F : Row n → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n), (∏ x ∈ π • M, w x)*F (π • M))/(𝔼 π : Equiv.Perm (Fin n), ∏ x ∈ π • M, w x) =
      wmean univ w M.card F := by
  have h (f : Row n → ℝ) : (𝔼 π : Equiv.Perm (Fin n), f (π • M)) =
      (∑ S ∈ powersetCard M.card univ, f S)/(powersetCard M.card (univ : Row n)).card := by
    simp only [smul_eq_map]
    rw [trial_permutation_slice M f,expect_eq_sum_div_card]
  rw [h fun S => (∏ x ∈ S, w x)*F S,h fun S => ∏ x ∈ S, w x]
  unfold wmean es
  have : ((powersetCard M.card (univ : Row n)).card:ℝ) ≠ 0 := by
    have := (powersetCard_nonempty.mpr (card_le_univ M)).card_pos
    simpa using this.ne'
  rw [div_div_div_cancel_right₀ this]

theorem wmean_linear {n : ℕ} (w f : Fin n → ℝ) (k : ℕ) :
    wmean univ w k (fun S => ∑ y ∈ S, f y) = ∑ y, f y*wincl univ w k {y} := by
  unfold wincl wmean
  simp only [← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have : ∑ y ∈ S, f y = ∑ y, if y ∈ S then f y else 0 := by simp
  rw [← mul_sum,this,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [singleton_subset_iff]
  split_ifs <;> ring

/-- The inclusion probability of a label with `h` designated labels and `k` marks among them. -/
noncomputable def markedPart {α : Type*} [DecidableEq α] (I : Finset α) (w : α → ℝ) (h k m : ℕ)
    (x : α) : ℝ :=
  wincl I w k {x}+(1-wincl I w k {x})*(((h:ℝ)-k)/(m-k))

theorem part_inclusion {n : ℕ} (A M : Row n) (hM : M ⊆ A) (w : Fin n → ℝ) (hw : ∀ x, 0 < w x)
    (f : Fin n → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n), (∏ x ∈ π • M, w x)*∑ y ∈ A, f (π y))/
        (𝔼 π : Equiv.Perm (Fin n), ∏ x ∈ π • M, w x) =
      ∑ y, f y*markedPart univ w A.card M.card n y := by
  classical
  let G (π : Equiv.Perm (Fin n)) : ℝ := ∏ x ∈ π • M, w x
  have hsum (π : Equiv.Perm (Fin n)) (Y : Row n) : ∑ y ∈ π • Y, f y = ∑ y ∈ Y, f (π y) := by
    rw [← image_smul]; exact sum_image fun x _ y _ h => π.injective h
  -- all labels outside `M` have the same mean
  have hswap (y z : Fin n) (hy : y ∉ M) (hz : z ∉ M) : (𝔼 π, G π*f (π y)) = 𝔼 π, G π*f (π z) := by
    refine Fintype.expect_equiv (Equiv.mulRight (Equiv.swap y z)) _ _ fun π => ?_
    have h₁ : Equiv.swap y z • M = M := by
      refine eq_of_subset_of_card_le (fun u hu => ?_) (by rw [card_smul_finset])
      obtain ⟨v,hv,rfl⟩ := mem_smul_finset.mp hu
      change Equiv.swap y z v ∈ M
      rwa [Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hy hv) (by rintro rfl; exact hz hv)]
    simp only [G,Equiv.coe_mulRight,mul_smul,h₁,Equiv.Perm.mul_apply,Equiv.swap_apply_right]
  have hfree (Y : Row n) (hY : Disjoint M Y) :
      ((n:ℝ)-M.card)*(𝔼 π, G π*∑ y ∈ Y, f (π y)) =
        Y.card*𝔼 π, G π*∑ y ∈ Mᶜ, f (π y) := by
    simp only [mul_sum,expect_sum_comm]
    have hc : ((n:ℝ)-M.card) = (Mᶜ.card:ℝ) := by
      rw [card_compl,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ M)]
    rw [hc]
    simp only [← nsmul_eq_mul,← sum_const]
    rw [sum_comm]
    refine sum_congr rfl fun z hz => sum_congr rfl fun y hy => ?_
    exact hswap _ _ (disjoint_right.mp hY hy) (mem_compl.mp hz)
  have hG : 0 < 𝔼 π, G π := expect_pos (fun π _ => prod_pos fun x _ => hw x) univ_nonempty
  have hMsum : (𝔼 π, G π*∑ y ∈ M, f (π y))/(𝔼 π, G π) = ∑ y, f y*wincl univ w M.card {y} := by
    rw [← wmean_linear,← order_wmean]
    simp only [hsum]
    rfl
  have hcompl : (𝔼 π, G π*∑ y ∈ Mᶜ, f (π y))/(𝔼 π, G π) = ∑ y, f y*(1-wincl univ w M.card {y}) := by
    have h₁ (π : Equiv.Perm (Fin n)) : G π*∑ y ∈ Mᶜ, f (π y) =
        G π*(∑ y, f y)-G π*∑ y ∈ M, f (π y) := by
      have := sum_add_sum_compl M fun y => f (π y)
      rw [Equiv.sum_comp π f] at this
      rw [← this]; ring
    rw [expect_congr rfl fun π _ => h₁ π,expect_sub_distrib,← expect_mul,sub_div,hMsum,
      mul_div_cancel_left₀ _ hG.ne',← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  have hA : (𝔼 π, G π*∑ y ∈ A, f (π y)) =
      (𝔼 π, G π*∑ y ∈ M, f (π y))+𝔼 π, G π*∑ y ∈ A \ M, f (π y) := by
    rw [← expect_add_distrib]
    refine expect_congr rfl fun π _ => ?_
    rw [← mul_add,add_comm,sum_sdiff hM]
  have hd := hfree (A \ M) disjoint_sdiff
  have hcard : ((A \ M).card:ℝ) = A.card-M.card := by
    rw [card_sdiff_of_subset hM,Nat.cast_sub (card_le_card hM)]
  have hrest : (𝔼 π, G π*∑ y ∈ A \ M, f (π y)) =
      (((A.card:ℝ)-M.card)/(n-M.card))*𝔼 π, G π*∑ y ∈ Mᶜ, f (π y) := by
    rcases eq_or_ne ((n:ℝ)-M.card) 0 with h0 | h0
    · have hn : M.card = n := by exact_mod_cast (sub_eq_zero.mp h0).symm
      have hu : M = univ := eq_univ_of_card M (by rw [hn,Fintype.card_fin])
      subst hu
      have : A \ univ = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_univ _)
      simp [this]
    · rw [div_mul_eq_mul_div,eq_div_iff h0,mul_comm,hd,hcard]
  change (𝔼 π, G π*∑ y ∈ A, f (π y))/(𝔼 π, G π) = _
  rw [hA,hrest,add_div,mul_div_assoc,hMsum,hcompl,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun y _ => by unfold markedPart; ring

theorem wincl_map {α γ : Type*} [DecidableEq α] [DecidableEq γ] (φ : α ↪ γ) (I : Finset α)
    (w : γ → ℝ) (k : ℕ) (y : α) :
    wincl (I.map φ) w k {φ y} = wincl I (fun x => w (φ x)) k {y} := by
  unfold wincl wmean es
  rw [powersetCard_map,sum_map,sum_map]
  simp only [mapEmbedding_apply,RelEmbedding.coe_toEmbedding,prod_map,singleton_subset_iff,mem_map']

/-- `q` has the design means of the sums over the designated labels. -/
structure Design.Includes {a : Parameters} {b : Split a} (D : Design b) (X : Parts b)
    (c q : Fin a.n → ℝ) : Prop where
  inside : ∑ x : D.Outcome, D.mass x*∑ y ∈ D.A, c (X.φ (x.1 y)) =
    ∑ y ∈ initialSegment a.n b.m, c y*q y
  outside : ∑ x : D.Outcome, D.mass x*∑ y ∈ univ.map D.label, c (X.ψ (x.2 y)) =
    ∑ y ∈ (initialSegment a.n b.m)ᶜ, c y*q y

variable {a : Parameters} {b : Split a}

theorem Design.sum_mass_fst (D : Design b) (hw : ∀ x, 0 < D.w x) (hv : ∀ y, 0 < D.v y)
    (f : Equiv.Perm (Fin b.m) → ℝ) :
    ∑ x : D.Outcome, D.mass x*f x.1 = (𝔼 ρ, D.holeWeight ρ*f ρ)/(𝔼 ρ, D.holeWeight ρ) := by
  rw [D.sum_mass hw hv fun π _ => f π]
  unfold Design.tilted
  have : 0 < 𝔼 π, D.repeatWeight π := expect_pos (fun _ _ => prod_pos fun x _ => hv x) univ_nonempty
  have e : (𝔼 π, 𝔼 ρ, D.holeWeight π*D.repeatWeight ρ*f π) =
      (𝔼 π, D.holeWeight π*f π)*𝔼 ρ, D.repeatWeight ρ := by
    rw [expect_mul]
    refine expect_congr rfl fun π _ => ?_
    rw [mul_expect]
    exact expect_congr rfl fun ρ _ => by ring
  rw [e]
  exact mul_div_mul_right _ _ this.ne'

/-- The inclusion probabilities of a design whose weights come from two functions of the labels. -/
theorem design_includes (D : Design b) (X : Parts b) (hw : ∀ x, 0 < D.w x) (hv : ∀ y, 0 < D.v y)
    (hM : D.M ⊆ D.A) (hT : D.T ⊆ univ.map D.label) (c q : Fin a.n → ℝ)
    (hi : ∀ y, q (X.φ y) = markedPart univ D.w D.A.card D.M.card b.m y)
    (ho : ∀ y, q (X.ψ y) = markedPart univ D.v D.slots D.T.card b.N y) :
    D.Includes X c q := by
  have hs : (univ.map D.label).card = D.slots := by rw [card_map,card_univ,Fintype.card_fin]
  constructor
  · rw [D.sum_mass_fst hw hv fun π => ∑ y ∈ D.A, c (X.φ (π y))]
    refine (part_inclusion D.A D.M hM D.w hw fun y => c (X.φ y)).trans ?_
    rw [← X.map_φ,sum_map]
    exact sum_congr rfl fun y _ => by rw [hi]
  · rw [D.sum_mass_snd hw hv fun π => ∑ y ∈ univ.map D.label, c (X.ψ (π y))]
    refine (part_inclusion _ D.T hT D.v hv fun y => c (X.ψ y)).trans ?_
    rw [← X.map_ψ,sum_map,hs]
    exact sum_congr rfl fun y _ => by rw [ho]

/-- Over the rows of one half every designated label is a repeat exactly once. -/
theorem half_slots {N s : ℕ} (label : Fin s ↪ Fin N) (U : Finset ℕ) (hU : 0 < U.card)
    (f : Fin N → ℝ) (V : Finset ℕ) :
    ∑ j ∈ V, ∑ y ∈ nodeSlots label U {j}, f y = ∑ y ∈ nodeSlots label U V, f y := by
  classical
  induction V using Finset.induction_on with
  | empty => simp [nodeSlots]
  | insert x V hx ih =>
    rw [sum_insert hx,ih]
    obtain ⟨h₁,h₂⟩ := (node_slots label U hU).2.2 {x} V (disjoint_singleton_left.mpr hx)
    rw [insert_eq,h₁,sum_union h₂]

variable {D : Design b} {X : Parts b} {B : Family a.n} {p : PrecisionScore a.n} {k : Constants}

theorem sum_recipients (t : Tree D X B p k) (hd : Disjoint (t.left t.root).1 (t.right t.root).1)
    (hu : (t.left t.root).1 ∪ (t.right t.root).1 = range a.r) (hl : 0 < (t.left t.root).1.card)
    (hr : 0 < (t.right t.root).1.card) (f : Fin b.N → ℝ) :
    ∑ j ∈ range a.r, ∑ y ∈ t.recipients {j}, f y = 2*∑ y ∈ univ.map D.label, f y := by
  obtain ⟨-,-,-,he⟩ := node_recipients D.label _ _ hd hl hr
  have key (U : Finset ℕ) (hU : U = (t.left t.root).1 ∨ U = (t.right t.root).1) (hc : 0 < U.card) :
      ∑ j ∈ U, ∑ y ∈ t.recipients {j}, f y = ∑ y ∈ univ.map D.label, f y := by
    rw [← (node_slots D.label U hc).1,← half_slots D.label U hc f U]
    refine sum_congr rfl fun j hj => ?_
    rw [show t.recipients {j} = _ from he U hU {j} (singleton_subset_iff.mpr hj)]
  rw [← hu,sum_union hd,key _ (Or.inl rfl) hl,key _ (Or.inr rfl) hr]
  ring

/-- **The row average of the shifts is `rowMean`**, exactly. -/
theorem mean_shift {z : ℕ} {S β : ℝ} (t : Tree D X B p k)
    (hd : Disjoint (t.left t.root).1 (t.right t.root).1)
    (hu : (t.left t.root).1 ∪ (t.right t.root).1 = range a.r) (hl : 0 < (t.left t.root).1.card)
    (hr : 0 < (t.right t.root).1.card) (hf : ScoreFacts b B p k.C)
    (hD : D.Fits z S β p.coeff X.φ X.ψ) (hrep : (D.slots:ℤ) = a.u+a.t-z)
    (hg : ∀ j ∈ range a.r, (t.recipients {j}).card ≤ b.g) {q : Fin a.n → ℝ}
    (hq : D.Includes X p.coeff q) :
    1/(a.r:ℝ)*∑ j ∈ range a.r, D.rowShift X p.coeff (t.recipients {j}) = rowMean b z p.coeff q := by
  have hs : (univ.map D.label).card = D.slots := by rw [card_map,card_univ,Fintype.card_fin]
  have hcount : ∑ j ∈ range a.r, ((t.recipients {j}).card:ℝ) = 2*D.slots := by
    have := sum_recipients t hd hu hl hr fun _ => 1
    simpa [hs] using this
  have hholes : holes a z = D.A.card := by have := hD.holes_card; unfold holes; omega
  have hreps : repeats a z = D.slots := by unfold repeats; omega
  have hA : (D.Aᶜ.card:ℝ) = b.m-D.A.card := by
    rw [card_compl,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ D.A)]
  have hT : ((univ.map D.label)ᶜ.card:ℝ) = b.N-D.slots := by
    rw [card_compl,Fintype.card_fin,hs,Nat.cast_sub (by simpa using Fintype.card_le_of_embedding D.label)]
  let x₁ := ∑ x : D.Outcome, D.mass x*∑ y ∈ D.A, p.coeff (X.φ (x.1 y))
  let x₂ := ∑ x : D.Outcome, D.mass x*∑ y ∈ univ.map D.label, p.coeff (X.ψ (x.2 y))
  have hrow : ∑ j ∈ range a.r, D.rowShift X p.coeff (t.recipients {j}) =
      2*x₂-a.r*(b.K:ℝ)/(b.m-D.A.card)*x₁-(a.r*b.g-2*D.slots)/(b.N-D.slots)*x₂ := by
    have e (j : ℕ) (hj : j ∈ range a.r) : D.rowShift X p.coeff (t.recipients {j}) =
        (∑ x : D.Outcome, D.mass x*∑ y ∈ t.recipients {j}, p.coeff (X.ψ (x.2 y)))-
          (b.K:ℝ)/(b.m-D.A.card)*x₁-((b.g:ℝ)-(t.recipients {j}).card)/(b.N-D.slots)*x₂ := by
      unfold Design.rowShift
      rw [hA,hT,Nat.cast_sub (hg j hj)]
      simp only [x₁,x₂,mul_sum (s := (univ : Finset D.Outcome)),← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [sum_congr rfl e,sum_sub_distrib,sum_sub_distrib,sum_comm]
    simp only [← mul_sum (range a.r)]
    rw [sum_congr rfl fun x _ => congrArg (D.mass x*·)
      (sum_recipients t hd hu hl hr fun y => p.coeff (X.ψ (x.2 y)))]
    rw [← sum_mul,← sum_div,sum_sub_distrib,hcount,sum_const,sum_const,card_range,nsmul_eq_mul,
      nsmul_eq_mul]
    simp only [x₂,mul_left_comm _ (2:ℝ),← mul_sum]
    ring
  rw [hrow]
  unfold rowMean
  rw [hholes,hreps]
  congr 1
  have h₁ : x₁ = _ := hq.inside
  have h₂ : x₂ = _ := hq.outside
  have e₁ : ∑ x ∈ initialSegment a.n b.m, p.coeff x*(a.r*b.K*(1-q x)/(b.m-D.A.card)) =
      a.r*(b.K:ℝ)/(b.m-D.A.card)*((∑ x ∈ initialSegment a.n b.m, p.coeff x)-x₁) := by
    rw [h₁,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have e₂ : ∑ x ∈ (initialSegment a.n b.m)ᶜ, p.coeff x*(2*q x+
        (a.r*b.g-2*D.slots)*(1-q x)/(b.N-D.slots)) =
      2*x₂+(a.r*b.g-2*D.slots)/(b.N-D.slots)*((∑ x ∈ (initialSegment a.n b.m)ᶜ, p.coeff x)-x₂) := by
    rw [h₂,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [e₁,e₂,hf.inside,hf.outside]
  ring

end WindowMean
