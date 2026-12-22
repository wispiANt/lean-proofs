module

public import EH26.LaterOne

/-! On the new side the product of masses pays at least one
transition per occupied child. On the old side we require a mass
only at the designated row. -/

@[expose] public section
noncomputable section
namespace EH26.Later
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Laws
open scoped Classical
variable {X : Type}


theorem le_eq {a b : Rat} (h : a = b) : a ≤ b := by rw [h]; exact Rat.le_refl

def pick (x y : X) := decide (x = y)

theorem fee_pick {zs : List X} (x : X) (n : zs.Nodup) {p : Rat} (u : p ≤ 1) :
    p ≤ fee (pick x) zs p := by
  by_cases e : x ∈ zs
  · suffices fee (pick x) zs p = p from le_eq this.symm
    simp only [fee,pick,decide_eq_true_eq]
    induction zs with
    | nil => contradiction
    | cons y ys ih =>
      rw [prod]
      obtain ⟨a,b⟩ := List.nodup_cons.mp n
      rcases List.mem_cons.mp e with rfl|e
      · rw [if_pos rfl,prod_eq _ _ (fun _ => 1) (fun z hz => if_neg (by rintro rfl; contradiction)),
          prod_const,one_pow,Rat.mul_one]
      rw [if_neg (by rintro rfl; contradiction),Rat.one_mul,ih b e]
  rw [fee,prod_eq _ _ (fun _ => 1)
      (fun z hz => if_neg (by simp [pick]; rintro rfl; contradiction)),prod_const,one_pow]
  exact u

theorem fee_all {zs : List X} (n : 0 < zs.length) {p : Rat} (v : 0 < p) (u : p ≤ 1) :
    fee (fun _ => true) zs p ≤ p := by
  simp only [fee,if_true,prod_const]
  exact Packets.power v u n

theorem fee_pos (s : X → Bool) (zs : List X) {p : Rat} (v : 0 < p) :
    0 ≤ fee s zs p := by
  apply Rat.le_of_lt
  apply prod_pos
  intro y _
  split
  · exact v
  decide

theorem ratio {a b : Nat} (p : 0 < a) (u : a ≤ b) :
    0 < (a:Rat)/b ∧ (a:Rat)/b ≤ 1 ∧ (b:Rat)*(a/b) = a := by
  have b₀ := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le p u)
  refine ⟨div_p (Rat.natCast_pos.mpr p) b₀,?_,?_⟩
  · apply Rat.le_of_mul_le_mul_right _ b₀
    rw [Rat.div_mul_cancel (Rat.ne_of_gt b₀),Rat.one_mul]
    exact Rat.natCast_le_natCast.mpr u
  rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt b₀)]

variable {t : Test X} {xs zs : List X} {x : X} (z : X)
    (ts : List (Test X)) (hx : 0 < xs.length)

theorem unary (m : x ∈ xs) (a : x ∈ zs) (e : ∀ y ∈ zs, t.take x = t.take y) (n : zs.Nodup) :
    weight (t::ts) xs hx (fun _ => true) zs ≤
      weight ts (pool [t] xs x) (pool_pos _ m) (fun _ => true) zs ∧
    weight ts (pool [t] xs x) (pool_pos _ m) (pick z) zs ≤
      weight (t::ts) xs hx (pick z) zs := by
  rw [step _ _ _ m a e,step (pick z) _ _ m a e]
  split
  · obtain ⟨v,u,b⟩ := ratio (pool_pos [t] m) (List.length_filter_le _ _)
    unfold weight
    constructor
    · apply Rat.mul_le_mul_of_nonneg_right _ (avg_nn ..)
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
        (fee_all (List.length_pos_of_mem a) v u) Rat.natCast_nonneg) (le_eq b)
    apply Rat.mul_le_mul_of_nonneg_right _ (avg_nn ..)
    exact Rat.le_trans (le_eq b.symm)
      (Rat.mul_le_mul_of_nonneg_left (fee_pick z n u) Rat.natCast_nonneg)
  exact ⟨Rat.le_refl,Rat.le_refl⟩

theorem fork_eq (s : X → Bool) (br : t.branch = true)
    (l : 0 < (L t xs).length) (r : 0 < (R t xs).length) :
    (xs.length:Rat) * weight (t::ts) xs hx s zs =
      ((xs.length:Rat)*fee s (L t zs) ((L t xs).length / (xs.length:Rat)) *
        avg ts (L t xs) l s (L t zs)) *
      ((xs.length:Rat)*fee s (R t zs) ((R t xs).length / (xs.length:Rat)) *
        avg ts (R t xs) r s (R t zs)) := by
  rw [weight,split s ts hx br l r]
  grind

theorem fork (br : t.branch = true)
    (l : 0 < (L t xs).length) (r : 0 < (R t xs).length)
    (a : 0 < (L t zs).length) (b : 0 < (R t zs).length) (n : zs.Nodup) :
    (xs.length:Rat) * weight (t::ts) xs hx (fun _ => true) zs ≤
      weight ts (L t xs) l (fun _ => true) (L t zs) *
      weight ts (R t xs) r (fun _ => true) (R t zs) ∧
    weight ts (L t xs) l (pick z) (L t zs) * weight ts (R t xs) r (pick z) (R t zs) ≤
      (xs.length:Rat) * weight (t::ts) xs hx (pick z) zs := by
  have both {ys us : List X} (p : 0 < ys.length) (q : ys.length ≤ xs.length)
      (h : 0 < us.length) (nd : us.Nodup) :
      let f := fun (s : X → Bool) => (xs.length:Rat)*fee s us (ys.length / (xs.length:Rat)) *
        avg ts ys p s us
      (0 ≤ f (fun _ => true) ∧ f (fun _ => true) ≤ weight ts ys p (fun _ => true) us) ∧
        weight ts ys p (pick z) us ≤ f (pick z) := by
    obtain ⟨v,u,c⟩ := ratio p q
    refine ⟨⟨Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (fee_pos _ _ v)) (avg_nn ..),
      Rat.mul_le_mul_of_nonneg_right (Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_left (fee_all h v u) Rat.natCast_nonneg)
        (le_eq c)) (avg_nn ..)⟩,?_⟩
    exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (le_eq c.symm)
      (Rat.mul_le_mul_of_nonneg_left (fee_pick z nd u) Rat.natCast_nonneg)) (avg_nn ..)
  have hl := both l (List.length_filter_le _ _) a (n.filter _)
  have hr := both r (List.length_filter_le _ _) b (n.filter _)
  rw [fork_eq ts hx _ br l r,fork_eq ts hx (pick z) br l r]
  exact ⟨mul_le hl.1.2 hr.1.2 hr.1.1 (wnn ..),
    mul_le hl.2 hr.2 (wnn ..) (Rat.le_trans (wnn ..) hl.2)⟩

end EH26.Later
