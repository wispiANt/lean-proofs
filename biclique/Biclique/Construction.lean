module
public import Biclique.Partition
public import Biclique.LayoutAssembly
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
variable {B : Type} [Fintype B] [Nonempty B] {X Y : Family B} {r R s n d D k C : ℕ}

omit [Nonempty B] in
theorem row_count (b : B → ℕ) (v : B) :
    number (Sigma.fst : (Σ v, Fin (b v)) → B) univ v = b v := by
  have e : (univ.filter fun i : Σ v, Fin (b v) => i.1 = v) =
      univ.image (fun j : Fin (b v) => (⟨v,j⟩ : Σ v, Fin (b v))) := by
    ext ⟨w,j⟩
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro rfl; exact ⟨j,rfl⟩
    rintro ⟨i,h⟩
    exact (congrArg Sigma.fst h).symm
  unfold number
  rw [e,card_image_of_injective _ (by intro i j h; simpa using h),card_univ,Fintype.card_fin]

def threshold (boards C r R s : ℕ) :=
  let w := (C*r).factorial
  2*(C*r) + 6*r*R + 1000*s*s*(w+1) +
    256*r*r*s*(1 + boards*w + (C*r)*(3+1024*r*r*s))

theorem construct (h : Loom X Y r s n d) (Q : Menu.Quotas X C r R k)
    (hs : 1 ≤ s) (hr : 1 ≤ r) (le : R ≤ r) (hc : 16 ≤ C)
    (scale : 32*(1000*s)*((100*C*(3*s)*(C+1))*C) < r)
    (extra : 100*C*(3*s)*(C+1) ≤ D/2)
    (big : threshold (Fintype.card B) C r R s ≤ k) : HasLayout X Y D r s k := by
  obtain ⟨x,hx,_⟩ := h.left.support (Classical.choice ‹Nonempty B›)
  obtain ⟨b,hb,sum⟩ := Menu.row_counts h hx hs k
  unfold threshold at big
  dsimp only at big
  have width : 6*r*R ≤ k := by omega
  have two : 2*(C*r) ≤ k := by omega
  have bound : 1000*s*s*(Q.W.card+1) ≤ k :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right Q.W_bound 1)).trans (by omega)
  have huge : 256*r*r*s*(1 + Fintype.card B*Q.W.card + (C*r)*(3+1024*r*r*s)) ≤ k := by
    apply le_trans _ (show 256*r*r*s*(1 + Fintype.card B*(C*r).factorial +
      (C*r)*(3+1024*r*r*s)) ≤ k by omega)
    gcongr
    exact Q.W_bound
  have zz := Nat.le_mul_of_pos_left (Q.W.card+1) (show 0 < 1000*s*s from
    Nat.mul_pos (by omega) hs)
  have kp : 0 < k := by omega
  have gap (v) : k ≤ s*b v+s := by
    linarith only [Nat.mod_lt k hs,Nat.div_add_mod k s,Nat.mul_le_mul_left s (hb v).1]
  have sl : 4*s*(Q.W.card+1) ≤ k := by
    linarith only [bound,Nat.mul_le_mul_right (s*(Q.W.card+1)) hs,
      Nat.zero_le (s*(Q.W.card+1))]
  have many (v) : Q.W.card ≤ b v := by
    apply Nat.le_of_mul_le_mul_left _ hs
    linarith only [gap v,sl,Nat.zero_le (s*Q.W.card),Nat.zero_le s]
  have freq (v) : 3*k+4*s*Q.W.card ≤ 4*s*b v := by linarith only [gap v,sl]
  refine ⟨(Σ v, Fin (b v)),Q.Color,Q.Group,inferInstance,inferInstance,inferInstance,Sigma.fst,Q.menu b,Sigma.fst,
    ⟨⟨Q.color_count,Q.cell b h.left.support (fun v => (card_pos.mpr Q.W_pos).trans_le
      (many v)) width kp,Q.matchData b h.left.support sum freq hc hr hs two width huge,
      Q.support b h many,Q.width,Q.menu_card h.left.support b,Q.wide b h.left.support le,
      fun _ hx => Q.width_sum hx,?_,Q.partition b h hs hc scale extra (fun v => (hb v).1)
        bound many⟩⟩⟩
  intro v
  rw [row_count]
  linarith only [Nat.mul_le_mul_left (500*s) (gap v),bound,Nat.zero_le (s*s*Q.W.card)]

theorem build_layouts (h : Loom X Y R s n d) (hr : 1 ≤ R) (hs : 1 ≤ s)
    (hn : d ≤ n) (hc : C = 1000*R) (hD : D = replication R s) :
    ∃ K : ℕ, ∀ k ≥ K, HasLayout (substFamily X (whole D)) (substFamily Y (singletons D))
      D (D*R) s k := by
  let M := 100*C*(3*s)*(C+1)
  have cp : 16 ≤ C := by omega
  have mp : 0 < M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have eq : D = 10^6*s*C*M := by rw [hD]; unfold replication M; rw [hc]; ring
  have p : 0 < s*C*M := Nat.mul_pos (Nat.mul_pos hs (by omega)) mp
  have scale : 32*(1000*s)*(M*C) < D*R := by
    linarith only [Nat.le_mul_of_pos_right D hr,eq,p]
  have extra : M ≤ D/2 := by
    have a := Nat.le_mul_of_pos_left M (show 0 < s*C from Nat.mul_pos hs (by omega))
    have b : 2*M ≤ D := by linarith only [a,eq,mp]
    omega
  have dp : 0 < D := by omega
  let : NeZero D := ⟨by omega⟩
  have lp := product h (serial (D := D)) hr hs dp le_rfl hn
  rw [mul_comm R,mul_one,mul_one,mul_one] at lp
  obtain ⟨y,hy,_⟩ := h.right.support (Classical.choice ‹Nonempty B›)
  refine ⟨max (D*R*C) (threshold (Fintype.card (B × Fin D)) C (D*R) R s),?_⟩
  intro k hk
  obtain ⟨Q⟩ := Menu.quotas h hy hr dp hc ((le_max_left _ _).trans hk)
  exact construct lp Q hs (Nat.mul_pos dp hr) (Nat.le_mul_of_pos_left R dp) cp
    scale extra ((le_max_right _ _).trans hk)

set_option exponentiation.threshold 301 in
theorem layouts : LayoutGoal := by
  intro A ia na F G h
  exact build_layouts h (by decide) (by decide) (by decide) rfl rfl
end Biclique
