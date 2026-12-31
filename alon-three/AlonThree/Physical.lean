module

public import AlonThree.PhysicalTrial
public import AlonThree.PhysicalTail
public import AlonThree.AmplifyBounds

@[expose] public section

namespace AlonThree.Descent.Physical
open Finset Amplify Real
open scoped Classical
noncomputable section

variable {V Y Q X K C W : Type} {p q ρ Δ : ℝ}
    [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] [Fintype Q] [DecidableEq Q]
    [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq C]
    {G : SimpleGraph V} {s L loss : ℕ}

variable (S : Finset C) (D : ℕ) (col : X → Fin 3)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (t : Trial V p) (u : MixedTrial Y Q p q)
    (A : Finset t.Ω) (R : Finset u.Ω)

def overload {U : Type} [DecidableEq U] [Fintype U] (H : Finset U) (ρ : ℝ) :=
  univ.filter fun w : Fin D → U => (D:ℝ)*(ρ/2) < ((univ.filter fun i => w i ∈ H).card : ℝ)

theorem overload_mass {U : Type} [DecidableEq U] [Fintype U] (H : Finset U)
    (w : U → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hm : ∑ i ∈ H, w i ≤ ρ/4) :
    ∑ z ∈ overload D H ρ, weight (fun _ => w) z ≤ exp (-(D*(ρ/8)^2)) := by
  have h := upper_tail (fun _ : Fin D => w) (fun _ => hw) (fun _ => ht) (fun _ => H)
    (by linarith : 0 ≤ ρ/4) (by linarith) (by linarith : 0 ≤ ρ/8) (by linarith)
    (fun _ => hm) (overload D H ρ)
  rw [Fintype.card_fin,show ρ/4+2*(ρ/8)=ρ/2 by ring] at h
  exact h fun z hz => (mem_filter.mp hz).2.le

def event (ρ Δ : ℝ) : ListIndex C K → Finset (Sample D t u X)
  | .inl c => if c ∈ S then univ ×ˢ (overload D A ρ ×ˢ univ)
              else univ ×ˢ (univ ×ˢ overload D R ρ)
  | .inr (y,_) => (univ.filter fun w : X → Bool =>
      (colorList col y).card * (p+Δ/3) <
      (((colorList col y).filter fun x => w x = true).card : ℝ)) ×ˢ (univ ×ˢ univ)

theorem packet_mass (I : Finset (X → Bool)) (J : Finset (Fin D → t.Ω))
    (H : Finset (Fin D → u.Ω)) :
    ∑ w ∈ I ×ˢ (J ×ˢ H), (packet D hp hp' t u X).w w =
    (∑ i ∈ I, weight (fun _ => Trial.coin p) i) *
      ((∑ j ∈ J, weight (fun _ => t.w) j) * ∑ h ∈ H, weight (fun _ => u.w) h) := by
  change (∑ w ∈ I ×ˢ (J ×ˢ H), weight (fun _ => Trial.coin p) w.1 *
    (weight (fun _ => t.w) w.2.1 * weight (fun _ => u.w) w.2.2)) = _
  rw [sum_product, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_product,sum_mul]
  simp only [mul_sum]

omit [Fintype V] [Fintype Y] [Fintype Q] in
theorem spoiled_eq (w : ListIndex C K → Sample D t u X) (ρ Δ : ℝ) :
    spoiledLists col (erased D col t u w) (failed S D t u A R w) ρ p Δ =
    univ.filter fun l => w l ∈ event S D col t u A R ρ Δ l := by
  ext l
  unfold spoiledLists
  rw [mem_filter,mem_filter]
  rcases l with c|⟨y,j⟩
  · have he (i : Fin D) : (c,i) ∈ failed S D t u A R w ↔
        hits S D t u A R c (w (.inl c)) i :=
      mem_filter.trans (and_iff_right (mem_univ _))
    by_cases hc : c ∈ S <;> simp [he,hits,event,overload,hc]
  · have eq : ((colorList col y).filter fun x => (j,x) ∈ erased D col t u w) =
        ((colorList col y).filter fun x => (w (.inr (y,j))).1 x = true) := by
      refine filter_congr fun x hx => ?_
      simp [erased, (mem_filter.mp hx).2]
    simp [eq,event]

omit [Fintype C] [Fintype K] [DecidableEq K] in
theorem event_mass (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hd : 0 ≤ Δ) (hd' : Δ ≤ 1)
    (ht : ∑ i ∈ A, t.w i ≤ ρ/4) (hu : ∑ i ∈ R, u.w i ≤ ρ/4)
    {b : ℝ} (hb : b ≤ D*(ρ/8)^2) (hc : ∀ y, b ≤ (colorList col y).card*(Δ/6)^2)
    (l : ListIndex C K) :
    ∑ w ∈ event S D col t u A R ρ Δ l, (packet D hp hp' t u X).w w ≤ exp (-b) := by
  have h1 := weight_total (fun _ : X => Trial.coin_total p)
  have h2 := weight_total (fun _ : Fin D => t.total)
  have h3 := weight_total (fun _ : Fin D => u.total)
  rcases l with c|⟨y,j⟩
  · by_cases h : c ∈ S
    · rw [event, ite_eq_left h, packet_mass,h1,h3,one_mul,mul_one]
      exact (overload_mass D A t.w t.nonneg t.total hr hr' ht).trans
        (exp_le_exp.mpr (neg_le_neg hb))
    · rw [event, ite_eq_right h, packet_mass,h1,h2,one_mul,one_mul]
      exact (overload_mass D R u.w u.nonneg u.total hr hr' hu).trans
        (exp_le_exp.mpr (neg_le_neg hb))
  · rw [event,packet_mass,h2,h3,mul_one,mul_one]
    refine le_trans (color_tail hp hp' (by linarith : 0 ≤ Δ/6)
      (by linarith) (colorList col y) _ ?_) (exp_le_exp.mpr (neg_le_neg (hc y)))
    intro i hi
    rw [show 2*(Δ/6) = Δ/3 by ring]
    exact (mem_filter.mp hi).2.le

include hp hp' in
/-- Physical losses, independent of all choice of permutations. The
exceptional sets A and R are allowed to overestimate actual failures. -/
theorem exists_trial (B : Block V G s L loss) (inner : Frame Y Q W)
    (e : Frame.Site Y Q W ≃ V) {s₀ L₀ : ℕ}
    (safe : ∀ i ∉ A, ¬ B.bad (t.erased i))
    (safe' : ∀ i ∉ R, ∀ J : Finset V, J.card ≤ 2*L →
      ∃ (Ey : Finset Y) (Dq : Finset Q), inner.Success s₀ L₀ s Ey Dq ∧
        (∀ y, y ∈ u.sites i ∨ e (.inl y) ∈ J → y ∈ Ey) ∧
        ∀ a, a ∈ u.slots i ∨ (∃ v, e (.inr ⟨a,v⟩) ∈ J) → a ∈ Dq)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hd : 0 ≤ Δ) (hd' : Δ ≤ 1)
    (ht : ∑ i ∈ A, t.w i ≤ ρ/4) (hu : ∑ i ∈ R, u.w i ≤ ρ/4)
    {n N : ℝ} {v τ s' z r : ℕ}
    (hb : N / 2^(v^2) ≤ D*(ρ/8)^2)
    (hc : ∀ y, N / 2^(v^2) ≤ (colorList col y).card*(Δ/6)^2)
    (hv : 1 ≤ v) (hn : n ≤ 2^(τ+1) * N) (hn₀ : 0 ≤ n)
    (hN : 2^(1001*v^2 + 2*r + 3) ≤ N)
    (hk : (Fintype.card (ListIndex C K) : ℝ) ≤ 2^(τ + 2*r + 2)) :
    ∃ a : Physical B inner e S D K X s₀ L₀ p q,
      (∑ i with 2^(τ-1000*v^2) ≤ (spoiledLists col (a.Zbad i) (a.Pbad i) ρ p Δ).card,
        a.trial.w i) ≤ exp (-(2 * (n / 2^(nextZ v s' z)))) := by
  refine ⟨build S D col hp hp' t u B inner e A R safe safe' K,?_⟩
  let w := packet D hp hp' t u X
  have h := physical_spoil (s := s') (z := z) (fun _ : ListIndex C K => w.w)
    (fun _ => w.nonneg) (fun _ => w.total) (event S D col t u A R ρ Δ)
    (event_mass S D col hp hp' t u A R hr hr' hd hd' ht hu hb hc) hv hn hn₀ hN hk
  change (∑ i : ListIndex C K → Sample D t u X with 2^(τ-1000*v^2) ≤
    (spoiledLists col (erased D col t u i) (failed S D t u A R i) ρ p Δ).card,
    weight (fun _ => w.w) i) ≤ _
  simp_rw [spoiled_eq]
  exact h

end
end AlonThree.Descent.Physical
