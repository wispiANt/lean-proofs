module
public import FractionalLooms.Product

@[expose] public section
namespace Loom
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {F H : Family X} {G I : Family Y} {a c : ℕ} {p q : ℝ}

/- The cheapest inner edge converts a cover bound into a homogeneous inequality. -/
omit [DecidableEq Y] in
theorem cheapest (h : Lower G q) (hg : G.Nonempty) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) :
    ∃ e ∈ G, q * (∑ y ∈ e, w y) ≤ ∑ y, w y := by
  classical
  let t := univ.filter fun e => e ∈ G
  obtain ⟨u,hu⟩ := hg
  obtain ⟨e,he,hm⟩ := exists_min_image t (fun e => ∑ y ∈ e, w y)
    ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  refine ⟨e,(mem_filter.mp he).2,?_⟩
  rcases (sum_nonneg (s := e) fun y _ => hw y).eq_or_lt with h0|hp
  · rw [← h0,mul_zero]; exact sum_nonneg fun y _ => hw y
  · apply (le_div_iff₀ hp).mp
    rw [sum_div]
    apply h _ (fun y => div_nonneg (hw y) hp.le)
    intro f hf
    rw [← sum_div,le_div_iff₀ hp,one_mul]
    exact hm f (mem_filter.mpr ⟨mem_univ _,hf⟩)

theorem multiply_lower (hf : Lower F p) (hg : Lower G q) (hn : G.Nonempty) (hq : 0 ≤ q) :
    Lower (substFamily F G) (p*q) := by
  intro w hw hc
  choose f hmem hcost using fun x => cheapest hg hn (fun y => w (x,y)) (fun y => hw _)
  have h : p ≤ ∑ x, ∑ y ∈ f x, w (x,y) := by
    apply hf _ (fun _ => sum_nonneg fun _ _ => hw _)
    intro e he
    rw [← assemble_sum]
    exact hc _ ⟨e,he,f,fun x _ => hmem x,rfl⟩
  rw [mul_comm,Fintype.sum_prod_type]
  apply (mul_le_mul_of_nonneg_left h hq).trans
  rw [mul_sum]
  exact sum_le_sum fun x _ => hcost x

theorem multiply_exact {w : X → ℝ} {v : Y → ℝ} (h : Exact F w) (g : Exact G v) :
    Exact (substFamily F G) (fun z => w z.1 * v z.2) := by
  rintro _ ⟨e,he,f,hf,rfl⟩
  rw [assemble_sum, ← h e he]
  apply sum_congr rfl
  intro x hx
  simp only [← mul_sum,g _ (hf x hx),mul_one]

theorem complete_result (h : IsLoom F H a) (hf : F.Nonempty) (hh : H.Nonempty)
    (hj : ∀ s, Hits (F ∪ H) s → 2*a-1 ≤ s.card)
    (hw : ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = p ∧ Exact (F ∪ H) w)
    (lf : Lower F p) (lh : Lower H p) : Result F H a (2*a-1) p := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨u,hu⟩ := hh
  exact ⟨h,⟨⟨u,(h.left.closed _).mp hu⟩,h.left.lower⟩,
    ⟨⟨e,(h.right.closed _).mp he⟩,h.right.lower⟩,
    ⟨joint_attain h he hu,hj⟩,hw,lf,lh,fun w hw' hc => lf w hw' fun t ht => hc t (.inl ht)⟩

theorem multiply (h : Result F H a (2*a-1) p) (g : Result G I c (2*c-1) q) :
    Result (substFamily F G) (substFamily H I) (a*c) (2*(a*c)-1) (p*q) := by
  obtain ⟨e,he⟩ := h.minB.1
  obtain ⟨u,hu⟩ := h.minA.1
  obtain ⟨d,hd⟩ := g.minB.1
  obtain ⟨t,ht⟩ := g.minA.1
  have hd' := (g.loom.right.closed _).mpr hd
  have ht' := (g.loom.left.closed _).mpr ht
  obtain ⟨w,hw,hp,ew⟩ := h.witness
  obtain ⟨v,hv,hq,ev⟩ := g.witness
  have hq' : 0 ≤ q := hq ▸ sum_nonneg fun y _ => hv y
  refine complete_result (product_loom h.loom g.loom)
    ⟨_,e,(h.loom.right.closed _).mpr he,fun _ => d,fun _ _ => hd',rfl⟩
    ⟨_,u,(h.loom.left.closed _).mpr hu,fun _ => t,fun _ _ => ht',rfl⟩
    (joint_product h.loom g.loom h.joint g.joint) ?_
    (multiply_lower h.fracA g.fracA ⟨_,hd'⟩ hq')
    (multiply_lower h.fracB g.fracB ⟨_,ht'⟩ hq')
  refine ⟨fun z => w z.1 * v z.2,fun _ => mul_nonneg (hw _) (hv _),?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum,hq,← sum_mul,hp]
  · rintro b (hb|hb)
    · exact multiply_exact (F := F) (G := G) (w := w) (v := v)
        (fun _ hx => ew _ (.inl hx)) (fun _ hy => ev _ (.inl hy)) b hb
    · exact multiply_exact (F := H) (G := I) (w := w) (v := v)
        (fun _ hx => ew _ (.inr hx)) (fun _ hy => ev _ (.inr hy)) b hb
end Loom
