module
public import Equal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace OrderGap
open Filter Topology
variable {ι : Type} {n h k : ℕ}

abbrev Near := 𝓝[>] (0 : ℝ)

theorem positive_near : ∀ᶠ t in Near, 0 < t := self_mem_nhdsWithin

theorem nearSign {g : ℝ → ℝ} (hg : Continuous g) (ne : g 0 ≠ 0) :
    ∀ᶠ t in Near, S (g t) (g 0) := by
  have tend : Tendsto g Near (𝓝 (g 0)) := hg.continuousAt.mono_left nhdsWithin_le_nhds
  rcases ne.lt_or_gt with hn | hp
  · exact (tend.eventually (eventually_lt_nhds hn)).mono fun _ h => S.of_neg h hn
  exact (tend.eventually (eventually_gt_nhds hp)).mono fun _ h => S.of_pos h hp

theorem nearDet {a b c : ℝ → Point} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (ne : det (a 0) (b 0) (c 0) ≠ 0) :
    ∀ᶠ t in Near, S (det (a t) (b t) (c t)) (det (a 0) (b 0) (c 0)) :=
  nearSign (by unfold det; fun_prop) ne

theorem nearPos {a b c : ℝ → Point} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (pos : 0 < det (a 0) (b 0) (c 0)) : ∀ᶠ t in Near, 0 < det (a t) (b t) (c t) :=
  (nearDet ha hb hc pos.ne').mono fun _ s => s.1.mpr pos

def GP (p : ι → Point) : Prop :=
  ∀ i j l, i ≠ j → i ≠ l → j ≠ l → det (p i) (p j) (p l) ≠ 0

theorem S.nz {x y : ℝ} (h : S x y) (hy : y ≠ 0) : x ≠ 0 := by
  rcases hy.lt_or_gt with a|a
  · exact (h.2.mpr a).ne
  exact (h.1.mpr a).ne'

def keep (p q : ι → Point) := ∀ i j l, det (q i) (q j) (q l) ≠ 0 →
  S (det (p i) (p j) (p l)) (det (q i) (q j) (q l))

theorem nearKeep [Finite ι] (p : ℝ → ι → Point) (hp : ∀ i, Continuous fun t => p t i) :
    ∀ᶠ t in Near, keep (p t) (p 0) := by
  unfold keep
  simp only [eventually_all]
  exact fun i j l h => nearDet (hp i) (hp j) (hp l) h

theorem sign_of_keep {p q : ι → Point} (h : keep p q) (g : GP q) (i j l : ι) :
    S (det (p i) (p j) (p l)) (det (q i) (q j) (q l)) := by
  by_cases a : i = j
  · subst j; simp [det,S]
  by_cases b : i = l
  · subst l; simp [det,S]
  by_cases c : j = l
  · subst l; simp [det,S,mul_comm]
  exact h _ _ _ (g i j l a b c)

def lerp (a b : Point) (t : ℝ) : Point :=
  (a.1+t*(b.1-a.1), a.2+t*(b.2-a.2))

@[simp] theorem lerp_zero (a b : Point) : lerp a b 0 = a := by simp [lerp]
@[simp] theorem lerp_self (a : Point) (t : ℝ) : lerp a a t = a := by simp [lerp]

theorem quad_nonzero {a b c : ℝ} (h : a+b+c ≠ 0) :
    ∀ᶠ t in Near, a+t*(b+t*c) ≠ 0 := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      simp only [zero_add] at h ⊢
      exact positive_near.mono fun _ ht => mul_ne_zero ht.ne' (mul_ne_zero ht.ne' h)
    have near := nearSign (g := fun t => b+t*c) (by fun_prop) (by simpa)
    filter_upwards [near, positive_near] with t hs ht
    rw [zero_add]
    exact mul_ne_zero ht.ne' (hs.nz (by simpa))
  exact (nearSign (g := fun t => a+t*(b+t*c)) (by fun_prop) (by simpa)).mono
    fun t hs => hs.nz (by simpa)

theorem generic_move [Finite ι] (p q : ι → Point) (hq : GP q) :
    ∀ᶠ t in Near, GP (fun i => lerp (p i) (q i) t) := by
  unfold GP
  simp only [eventually_all]
  intro i j l a b c
  let x := det (p i) (p j) (p l)
  let z := det (q i - p i) (q j - p j) (q l - p l)
  let y := det (q i) (q j) (q l) - x - z
  have h : x+y+z ≠ 0 := by unfold y; convert hq i j l a b c using 2; ring
  filter_upwards [quad_nonzero h] with t ht
  convert ht using 2
  simp only [x,y,z,det,lerp,Prod.fst_sub,Prod.snd_sub]
  ring

theorem cubic_gp (t : ι → ℝ) (inj : Function.Injective t)
    (sum : ∀ i j l, t i + t j + t l ≠ 0) : GP (fun i => cubic (t i)) := by
  intro i j l a b c
  rw [cubic_det]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (inj.ne a.symm))
    (sub_ne_zero.mpr (inj.ne b.symm))) (sub_ne_zero.mpr (inj.ne c.symm))) (sum i j l)

theorem simple_of_gp {p : Drawing n} (hn : 3 ≤ n) (hp : GP p) : Simple p := by
  refine ⟨?_,hp⟩
  intro i j h
  by_contra ne
  have aux : ∃ l, i ≠ l ∧ j ≠ l := by
    by_contra! bad
    have sub : (Finset.univ : Finset (Fin n)) ⊆ {i,j} := by
      intro l _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_iff_not_imp_left.mpr fun h => (bad l (Ne.symm h)).symm
    have h1 := (Finset.card_le_card sub).trans (Finset.card_insert_le i {j})
    simp at h1
    omega
  obtain ⟨l,a,b⟩ := aux
  apply hp i j l ne a b
  simp [h, det]

theorem simple_near (hn : 3 ≤ n) (p : Drawing n) : ∃ q, Simple q ∧ keep q p := by
  let u := fun i : Fin n => (i.val : ℝ) + 1
  have hu : Function.Injective u := by
    intro i j e
    simp [u] at e
    exact Fin.ext e
  have pos (i : Fin n) : 0 < u i := by unfold u; positivity
  have gp := cubic_gp u hu (fun i j l => (add_pos (add_pos (pos i) (pos j)) (pos l)).ne')
  let P := fun t i => lerp (p i) (cubic (u i)) t
  have h := nearKeep P (by intro i; unfold P lerp; fun_prop)
  have z : P 0 = p := by funext i; simp [P]
  rw [z] at h
  obtain ⟨t, ht, hk⟩ := ((generic_move p _ gp).and h).exists
  exact ⟨P t, simple_of_gp hn ht, hk⟩

theorem nearClear {v : Fin k → Fin 3 → Fin h} (f : ℝ → Flag h k)
    (hc : ∀ i, Continuous fun t => atSlot (f t) i)
    {i : Fin k} {a b : Slot h k} (cl : Clear v (f 0) i a b) :
    ∀ᶠ t in Near, Clear v (f t) i a b := by
  have hk := nearKeep (fun t => atSlot (f t)) hc
  filter_upwards [hk] with t ht
  have s := ht a b (.inr i) cl.1
  exact ⟨s.nz cl.1, fun l =>
    ((ht a b (.inl (v i l)) ((cl.2 l).nz cl.1)).trans (cl.2 l)).trans s.symm⟩

theorem nearProtected {v : Fin k → Fin 3 → Fin h} (f : ℝ → Flag h k)
    (hc : ∀ i, Continuous fun t => atSlot (f t) i) (hf : Protected v (f 0)) :
    ∀ᶠ t in Near, Protected v (f t) := by
  have h1 : ∀ᶠ t in Near, ∀ i j, i ≠ j → ∀ a, Clear v (f t) i (.inr j) (.inl a) ∨
      Clear v (f t) j (.inr i) (.inl a) := by
    simp only [eventually_all]
    intro i j ne a
    rcases hf.anchor i j ne a with h|h
    · exact (nearClear f hc h).mono fun _ => Or.inl
    exact (nearClear f hc h).mono fun _ => Or.inr
  have h2 : ∀ᶠ t in Near, ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      Clear v (f t) i (.inr j) (.inr l) := by
    simp only [eventually_all]
    exact fun i j l a b c => nearClear f hc (hf.sites i j l a b c)
  filter_upwards [h1,h2,nearKeep (fun t => atSlot (f t)) hc] with t ha hb hk
  have pos (a b c : Slot h k) (h : 0 < det (atSlot (f 0) a) (atSlot (f 0) b) (atSlot (f 0) c)) :=
    (hk a b c h.ne').1.mpr h
  refine ⟨?_,ha,hb,?_⟩
  · intro i
    obtain ⟨a,b,c,d⟩ := hf.inner i
    exact ⟨pos (.inl _) (.inl _) (.inl _) a, pos (.inl _) (.inl _) (.inr _) b,
      pos (.inl _) (.inl _) (.inr _) c, pos (.inl _) (.inl _) (.inr _) d⟩
  intro i j l a b c
  rcases hf.uniform i j l a b c with h|h
  · exact Or.inl fun x y => pos (.inr _) (.inl _) (.inl _) (h x y)
  exact Or.inr fun x y => pos (.inr _) (.inl _) (.inl _) (h x y)

end OrderGap
