module

public import Joined.Recover.StarGoal
public import Joined.Recover.StarSparseLink

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- Combine the two tracked statistics on a residual population with
one reserved point. The unconditioned missing fraction pays only the
probability of including the reserved point. -/
theorem star_residual_split {V : Finset ℕ} {y d : ℕ} {G : Finset ℕ → Prop}
    (hy : y ∈ V) (hd : 1 ≤ d) (hdV : d ≤ V.card)
    (η₀ η₁ q : ℝ) (hq : (d : ℝ)/V.card ≤ q)
    (h₀ : avg (V.erase y) d (ms (fun _ : Unit => G) ()) ≤ η₀)
    (h₁ : avg (V.erase y) (d-1) (fun A => ms (fun _ : Unit => G) () (insert y A)) ≤ η₁) :
    avg V d (ms (fun _ : Unit => G) ()) ≤ η₀+q ∧
    avg (V.erase y) (d-1) (fun A => ms (fun _ : Unit => G) () (insert y A)) ≤ η₁ := by
  let f := ms (fun _ : Unit => G) ()
  have hd0 : d-1+1=d := by omega
  have hdR : ((d-1 : ℕ) : ℝ)+1=d := by exact_mod_cast hd0
  have hs := avg_split (a := d-1) hy (by rwa [hd0]) f
  rw [hd0,hdR] at hs
  have hp : 0 ≤ (d : ℝ)/V.card := by positivity
  have hp' : (d : ℝ)/V.card ≤ 1 := by
    rw [div_le_one (by exact_mod_cast card_pos.mpr ⟨y,hy⟩)]
    exact_mod_cast hdV
  have hm0 : 0 ≤ avg (V.erase y) d f := avg_nonneg fun A _ _ => ms_nonneg _ _
  have hm1 : avg (V.erase y) (d-1) (fun A => f (insert y A)) ≤ 1 :=
    avg_le (by rw [card_erase_of_mem hy]; omega) (fun A _ _ => ms_le _ _)
  change avg V d f ≤ _ ∧ _
  refine ⟨?_,h₁⟩
  rw [hs]
  have hh := mul_le_mul_of_nonneg_left hm1 hp
  have hh' := mul_nonneg hp hm0
  change avg (V.erase y) d f ≤ η₀ at h₀
  nlinarith only [hh,hh',h₀,hq]

set_option maxHeartbeats 900000 in
/-- Translate two error bounds on the tracked statistics to the specific
inputs of the padded-cover contradiction. -/
theorem star_tracking_finishes (a : Parameters) (D : Family a.n)
    (hShift : Shifted D) (hAdm : Admissible a D)
    (ht : 1 ≤ a.t) (hn : a.n ≤ a.r*a.d)
    (P b z : ℕ) (hP : P+a.t+b=a.n) (hPpos : 0 < P)
    (hb : b+3 ≤ a.r) (hbt : b+2 < a.t) (hz : z ≤ 1) (hd : 1+z ≤ a.d)
    (A B : Fin (b+1) → Finset ℕ)
    (hA : ∀ i, starMirror a.n (A i) ∈ D)
    (hmarks : ∀ i, P+b-i.val ∈ A i)
    (hB : ∀ i, B i ⊆ (range P).erase (P-1) ∧ B i ⊆ A i ∧ (B i).card = a.d-1-z)
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hsize : a.d ≤ (range P \ univ.biUnion B).card)
    (q η₀ η₁ : ℝ) (hq : (a.d : ℝ)/(range P \ univ.biUnion B).card ≤ q)
    (hμ₀ : avg (((range P).erase (P-1)) \ univ.biUnion B) a.d
      (fun X => missingRow D (starMirror a.n X)) ≤ η₀)
    (hμ₁ : avg (((range P).erase (P-1)) \ univ.biUnion B) (a.d-1)
      (fun X => missingRow D (starMirror a.n (insert (P-1) X))) ≤ η₁)
    (hm : η₀+q ≤ 0.05) (hL : 6*(η₀+q) ≤ 1-η₁) : False := by
  let V := range P \ univ.biUnion B
  have hy : P-1 ∈ V := by
    refine mem_sdiff.mpr ⟨mem_range.mpr (by omega),?_⟩
    intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact notMem_erase _ _ ((hB i).1 hi)
  have he : V.erase (P-1) = ((range P).erase (P-1)) \ univ.biUnion B := by
    ext x
    simp only [V, mem_erase,mem_sdiff]
    tauto
  let G (X : Finset ℕ) := starMirror a.n X ∈ D
  have hG (X : Finset ℕ) : missingRow D (starMirror a.n X) = ms (fun _ : Unit => G) () X := by
    by_cases h : starMirror a.n X ∈ D <;> simp [missingRow,ms,G,h]
  simp_rw [hG] at hμ₀ hμ₁
  rw [← he] at hμ₀ hμ₁
  obtain ⟨h0,h1⟩ := star_residual_split hy (by omega : 1 ≤ a.d) hsize η₀ η₁ q hq hμ₀ hμ₁
  rw [show ms (fun _ : Unit => G) () = (fun X => missingRow D (starMirror a.n X)) from
    funext (fun X => (hG X).symm)] at h0
  simp_rw [← hG] at h1
  exact star_goal_contradiction a D hShift hAdm ht hn P b z hP hPpos hb hbt hz hd A B
    hA hmarks hB hdis hsize (h0.trans hm)
    ((mul_le_mul_of_nonneg_left h0 (by norm_num)).trans
      (hL.trans (sub_le_sub_left h1 1)))

end Window.Recover
