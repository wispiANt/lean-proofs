module

public import KSRectLabels
public import KSRandom

@[expose] public section

/-! Splitting the Bernoulli edge array into outside, first exposure,
second exposure and the internal rectangle. -/
namespace KSRect
open KS KSRandom KSAttachment Finset
noncomputable section

section Project
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def proj (f : W ↪ V) (z : Finset V) := univ.filter fun w => f w ∈ z

theorem proj_mass (p : ℝ) (f : W ↪ V) (s : Finset W) :
    mass p (fun z => proj f z = s) = weight p s := by
  have e : (fun z => proj f z = s) = cylinder (s.map f) ((univ \ s).map f) := by
    funext z
    apply propext
    constructor
    · rintro rfl
      constructor
      · intro x hx
        obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hw).2
      · apply disjoint_left.mpr
        intro x hx hz
        obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
        exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _,hz⟩)
    · rintro ⟨hs,hd⟩
      ext w
      simp only [proj,mem_filter,mem_univ,true_and]
      refine ⟨fun h => ?_,fun h => hs (mem_map.mpr ⟨w,h,rfl⟩)⟩
      by_contra hw
      exact disjoint_left.mp hd (mem_map.mpr ⟨w,mem_sdiff.mpr ⟨mem_univ _,hw⟩,rfl⟩) h
  have d : Disjoint (s.map f) ((univ \ s).map f) := by
    apply disjoint_left.mpr
    intro x hx hz
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,eq⟩ := mem_map.mp hz
    exact (mem_sdiff.mp hv).2 (f.injective eq ▸ hw)
  rw [e,cyl _ _ d]
  simp [weight]

theorem proj_avg (p : ℝ) (f : W ↪ V) (g : Finset W → ℝ) :
    avg p (fun z => g (proj f z)) = avg p g := by
  classical
  calc
    _ = avg p (fun z => ∑ s : Finset W, ind (proj f z = s) * g s) := by
      apply avg_congr
      intro z
      simp [ind]
    _ = _ := by
      rw [avg_sum]
      apply sum_congr rfl
      intro s _
      rw [avg_mul_right,avg_ind,proj_mass]
end Project

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  (S : Finset L) (A : Finset R)

def slotMap : Slots S A ↪ L × R where
  toFun y := (y.1.val,y.2.val)
  inj' := by
    rintro ⟨i,j⟩ ⟨a,b⟩ eq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))

def edges (z : Finset (L × R)) (i : L) (j : R) := (i,j) ∈ z

def join (o z t u : Finset (L × R)) :=
  mix (S ×ˢ A) (mix (S ×ˢ (univ \ A)) (mix ((univ \ S) ×ˢ A) o z) t) u

theorem edge_join (o z t u : Finset (L × R)) (i : L) (j : R) :
    edges (join S A o z t u) i j ↔
      if i ∈ S then (if j ∈ A then edges u i j else edges t i j)
      else (if j ∈ A then edges z i j else edges o i j) := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ A <;> simp [edges,join,hi,hj]

theorem avg_join (p : ℝ) (g : Finset (L × R) → ℝ) :
    avg p g = avg p (fun o => avg p (fun z =>
      avg p (fun t => avg p (fun u => g (join S A o z t u))))) := by
  unfold join
  let h := fun r => avg p (fun u => g (mix (S ×ˢ A) r u))
  let f := fun w => avg p (fun t => h (mix (S ×ˢ (univ \ A)) w t))
  change avg p g = avg p (fun o => avg p (fun z => f (mix ((univ \ S) ×ˢ A) o z)))
  rw [resample p _ f]
  unfold f
  rw [resample p _ h]
  unfold h
  rw [resample]

theorem outside_join (o z t u : Finset (L × R)) :
    outside (edges (join S A o z t u)) S A = outside (edges o) S A := by
  funext i j
  apply propext
  unfold outside
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ A <;> simp [edge_join,hi,hj]

theorem first_join (o z t u : Finset (L × R)) :
    firstSample (edges (join S A o z t u)) S A = proj (slotMap S A) z := by
  ext x
  classical
  unfold firstSample proj
  rw [mem_filter,mem_filter]
  simp only [mem_univ,true_and]
  change edges (join S A o z t u) x.1.val x.2.val ↔ edges z x.1.val x.2.val
  simp [edge_join,x.1.property,x.2.property]

theorem internal_join (o z t u : Finset (L × R))
    (h : Internal (edges (join S A o z t u)) S A) : Internal (edges u) S A := by
  constructor
  · intro i hi
    obtain ⟨v,hv,w,hw,ne,ev,ew⟩ := h.1 i hi
    exact ⟨v,hv,w,hw,ne,by simpa [edge_join,hi,hv] using ev,
      by simpa [edge_join,hi,hw] using ew⟩
  · intro j hj
    obtain ⟨v,hv,w,hw,ne,ev,ew⟩ := h.2 j hj
    exact ⟨v,hv,w,hw,ne,by simpa [edge_join,hj,hv] using ev,
      by simpa [edge_join,hj,hw] using ew⟩

theorem completes_join (o z t u : Finset (L × R)) (m : ℕ)
    (h : completes S A (outside (edges (join S A o z t u)) S A) m
      (firstSample (edges (join S A o z t u)) S A) (sample (edges (join S A o z t u)))) :
    completes S A (outside (edges o) S A) m (proj (slotMap S A) z) t := by
  classical
  rw [outside_join,first_join] at h
  obtain ⟨E,H,k,p,h,w,e,d,f,g⟩ := h
  refine ⟨E,H,k,p,h,w,e,d,f,?_⟩
  intro i hi j hj
  have eq : ((i,j) ∈ sample (edges (join S A o z t u))) ↔ (i,j) ∈ t := by
    rw [sample,mem_filter]
    simp only [mem_univ,true_and]
    change edges (join S A o z t u) i j ↔ edges t i j
    simp [edge_join,hi,hj]
  exact eq.symm.trans (g i hi j hj)

variable {p : ℝ}

private theorem nonneg_mass {V : Type} [Fintype V] [DecidableEq V]
    (hp : 0 ≤ p) (hq : p ≤ 1) (F : Finset V → Prop) : 0 ≤ mass p F := by
  rw [← avg_ind]
  simpa using avg_mono hp hq (f := fun _ => 0) (g := fun s => ind (F s))
    (fun s => (ind_bounds _).1)

/-- The outside graph and the two exposure stages contribute one factor.
This statement charges the separate internal probability as well. The
outside bound only needs to be proved for graphs on the event P. -/
theorem split_bound (hp : 0 ≤ p) (hq : p ≤ 1) (P : Finset (L × R) → Prop)
    (m : ℕ) (x : ℝ)
    (internal : ∀ z, P z → Internal (edges z) S A)
    (complete : ∀ z, P z → completes S A (outside (edges z) S A) m
      (firstSample (edges z) S A) (sample (edges z)))
    (bound : ∀ z, P z →
      (∑ s ∈ (univ : Finset (Slots S A)).powerset,
        weight p s * mass p (completes S A (outside (edges z) S A) m s)) ≤ Real.exp x) :
    mass p P ≤ mass p (fun u => Internal (edges u) S A) * Real.exp x := by
  classical
  let J := fun u => Internal (edges u) S A
  have pos := nonneg_mass hp hq J
  rw [← avg_ind,avg_join S A p (fun z => ind (P z))]
  refine le_trans ?_ (avg_const (V := L × R) p _).le
  apply avg_mono hp hq
  intro o
  let Y := completes S A (outside (edges o) S A) m
  by_cases good : ∃ z t u, P (join S A o z t u)
  · obtain ⟨z₀,t₀,u₀,hg⟩ := good
    have est := bound _ hg
    rw [outside_join] at est
    have yy : avg p (fun s => mass p (Y s)) ≤ Real.exp x := by
      simpa [avg,Y] using est
    refine le_trans ?_ (mul_le_mul_of_nonneg_left yy pos)
    rw [← proj_avg p (slotMap S A),← avg_mul]
    apply avg_mono hp hq
    intro z
    rw [← avg_ind p (Y (proj (slotMap S A) z)),← avg_mul]
    apply avg_mono hp hq
    intro t
    rw [← avg_ind,← avg_mul_right]
    apply avg_mono hp hq
    intro u
    by_cases h : P (join S A o z t u)
    · have hj : J u := internal_join S A o z t u (internal _ h)
      have hy : Y (proj (slotMap S A) z) t := completes_join S A o z t u m (complete _ h)
      rw [ind_yes h,ind_yes hj,ind_yes hy,mul_one]
    · rw [ind_no h]
      exact mul_nonneg (ind_bounds _).1 (ind_bounds _).1
  · push Not at good
    have zero (z t u : Finset (L × R)) :
        ind (P (join S A o z t u)) = 0 := ind_no (good z t u)
    simp only [zero, avg_const]
    exact mul_nonneg pos (Real.exp_pos _).le

#print axioms split_bound
end
end KSRect
