module
public import Critical.Recurrence
public import Critical.ScaledLimit
public import Critical.Table
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Real Filter Topology EF Finset CrossMany
namespace Critical.Lattice
variable {r k t : ℕ} {p : Fin r → ℝ} {C : Table r k}

abbrev Caps (r k : ℕ) := Fin r → PointSet k → ℤ
def coord : Entry → ℝ
  | .real c => c
  | _ => 0
def holes (A : Fin r → PointSet k) := k-(univ.biUnion A).card
def Tight (t : ℕ) (C : Table r k) (A : Fin r → PointSet k) :=
  holes A < t ∧ (∀ i, C i (A i) = .real (coord (C i (A i)))) ∧ ∑ i, coord (C i (A i)) = 0
def Allowed (t : ℕ) (C : Table r k) (b : Caps r k) :=
  ∀ A, Tight t C A → (t:ℤ)-holes A ≤ ∑ i, b i (A i)

def Aligned (p : Fin r → ℝ) (C : Table r k) (l : ℕ → ℕ) (a : ℕ → Caps r k) :=
  ∀ i A, Tendsto (fun n => l n*(1-p i)+√(l n)*coord (C i A)-a n i A) atTop (𝓝 0)

theorem aligned (p : Fin r → ℝ) (C : Table r k) :
    ∃ l a, Tendsto l atTop atTop ∧ Aligned p C l a := by
  obtain ⟨l,a,h,m⟩ := recurrence (fun v : Fin r × PointSet k => 1-p v.1)
    (fun v => coord (C v.1 v.2))
  exact ⟨l,fun n i A => a n (i,A),h,fun i A => m (i,A)⟩

variable {a : ℕ → Caps r k} {l : ℕ → ℕ} {b : Caps r k}

theorem cap_sum (hp : Parameters p) (hl : Tendsto l atTop atTop)
    (ha : Aligned p C l a) (hb : Allowed t C b) (A : Fin r → PointSet k)
    (u : holes A < t) (c : Fin r → ℝ) (hc : ∀ i, C i (A i) = .real (c i))
    (s : ∑ i, c i ≤ 0) :
    ∀ᶠ n in atTop, (∑ i, (a n i (A i)-b i (A i))) + t ≤ (l n:ℤ)+holes A := by
  have d := tendsto_finsetSum univ (fun i _ => ha i (A i))
  simp only [hc,coord,sum_sub_distrib,sum_add_distrib,← mul_sum,hp.critical,
    mul_one,sum_const_zero] at d
  have f := d.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))
  rcases s.eq_or_lt with z|z
  · have h := hb A ⟨u,by simp [hc,coord],by simpa only [hc,coord] using z⟩
    filter_upwards [f] with n hn
    rw [z,mul_zero,add_zero] at hn
    have e : (∑ i, a n i (A i)) < (l n:ℤ)+1 := by
      exact_mod_cast (show (∑ i, (a n i (A i):ℝ)) < (l n:ℝ)+1 by linarith)
    rw [sum_sub_distrib]
    omega
  have g : Tendsto (fun n => √(l n)*(-(∑ i, c i))) atTop atTop :=
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hl)).atTop_mul_const (neg_pos.mpr z)
  filter_upwards [f,g.eventually (eventually_gt_atTop ((t:ℝ)+1-∑ i, (b i (A i):ℝ)))] with n hn j
  rw [sum_sub_distrib]
  have e : (∑ i, a n i (A i))-(∑ i, b i (A i)) + t ≤ (l n:ℤ) := by
    exact_mod_cast (show (∑ i, (a n i (A i):ℝ))-(∑ i, (b i (A i):ℝ)) + t ≤ (l n:ℝ) by linarith)
  omega

def sectionAt (m : ℕ) (j : ℤ) : Entry → Family m
  | .neg => ∅
  | .pos => univ
  | .real _ => cutoff m j

def build (C : Table r k) (m : ℕ) (j : Caps r k) (i : Fin r) : Family (k+m) :=
  univ.filter fun X => tail k X ∈ sectionAt m (j i (head m X)) (C i (head m X))

theorem fiber_build (C : Table r k) (m : ℕ) (j : Caps r k) (i) (A : PointSet k) :
    fiber (dual (build C m j i)) A = sectionAt m (j i A) (C i A) := by
  ext B
  have h : head m (glue A B)ᶜ = A := by ext; simp [head]
  have u : tail k (glue A B)ᶜ = B := by ext; simp [tail]
  simp [build,h,u]

theorem build_cross (hp : Parameters p) (h : Feasible t C) (hl : Tendsto l atTop atTop)
    (ha : Aligned p C l a) (hb : Allowed t C b) :
    ∀ᶠ n in atTop, Cross t (build C (l n) (a n-b)) := by
  have w : ∀ᶠ n in atTop, ∀ A : Fin r → PointSet k, holes A < t →
      (∃ i, C i (A i) = .neg) ∨ ((∀ i, C i (A i) = .real (coord (C i (A i)))) ∧
      (∑ i, (a n i (A i)-b i (A i))) + t ≤ (l n:ℤ)+holes A) := by
    apply eventually_all.mpr
    intro A
    by_cases z : holes A < t
    · rcases h A z with g|⟨c,hc,s⟩
      · exact Eventually.of_forall fun _ _ => Or.inl g
      filter_upwards [cap_sum hp hl ha hb A z c hc s] with n hn
      exact fun _ => Or.inr ⟨by simp [hc,coord],hn⟩
    exact Eventually.of_forall fun _ v => (z v).elim
  filter_upwards [w] with n hn
  intro X hx
  let A := fun i => head (l n) (X i)
  let B := fun i => tail k (X i)
  have e : (univ.filter fun x => ∀ i, x ∈ X i) =
      (glue (univ.biUnion A) (univ.biUnion B))ᶜ := by
    rw [← glue_biUnion]
    simp only [A,B,omissions_split]
    ext; simp
  rw [e,card_compl,Fintype.card_fin,glue_card]
  have v := card_finset_fin_le (univ.biUnion B)
  have m := card_finset_fin_le (univ.biUnion A)
  have g (i) : B i ∈ sectionAt (l n) (a n i (A i)-b i (A i)) (C i (A i)) :=
    (mem_filter.mp (hx i)).2
  by_cases z : holes A < t
  · rcases hn A z with ⟨i,d⟩|⟨d,s⟩
    · specialize g i; rw [d] at g; exact False.elim (notMem_empty _ g)
    have j (i) : ((B i).card:ℤ) ≤ a n i (A i)-b i (A i) := by
      specialize g i
      rw [d i,sectionAt,cutoff,mem_filter] at g
      exact_mod_cast g.2
    have y : ((∑ i, (B i).card : ℕ):ℤ) ≤ ∑ i, (a n i (A i)-b i (A i)) := by
      push_cast; exact sum_le_sum (fun i _ => j i)
    have := card_biUnion_le (s := univ) (t := B)
    unfold holes at s
    omega
  unfold holes at z
  omega
end Critical.Lattice
