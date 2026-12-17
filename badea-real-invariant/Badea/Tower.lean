module

public import Badea.Link
public import Badea.StageTransfer

@[expose] public section
open IspMinimal Polynomial Filter Topology
noncomputable section
namespace Badea

def half (n : ℕ) := (1/2 : ℝ)^n
theorem half_pos (n : ℕ) : 0 < half n := by unfold half; positivity
theorem half_small (n : ℕ) : half n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem half_zero : Tendsto half atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

structure Record where
  b : Block
  cap : ℝ
  hc : 0 < cap
  old : Finset ℂ[X]

def net (n : ℕ) (b : Block) := (test_net b (half n) (half_pos n)).choose
def rate (n : ℕ) (r : Record) := min (min r.cap 1) (half n ^ r.b.q)
theorem rate_pos (n : ℕ) (r : Record) : 0 < rate n r :=
  lt_min (lt_min r.hc one_pos) (pow_pos (half_pos n) _)

open Classical in
def listAt (n : ℕ) (r : Record) : Finset ℂ[X] :=
  insert 1 (insert (C Complex.I) (insert (mono 1 r.b.q)
    (r.old ∪ (net n r.b).image (fun p => X*p))))

def budget (n : ℕ) (r : Record) := half (n+1) * rate n r
def advance (h : canStep) (n : ℕ) (r : Record) :=
  Classical.choice (h r.b (n:ℝ) (budget n r) (listAt n r)
    (mul_pos (half_pos _) (rate_pos _ _)))

open Classical in
def successor (h : canStep) (n : ℕ) (r : Record) : Record :=
  let s := advance h n r
  ⟨s.1, min (rate n r) (s.2.μ/32),
    lt_min (rate_pos n r) (div_pos s.2.positive (by norm_num)),
    insert (mono s.2.a (2*r.b.q)) (listAt n r)⟩

private theorem zsmall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖(0 : E →L[ℝ] E)‖ < 1 := by simp

theorem initial : ∃ b : Block, b.q = 1 := by
  let g : Geometry ℂ := ⟨ℂ, LinearMap.id, Function.injective_id⟩
  refine ⟨⟨ℂ,g,0,1,le_rfl,?_,by rw [map_zero]; exact zsmall⟩,rfl⟩
  exact isBlock_of_cyclic (x0 := (1 : ℂ)) (by simp) (by simp)
    (fun x => ⟨C x, by rw [aeval_C, Algebra.algebraMap_eq_smul_one]; simp⟩)

def records (h : canStep) : ℕ → Record :=
  Nat.rec ⟨initial.choose,1,one_pos,∅⟩ (successor h)

variable (h : canStep)
def stage (n : ℕ) := (records h n).b
def loss (n : ℕ) := budget n (records h n)
def tracked (n : ℕ) := listAt n (records h n)
def edge (n : ℕ) : Link (stage h n) (stage h (n+1)) (n:ℝ) (loss h n) (tracked h n) :=
  (advance h n (records h n)).2

theorem tracks_mono : Monotone (tracked h) := by
  classical
  apply monotone_nat_of_le_succ
  intro n p hp
  have ho : p ∈ (records h (n+1)).old := Finset.mem_insert_of_mem hp
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ ho)))

theorem tracks_const (n : ℕ) : 1 ∈ tracked h n ∧ C Complex.I ∈ tracked h n := by
  classical
  simp [tracked,listAt]

theorem tracks_power (k n : ℕ) (hk : k ≤ n) : mono 1 (stage h k).q ∈ tracked h n := by
  apply tracks_mono h hk
  classical
  simp [stage,tracked,listAt]

theorem tracks_net (k n : ℕ) (hk : k ≤ n) (p : ℂ[X]) (hp : p ∈ net k (stage h k)) :
    X*p ∈ tracked h n := by
  apply tracks_mono h hk
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))))

theorem tracks_real (k n : ℕ) (hk : k+1 ≤ n) :
    mono (edge h k).a (2*(stage h k).q) ∈ tracked h n := by
  apply tracks_mono h hk
  classical
  have ho : mono (edge h k).a (2*(stage h k).q) ∈ (records h (k+1)).old :=
    Finset.mem_insert_self _ _
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ ho)))

theorem rate_anti : Antitone (fun n => rate n (records h n)) := by
  apply antitone_nat_of_succ_le
  intro n
  have hc : (records h (n+1)).cap ≤ rate n (records h n) := min_le_left _ _
  exact (min_le_left _ _).trans ((min_le_left _ _).trans hc)

theorem loss_pos (n : ℕ) : 0 < loss h n := mul_pos (half_pos _) (rate_pos _ _)

theorem loss_le (n : ℕ) : loss h n ≤ half (n+1) :=
  mul_le_of_le_one_right (half_pos _).le ((min_le_left _ _).trans (min_le_right _ _))

theorem loss_fast (k n : ℕ) (hk : k ≤ n) :
    loss h n ≤ half (n+1) * (half k ^ (stage h k).q) :=
  mul_le_mul_of_nonneg_left ((rate_anti h hk).trans (min_le_right _ _)) (half_pos _).le

theorem half_sum (k : ℕ) : HasSum (fun n => half (n+k+1)) (half k) := by
  have ha := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right
    (half (k+1))
  have he : (1 - (1/2:ℝ))⁻¹ * half (k+1) = half k := by unfold half; rw [pow_succ]; ring
  rw [he] at ha
  simpa only [half, Nat.add_assoc, pow_add] using ha

theorem loss_sum : Summable (loss h) :=
  ((half_sum 0).summable).of_nonneg_of_le (fun n => (loss_pos h n).le) (loss_le h)

theorem loss_tail (k : ℕ) : (∑' n, loss h (n+k)) ≤ half k :=
  (((summable_nat_add_iff k).mpr (loss_sum h)).tsum_le_tsum
    (fun n => loss_le h (n+k)) (half_sum k).summable).trans_eq (half_sum k).tsum_eq

theorem loss_margin (k : ℕ) : (∑' n, loss h (n+(k+1))) ≤ (edge h k).μ / 32 := by
  have hp := div_pos (edge h k).positive (by norm_num : (0:ℝ) < 32)
  have ha := (half_sum (k+1)).mul_right ((edge h k).μ / 32)
  refine (((summable_nat_add_iff (k+1)).mpr (loss_sum h)).tsum_le_tsum
    (fun n => ?_) ha.summable).trans (ha.tsum_eq.le.trans (mul_le_of_le_one_left hp.le (half_small _)))
  apply mul_le_mul_of_nonneg_left _ (half_pos _).le
  refine (rate_anti h (Nat.le_add_left (k+1) n)).trans ?_
  have hc : (records h (k+1)).cap ≤ (edge h k).μ / 32 := min_le_right _ _
  exact (min_le_left _ _).trans ((min_le_left _ _).trans hc)

end Badea
