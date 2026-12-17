module
public import EvenHulls.CutsSmall
@[expose] public section
noncomputable section
namespace EvenHulls.Small
open Real

variable {m : ℕ}

def dir (m i : ℕ) := unit (i*(π/m))

lemma rel (hm : 4 ≤ m) {h i : ℕ} (hh : h < 2*m) (hi : i < 2*m) :
    ∃ u < 2*m, (i+u+1 = h ∨ i+u+1 = h + 2*m) ∧
      scale m * det (dir m i) (vertex m (radius m) 0 (-alpha m) h) = 2 * wave m u := by
  obtain ⟨u,hu,he⟩ : ∃ u < 2*m, i+u+1 = h ∨ i+u+1 = h + 2*m := by
    by_cases hlt : i < h
    · exact ⟨h-i-1,by omega,by omega⟩
    · exact ⟨h+2*m-i-1,by omega,by omega⟩
  refine ⟨u,hu,he,?_⟩
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have he' : sin (arg m u) = sin ((-alpha m + h*(π/m))-i*(π/m)) := by
    rcases he with he|he
    · rw [← he]
      congr 1
      push_cast
      unfold arg alpha
      ring
    · rw [show arg m u = ((-alpha m + h*(π/m))-i*(π/m)) + 2*π by
        have he' : (i:ℝ)+u+1=h+2*(m:ℝ) := by exact_mod_cast he
        unfold arg alpha
        field_simp
        linarith [congrArg (fun z => z*π) he'], sin_add_two_pi]
  have hc := (alpha_trig hm).2
  rw [wave, he', sin_sub]
  simp [scale,det,dir,vertex,unit,radius]
  field_simp
  ring

def delta (m u v : ℕ) := (u + 2*m - v) % (2*m)

theorem pair_det (hm : 4 ≤ m) {h i j u v : ℕ} (_hu : u < 2*m) (hv : v < 2*m)
    (hi : i+u+1 = h ∨ i+u+1 = h + 2*m) (hj : j+v+1 = h ∨ j+v+1 = h + 2*m) :
    scale m * det (dir m i) (dir m j) / 2 = ds m (delta m u v) := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hi' : det (dir m i) (dir m j) = sin ((j:ℝ)*(π/m) - i*(π/m)) := by
    rw [sin_sub]
    simp [det,dir,unit]
    ring
  rw [hi',ds_eq hm,delta]
  have hz := mod_sin hm (u+2*m-v) 0
  simp only [zero_add] at hz
  rw [hz]
  have heq : u+2*m-v+i = j ∨ u+2*m-v+i = j+2*m ∨ u+2*m-v+i = j+2*m+2*m := by omega
  have hsub : ∀ d : ℕ, u+2*m-v+i = d →
      sin (↑(u+2*m-v:ℕ)*(π/m)) = sin (d*(π/m) - i*(π/m)) := by
    intro d hd
    rw [← hd,Nat.cast_add,add_mul,add_sub_cancel_right]
  have hp (d : ℕ) : sin (↑(d+2*m:ℕ)*(π/m)-i*(π/m)) = sin (d*(π/m)-i*(π/m)) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_assoc,mul_div_cancel₀ _ hm',
      add_sub_right_comm,sin_add_two_pi]
  rcases heq with h|h|h <;> rw [hsub _ h] <;> simp only [hp]

def dval (m : ℕ) (T : ℕ → ℤ) (d : ℕ) := T d + T ((d+2*m-1)%(2*m))

def Check (m : ℕ) (T : ℕ → ℤ) (a b : ℕ) (U V : ℤ) : Prop :=
  ∀ u v : Fin (2*m),
    (a:ℤ)*b*(dval m T (delta m u.val v.val) + 4) +
      2*((a:ℤ)*(T u.val + 2) - (b:ℤ)*(T v.val - 2)) ≤
        if u.val%2 = v.val%2 then U else V

def edge (m : ℕ) (x y : Point) := det x y / 2 + gridSupport m (x-y)

def Bound (m a b : ℕ) (U V : ℤ) : Prop :=
  ∀ i < 2*m, ∀ j < 2*m, scale m * edge m ((a:ℝ) • dir m i) ((b:ℝ) • dir m j) ≤
    if i%2 = j%2 then (U:ℝ) else V

theorem ds_close {T : ℕ → ℤ} (ht : Table m T) {d : ℕ} (hd : d < 2*m) :
    |ds m d - dval m T d| ≤ 4 := by
  have h := ht d hd
  have h' := ht ((d+2*m-1)%(2*m)) (Nat.mod_lt _ (by omega))
  unfold ds dval
  rw [Int.cast_add]
  rw [abs_le] at h h' ⊢
  constructor <;> linarith

theorem pair_bound {T : ℕ → ℤ} {a b : ℕ} {U V : ℤ}
    (hm : 4 ≤ m) (ht : Table m T) (hc : Check m T a b U V) : Bound m a b U V := by
  intro i hi j hj
  let x := (a:ℝ) • dir m i
  let y := (b:ℝ) • dir m j
  obtain ⟨k,hk,he,_⟩ := gridSupport_attained hm (x-y)
  obtain ⟨u,hu,hi',hu'⟩ := rel hm hk hi
  obtain ⟨v,hv,hj',hv'⟩ := rel hm hk hj
  have hp := pair_det hm hu hv hi' hj'
  let w := vertex m (radius m) 0 (-alpha m) k
  have heq : scale m * edge m x y =
      (a:ℝ)*b*ds m (delta m u v) + 2*((a:ℝ)*wave m u - (b:ℝ)*wave m v) := by
    rw [edge,←he,←hp]
    have h1 : det x y = (a:ℝ)*b*det (dir m i) (dir m j) := by simp [x,y,det]; ring
    have h2 : det (x-y) w = (a:ℝ)*det (dir m i) w - (b:ℝ)*det (dir m j) w := by
      simp [x,y,det]; ring
    rw [h1,h2]
    change scale m * det (dir m i) w = _ at hu'
    change scale m * det (dir m j) w = _ at hv'
    linarith only [congrArg (fun z => (a:ℝ)*z) hu', congrArg (fun z => (b:ℝ)*z) hv']
  have hh := hc ⟨u,hu⟩ ⟨v,hv⟩
  have hf : i%2 = j%2 ↔ u%2 = v%2 := by omega
  rw [heq]
  simp only [hf]
  apply le_trans (b := (a:ℝ)*b*((dval m T (delta m u v):ℝ)+4) +
      2*((a:ℝ)*((T u:ℝ)+2) - (b:ℝ)*((T v:ℝ)-2)))
  · apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [(abs_le.mp (ds_close ht (d := delta m u v) (Nat.mod_lt _ (by omega)))).2]
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sub_le_sub
      · exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (ht u hu)).2]) (by positivity)
      · exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (ht v hv)).1]) (by positivity)
  · dsimp only at hh
    split <;> rename_i h <;> simp [h] at hh <;> exact_mod_cast hh

end EvenHulls.Small

