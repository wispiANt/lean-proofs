module

public import Shen.Structure.Sampling.Board
public import Shen.Structure.Circulation.Cone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace BrualdiShen.Crossing
open Finset Circulation
open scoped Classical

variable {s d : ℕ}

/-- A closed walk with four steps, repeated words allowed. -/
def loopChain (q : Fin 4 → Word s d) (U V : Word s d) : ℤ :=
  edge (q 0) (q 1) U V + edge (q 1) (q 2) U V + edge (q 2) (q 3) U V + edge (q 3) (q 0) U V

def Loop (q : Fin 4 → Word s d) : Prop :=
  Near (q 0) (q 1) ∧ Near (q 1) (q 2) ∧ Near (q 2) (q 3) ∧ Near (q 3) (q 0)

noncomputable def hit (U : Word s d) (q : Fin 4 → Word s d) : ℤ := if ∃ t, q t = U then 1 else 0

theorem count_hit (L : List (Fin 4 → Word s d)) (U : Word s d) :
    ((L.countP fun q => ∃ t, q t = U : ℕ) : ℤ) = total L (hit U) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [List.countP_cons,total_cons,← ih]
    unfold hit
    by_cases h : ∃ t, q t = U <;> simp [h] <;> ring

theorem total_append {α : Type*} (L M : List α) (f : α → ℤ) :
    total (L ++ M) f = total L f + total M f := by simp [total]

theorem total_map {α β : Type*} (h : α → β) (L : List α) (f : β → ℤ) :
    total (L.map h) f = total L fun a => f (h a) := by
  unfold total
  rw [List.map_map]
  rfl

theorem total_flat {α β : Type*} [Fintype α] (F : α → List β) (f : β → ℤ) :
    total ((univ : Finset α).toList.flatMap F) f = ∑ a, total (F a) f := by
  have h (l : List α) : total (l.flatMap F) f = (l.map fun a => total (F a) f).sum := by
    induction l with
    | nil => simp
    | cons a l ih => rw [List.flatMap_cons,total_append,ih,List.map_cons,List.sum_cons]
  rw [h,Finset.sum_map_toList]

theorem total_mono {α : Type*} (L : List α) {f g : α → ℤ} (h : ∀ a ∈ L, f a ≤ g a) :
    total L f ≤ total L g := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [total_cons,total_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem total_sum {α ι : Type*} [Fintype ι] (L : List α) (f : ι → α → ℤ) :
    total L (fun a => ∑ i, f i a) = ∑ i, total L (f i) := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [total_cons,ih,sum_add_distrib]

theorem total_congr {α : Type*} (L : List α) {f g : α → ℤ} (h : ∀ a, f a = g a) :
    total L f = total L g := by rw [show f = g from funext h]

theorem total_mul {α : Type*} (L : List α) (z : ℤ) (f : α → ℤ) :
    total L (fun a => z * f a) = z * total L f := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [total_cons,ih,mul_add]

/-- Prefix a letter. -/
def ext (t : Fin d) (i : Word s d) : Word (s+1) d := Fin.cons t i

theorem ext_iff {t u : Fin d} {i j : Word s d} : ext t i = ext u j ↔ t = u ∧ i = j := by
  unfold ext
  rw [Fin.cons_inj]

theorem ext_near {t : Fin d} {i j : Word s d} (h : Near i j) : Near (ext t i) (ext t j) := by
  obtain ⟨u,h⟩ := h
  refine ⟨u.succ,fun v hv => ?_⟩
  refine Fin.cases ?_ (fun v => ?_) v (motive := fun v => v ≠ u.succ → ext t i v = ext t j v) hv
  · intro _; rfl
  · intro hv; exact h v fun e => hv (by rw [e])

theorem ext_line (t u : Fin d) (i : Word s d) : Near (ext t i) (ext u i) := by
  refine ⟨0,fun v hv => ?_⟩
  refine Fin.cases ?_ (fun v => ?_) v (motive := fun v => v ≠ 0 → ext t i v = ext u i v) hv
  · intro h; exact absurd rfl h
  · intro _; rfl

theorem near_ext {t u : Fin d} {i j : Word s d} (h : Near (ext t i) (ext u j)) :
    i = j ∨ (t = u ∧ Near i j) := by
  obtain ⟨v,h⟩ := h
  revert h
  refine Fin.cases ?_ (fun v => ?_) v
  · intro h
    left
    funext w
    exact h w.succ (Fin.succ_ne_zero w)
  · intro h
    right
    refine ⟨h 0 (Fin.succ_ne_zero v).symm,v,fun w hw => ?_⟩
    exact h w.succ fun e => hw (Fin.succ_injective _ e)

theorem word_cases (U : Word (s+1) d) : ∃ t i, U = ext t i := ⟨U 0,Fin.tail U,(Fin.cons_self_tail U).symm⟩

theorem sum_word (f : Word (s+1) d → ℤ) : ∑ U, f U = ∑ t, ∑ i, f (ext t i) := by
  rw [← (Fin.consEquiv fun _ => Fin d).sum_comp,Fintype.sum_prod_type]
  rfl

/-- The loop of a two-direction square. -/
def squareLoop (q : Square (Fin d) (Word s d)) : Fin 4 → Word (s+1) d :=
  ![ext q.a q.x,ext q.a q.y,ext q.b q.y,ext q.b q.x]

def lineLoop (i : Word s d) (q : Triangle (Fin d)) : Fin 4 → Word (s+1) d :=
  ![ext q.a i,ext q.b i,ext q.c i,ext q.a i]

def liftLoop (t : Fin d) (q : Fin 4 → Word s d) : Fin 4 → Word (s+1) d := fun v => ext t (q v)

theorem squareLoop_chain (q : Square (Fin d) (Word s d)) (t u : Fin d) (i j : Word s d) :
    loopChain (squareLoop q) (ext t i) (ext u j) =
      (if t = u then q.hor t i j else 0) + (if i = j then q.vert i t u else 0) := by
  have h1 := q.ab
  have h2 := q.xy
  simp only [loopChain,squareLoop,Matrix.cons_val,edge,ext_iff,Square.hor,Square.vert,pulse]
  by_cases a1 : t = q.a <;> by_cases a2 : t = q.b <;> by_cases b1 : u = q.a <;>
    by_cases b2 : u = q.b <;> by_cases c1 : i = q.x <;> by_cases c2 : i = q.y <;>
    by_cases d1 : j = q.x <;> by_cases d2 : j = q.y <;> simp_all
  all_goals (intro h; simp_all)

theorem lineLoop_chain (i' : Word s d) (q : Triangle (Fin d)) (t u : Fin d) (i j : Word s d) :
    loopChain (lineLoop i' q) (ext t i) (ext u j) =
      if i = i' ∧ j = i' then q.chain t u else 0 := by
  simp only [loopChain,lineLoop,Matrix.cons_val,edge,ext_iff,Triangle.chain]
  by_cases a : i = i' <;> by_cases b : j = i' <;> simp [a,b]

theorem liftLoop_chain (t' : Fin d) (q : Fin 4 → Word s d) (t u : Fin d) (i j : Word s d) :
    loopChain (liftLoop t' q) (ext t i) (ext u j) =
      if t = t' ∧ u = t' then loopChain q i j else 0 := by
  simp only [loopChain,liftLoop,edge,ext_iff]
  by_cases a : t = t' <;> by_cases b : u = t' <;> simp [a,b]

theorem square_hit (q : Square (Fin d) (Word s d)) (t : Fin d) (i : Word s d) :
    hit (ext t i) (squareLoop q) ≤ ∑ j, |q.hor t i j| := by
  unfold hit
  split
  · rename_i h
    obtain ⟨v,h⟩ := h
    have ht : (t = q.a ∨ t = q.b) ∧ (i = q.x ∨ i = q.y) := by
      fin_cases v <;> simp [squareLoop,ext_iff] at h <;> obtain ⟨rfl,rfl⟩ := h <;> simp
    have hp : |pulse q.a t - pulse q.b t| = 1 := by
      have := q.ab
      rcases ht.1 with rfl | rfl <;> simp [pulse,this,this.symm]
    have key : ∃ j, |q.hor t i j| = 1 := by
      rcases ht.2 with rfl | rfl
      · exact ⟨q.y,by rw [Square.hor,abs_mul,hp,edge_self _ _ q.xy]; norm_num⟩
      · exact ⟨q.x,by rw [Square.hor,abs_mul,hp,edge_reverse _ _ q.xy]; norm_num⟩
    obtain ⟨j,hj⟩ := key
    rw [← hj]
    exact single_le_sum (f := fun j => |q.hor t i j|) (fun _ _ => abs_nonneg _) (mem_univ j)
  · exact sum_nonneg fun _ _ => abs_nonneg _

theorem line_hit (i' : Word s d) (q : Triangle (Fin d)) (h1 : q.a ≠ q.b) (h2 : q.a ≠ q.c)
    (h3 : q.b ≠ q.c) (t : Fin d) (i : Word s d) :
    hit (ext t i) (lineLoop i' q) ≤ if i = i' then ∑ u, |q.chain t u| else 0 := by
  unfold hit
  split
  · rename_i h
    obtain ⟨v,h⟩ := h
    have ht : (t = q.a ∨ t = q.b ∨ t = q.c) ∧ i = i' := by
      fin_cases v <;> simp [lineLoop,ext_iff] at h <;> obtain ⟨rfl,rfl⟩ := h <;> simp
    rw [ite_eq_left ht.2]
    have key : ∃ u, |q.chain t u| = 1 := by
      rcases ht.1 with rfl | rfl | rfl
      · exact ⟨q.b,by simp [Triangle.chain,edge,h1,h2,h3,h1.symm,h2.symm,h3.symm]⟩
      · exact ⟨q.c,by simp [Triangle.chain,edge,h1,h2,h3,h1.symm,h2.symm,h3.symm]⟩
      · exact ⟨q.a,by simp [Triangle.chain,edge,h1,h2,h3,h1.symm,h2.symm,h3.symm]⟩
    obtain ⟨u,hu⟩ := key
    rw [← hu]
    exact single_le_sum (f := fun u => |q.chain t u|) (fun _ _ => abs_nonneg _) (mem_univ u)
  · split
    · exact sum_nonneg fun _ _ => abs_nonneg _
    · exact le_rfl

theorem lift_hit (t' : Fin d) (q : Fin 4 → Word s d) (t : Fin d) (i : Word s d) :
    hit (ext t i) (liftLoop t' q) = if t = t' then hit i q else 0 := by
  unfold hit liftLoop
  simp only [ext_iff]
  by_cases h : t = t'
  · subst h; simp
  · simp [h,Ne.symm h]

theorem near_count (hd : 0 < d) (i : Word s d) :
    (univ.filter fun j => Near i j).card ≤ 1 + s*(d-1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : (univ.filter fun j : Word 0 d => Near i j) = ∅ := by
      ext j
      simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      rintro ⟨t,-⟩
      exact t.elim0
    rw [this,card_empty]
    exact Nat.zero_le _
  · rw [← Sampling.near_card i hs hd,Fintype.card_subtype]

theorem fill_aux (hd : 0 < d) (W : ℤ) (hW0 : 0 ≤ W) : ∀ (s : ℕ) (f : Word s d → Word s d → ℤ),
    Flow f → (∀ U V, f U V ≠ 0 → Near U V) → (∀ U V, |f U V| ≤ W) →
    ∃ Λ : List (Fin 4 → Word s d), (∀ q ∈ Λ, Loop q) ∧
      (∀ U V, total Λ (fun q => loopChain q U V) = f U V) ∧
      ∀ U, total Λ (hit U) ≤ s * (5 * (d:ℤ)^2 * ((1 + s*(d-1) : ℕ) : ℤ) * W) := by
  intro s
  induction s with
  | zero =>
    intro f _ hn _
    refine ⟨[],by simp,fun U V => ?_,by simp⟩
    rw [total_nil]
    by_contra h
    obtain ⟨t,-⟩ := hn U V (Ne.symm h)
    exact t.elim0
  | succ s ih =>
    intro f hf hn hW
    let r : Fin d := ⟨0,hd⟩
    let X : Fin d → Word s d → Word s d → ℤ := fun t i j => f (ext t i) (ext t j)
    let Y : Word s d → Fin d → Fin d → ℤ := fun i t u => f (ext t i) (ext u i)
    let N : Word s d → Finset (Word s d) := fun i => univ.filter fun j => Near i j
    have diag (U) : f U U = 0 := by have := hf.anti U U; omega
    have form (t u i j) : f (ext t i) (ext u j) =
        (if t = u then X t i j else 0) + (if i = j then Y i t u else 0) := by
      by_cases a : t = u <;> by_cases b : i = j
      · subst a b; simp [X,Y,diag]
      · subst a; simp [X,b]
      · subst b; simp [Y,a]
      · simp only [a,b,↓reduceIte,add_zero]
        by_contra h
        rcases near_ext (hn _ _ h) with h | h
        · exact b h
        · exact a h.1
    have dv (t i) : div (X t) i + div (Y i) t = 0 := by
      have := hf.zero (ext t i)
      unfold div at this ⊢
      rw [sum_word] at this
      simp only [form,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte] at this
      rw [sum_comm (f := fun u j => if t = u then X t i j else 0)] at this
      simpa only [sum_ite_eq,mem_univ,↓reduceIte] using this
    obtain ⟨g,L,T,hg,hL,hT,hx,hy⟩ := layer_step r X Y (fun t i j => hf.anti _ _)
      (fun i t u => hf.anti _ _) dv W (fun t i j => hW _ _) (fun i t u => hW _ _) N (by
        intro t i j hj
        by_contra h
        rcases near_ext (hn _ _ h) with e | e
        · subst e; exact h (diag _)
        · exact hj (mem_filter.mpr ⟨mem_univ _,e.2⟩))
    choose Λ h1 h2 h3 using fun t => ih (g t) (hg t) (fun i j h => by
      by_contra hj
      exact h ((hx t i j).2.1 fun k => hj (mem_filter.mp k).2)) (fun i j => (hx t i j).1)
    let M := L.map squareLoop ++ (univ.toList.flatMap fun i => (T i).map (lineLoop i)) ++
      (univ.toList.flatMap fun t => (Λ t).map (liftLoop t))
    refine ⟨M,?_,?_,?_⟩
    · intro q hq
      simp only [M,List.mem_append,List.mem_map,List.mem_flatMap,mem_toList,mem_univ,true_and] at hq
      rcases hq with (⟨z,hz,rfl⟩ | ⟨i,z,-,rfl⟩) | ⟨t,z,hz,rfl⟩
      · obtain ⟨a,b⟩ := hL z hz
        exact ⟨ext_near (mem_filter.mp a).2,ext_line _ _ _,ext_near (mem_filter.mp b).2,
          ext_line _ _ _⟩
      · exact ⟨ext_line _ _ _,ext_line _ _ _,ext_line _ _ _,ext_line _ _ _⟩
      · obtain ⟨a,b,e,k⟩ := h1 t z hz
        exact ⟨ext_near a,ext_near b,ext_near e,ext_near k⟩
    · intro U V
      obtain ⟨t,i,rfl⟩ := word_cases U
      obtain ⟨u,j,rfl⟩ := word_cases V
      simp only [M,total_append,total_flat,total_map,squareLoop_chain,lineLoop_chain,
        liftLoop_chain,form]
      have a1 : total L (fun q => (if t = u then q.hor t i j else 0) +
          (if i = j then q.vert i t u else 0)) =
          (if t = u then total L (fun q => q.hor t i j) else 0) +
          (if i = j then total L (fun q => q.vert i t u) else 0) := by
        by_cases a : t = u <;> by_cases b : i = j <;> simp [a,b,total,List.sum_map_add]
      have z0 {α : Type} (l : List α) : total l (fun _ => 0) = 0 := by simp [total]
      have a2 : ∑ i', total (T i') (fun q => if i = i' ∧ j = i' then q.chain t u else 0) =
          if i = j then total (T i) (fun q => q.chain t u) else 0 := by
        by_cases b : i = j
        · subst b
          rw [sum_eq_single i]
          · simp
          · intro i' _ h; simp [Ne.symm h,z0]
          · simp
        · rw [ite_eq_right b]
          refine sum_eq_zero fun i' _ => ?_
          have : ¬ (i = i' ∧ j = i') := fun h => b (h.1.trans h.2.symm)
          simp [this,z0]
      have a3 : ∑ t', total (Λ t') (fun q => if t = t' ∧ u = t' then loopChain q i j else 0) =
          if t = u then g t i j else 0 := by
        by_cases b : t = u
        · subst b
          rw [sum_eq_single t]
          · simp [h2]
          · intro i' _ h; simp [Ne.symm h,z0]
          · simp
        · rw [ite_eq_right b]
          refine sum_eq_zero fun i' _ => ?_
          have : ¬ (t = i' ∧ u = i') := fun h => b (h.1.trans h.2.symm)
          simp [this,z0]
      rw [a1,a2,a3,(hx t i j).2.2.1,(hy i t u).1]
      by_cases a : t = u <;> by_cases b : i = j <;> simp [a,b] <;> ring
    · intro U
      obtain ⟨t,i,rfl⟩ := word_cases U
      simp only [M,total_append,total_flat,total_map]
      set K : ℤ := ((1 + (s+1)*(d-1) : ℕ) : ℤ) with hK
      have hNc : ((N i).card : ℤ) ≤ K := by
        have := near_count hd i
        rw [hK]
        have h : 1 + s*(d-1) ≤ 1 + (s+1)*(d-1) := by
          have := Nat.mul_le_mul_right (d-1) (Nat.le_add_right s 1); omega
        exact_mod_cast this.trans h
      have hK1 : 1 ≤ K := by rw [hK]; exact_mod_cast Nat.le_add_right 1 _
      have hd1 : (1:ℤ) ≤ (d:ℤ)^2 := by exact_mod_cast Nat.one_le_pow 2 d hd
      have b1 : total L (fun q => hit (ext t i) (squareLoop q)) ≤ K * (2*W) := by
        refine (total_mono L fun q _ => square_hit q t i).trans ?_
        rw [total_sum]
        have z (j) (hj : j ∉ N i) : total L (fun q => |q.hor t i j|) = 0 := by
          have hz (q) (hq : q ∈ L) : |q.hor t i j| ≤ 0 := by
            obtain ⟨p1,p2⟩ := hL q hq
            have : edge q.x q.y i j = 0 := by
              unfold edge
              have e1 : ¬ (i = q.x ∧ j = q.y) := by rintro ⟨rfl,rfl⟩; exact hj p1
              have e2 : ¬ (i = q.y ∧ j = q.x) := by rintro ⟨rfl,rfl⟩; exact hj p2
              simp [e1,e2]
            rw [Square.hor,this,mul_zero,abs_zero]
          apply le_antisymm
          · refine (total_mono L hz).trans ?_
            simp [total]
          · have := total_mono L (f := fun _ => 0) (g := fun q => |q.hor t i j|)
              fun q _ => abs_nonneg _
            simpa [total] using this
        rw [← sum_subset (subset_univ (N i)) fun j _ hj => z j hj]
        refine (sum_le_sum fun j _ => (hx t i j).2.2.2).trans ?_
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hNc (by omega)
      have b2 : ∑ i', total (T i') (fun q => hit (ext t i) (lineLoop i' q)) ≤
          (d:ℤ) * (d * (W + K * (2*W))) := by
        have st (i') : total (T i') (fun q => hit (ext t i) (lineLoop i' q)) ≤
            if i = i' then ∑ u, total (T i) (fun q => |q.chain t u|) else 0 := by
          have := total_mono (T i') (f := fun q => hit (ext t i) (lineLoop i' q))
            (g := fun q => if i = i' then ∑ u, |q.chain t u| else 0) fun q hq => by
              obtain ⟨c1,c2,c3,c4⟩ := hT i' q hq
              exact line_hit i' q c2 (c1 ▸ c3) (c1 ▸ c4) t i
          refine this.trans ?_
          by_cases e : i = i'
          · subst e; simp only [↓reduceIte]; rw [total_sum]
          · simp [e,total]
        refine (sum_le_sum fun i' _ => st i').trans ?_
        rw [sum_ite_eq,ite_eq_left (mem_univ _)]
        refine (sum_le_sum fun u _ => (hy i t u).2.2).trans ?_
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        have := mul_le_mul_of_nonneg_right hNc (by omega : 0 ≤ 2*W)
        gcongr
      have b3 : ∑ t', total (Λ t') (fun q => hit (ext t i) (liftLoop t' q)) ≤
          s * (5 * (d:ℤ)^2 * K * W) := by
        simp only [lift_hit]
        rw [sum_eq_single t]
        · simp only [↓reduceIte]
          refine (h3 t i).trans ?_
          have : ((1 + s*(d-1) : ℕ) : ℤ) ≤ K := by
            rw [hK]
            have h : 1 + s*(d-1) ≤ 1 + (s+1)*(d-1) := by
              have := Nat.mul_le_mul_right (d-1) (Nat.le_add_right s 1); omega
            exact_mod_cast h
          gcongr
        · intro t' _ h; simp [Ne.symm h,total]
        · simp
      have e1 : W ≤ K * W := le_mul_of_one_le_left hW0 hK1
      have kw : 0 ≤ K * W := hW0.trans e1
      have e2 : K * W ≤ (d:ℤ)^2 * (K * W) := le_mul_of_one_le_left kw hd1
      have e3 : (d:ℤ)^2 * W ≤ (d:ℤ)^2 * (K * W) := mul_le_mul_of_nonneg_left e1 (by positivity)
      push_cast
      refine (add_le_add (add_le_add b1 b2) b3).trans ?_
      have e4 : (d:ℤ) * (d * (W + K * (2*W))) = (d:ℤ)^2 * W + 2 * ((d:ℤ)^2 * (K*W)) := by ring
      have e5 : ((s:ℤ)+1) * (5 * (d:ℤ)^2 * K * W) =
        s * (5 * (d:ℤ)^2 * K * W) + 5 * ((d:ℤ)^2 * (K * W)) := by ring
      rw [e4,e5]
      linarith

/-- An integer circulation on the cell graph is a list of short loops,
with a bounded number of occurrences meeting every cell. -/
theorem cell_fill (_hs : 0 < s) (hd : 0 < d) (f : Word s d → Word s d → ℤ)
    (hf : Circulation.Flow f) (near : ∀ U V, f U V ≠ 0 → Near U V) (W : ℤ)
    (hW : ∀ U V, |f U V| ≤ W) : ∃ Λ : List (Fin 4 → Word s d),
    (∀ q ∈ Λ, Near (q 0) (q 1) ∧ Near (q 1) (q 2) ∧ Near (q 2) (q 3) ∧ Near (q 3) (q 0)) ∧
    (∀ U V, (Λ.map fun q => loopChain q U V).sum = f U V) ∧
    ∀ U, ((Λ.countP fun q => ∃ t, q t = U : ℕ) : ℤ) ≤
      10 * s * d^2 * (1 + s*(d-1) : ℕ) * W := by
  have w0 : 0 ≤ W := (abs_nonneg _).trans (hW (fun _ => ⟨0,hd⟩) (fun _ => ⟨0,hd⟩))
  obtain ⟨Λ,h1,h2,h3⟩ := fill_aux hd W w0 s f hf near hW
  refine ⟨Λ,h1,h2,fun U => ?_⟩
  rw [count_hit]
  refine (h3 U).trans ?_
  have : (0:ℤ) ≤ s * (5 * (d:ℤ)^2 * ((1 + s*(d-1) : ℕ) : ℤ) * W) := by positivity
  linarith

end BrualdiShen.Crossing
