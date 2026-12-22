module

public import EH26.MarkerDyadic
public import EH26.UniReal

/-! Finite lists built from a sample by fixed products, maps and appends
admit decoding by boundedly many draws in subsequence order. -/

@[expose] public section
namespace EH26.Cells
open Geo.Words.Game.Marker
variable {A X Y Z : Type}

private theorem joint {xs ys zs : List A} (hy : ys.Sublist xs) (hz : zs.Sublist xs) :
    ∃ ws, ws.Sublist xs ∧ ws.length ≤ ys.length + zs.length ∧
      ys.Sublist ws ∧ zs.Sublist ws := by
  induction xs generalizing ys zs with
  | nil =>
    simp_all
  | cons a l ih =>
    rcases List.sublist_cons_iff.mp hy with sy | ⟨v,rfl,sy⟩ <;>
      rcases List.sublist_cons_iff.mp hz with sz | ⟨w,rfl,sz⟩ <;>
      obtain ⟨p,hp,len,h,k⟩ := ih sy sz
    · exact ⟨p,hp.cons a,len,h,k⟩
    · exact ⟨a::p,hp.cons_cons a,by simp only [List.length_cons]; omega,h.cons a,k.cons_cons a⟩
    · exact ⟨a::p,hp.cons_cons a,by simp only [List.length_cons]; omega,h.cons_cons a,k.cons a⟩
    · exact ⟨a::p,hp.cons_cons a,by simp only [List.length_cons]; omega,h.cons_cons a,k.cons_cons a⟩

structure Small (f : List A → List X) : Prop where
  limit : ∀ n, ∃ b, ∀ xs, xs.length ≤ n → (f xs).length ≤ b
  support : ∃ d, ∀ xs, ∀ x ∈ f xs, ∃ zs : List A, zs.Sublist xs ∧ zs.length ≤ d ∧
    ∀ ws, zs.Sublist ws → x ∈ f ws

def pairs (k : X → Y → Z) (xs : List X) (ys : List Y) :=
  xs.flatMap fun x => ys.map (k x)

theorem pair_mem {k : X → Y → Z} {xs ys z} :
    z ∈ pairs k xs ys ↔ ∃ x ∈ xs, ∃ y ∈ ys, k x y = z := by
  simp [pairs]

theorem pairs_len (k : X → Y → Z) (xs : List X) (ys : List Y) :
    (pairs k xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    unfold pairs at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

namespace Small
variable {f : List A → List X} {g : List A → List Y}

theorem const (xs : List X) : Small (fun _ : List A => xs) :=
  ⟨fun _ => ⟨_,fun _ _ => Nat.le_refl _⟩,
    ⟨0,fun _ _ h => ⟨[],List.nil_sublist _,Nat.zero_le _,fun _ _ => h⟩⟩⟩

theorem draws : Small (fun xs : List A => xs) :=
  ⟨fun n => ⟨n,fun _ e => e⟩,
    ⟨1,fun _ x h => ⟨[x],List.singleton_sublist.mpr h,Nat.le_refl _,
      fun _ t => List.singleton_sublist.mp t⟩⟩⟩

theorem map (hf : Small f) (k : X → Y) : Small (fun xs => (f xs).map k) := by
  constructor
  · simpa only [List.length_map] using hf.limit
  obtain ⟨d,h⟩ := hf.support
  refine ⟨d,fun xs y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨zs,s,l,t⟩ := h _ _ hx
  exact ⟨zs,s,l,fun ws e => List.mem_map.mpr ⟨_,t ws e,rfl⟩⟩

theorem append {g : List A → List X} (hf : Small f) (hg : Small g) :
    Small (fun xs => f xs ++ g xs) := by
  constructor
  · intro n
    obtain ⟨a,ha⟩ := hf.limit n
    obtain ⟨b,hb⟩ := hg.limit n
    exact ⟨a+b,fun xs h => by rw [List.length_append]; exact Nat.add_le_add (ha xs h) (hb xs h)⟩
  obtain ⟨a,h⟩ := hf.support
  obtain ⟨b,k⟩ := hg.support
  refine ⟨a+b,fun xs x hx => ?_⟩
  rcases List.mem_append.mp hx with e|e
  · obtain ⟨zs,s,l,t⟩ := h _ _ e
    exact ⟨zs,s,by omega,fun ws j => List.mem_append_left _ (t ws j)⟩
  · obtain ⟨zs,s,l,t⟩ := k _ _ e
    exact ⟨zs,s,by omega,fun ws j => List.mem_append_right _ (t ws j)⟩

theorem prod (hf : Small f) (hg : Small g) (k : X → Y → Z) :
    Small (fun xs => pairs k (f xs) (g xs)) := by
  constructor
  · intro n
    obtain ⟨a,ha⟩ := hf.limit n
    obtain ⟨b,hb⟩ := hg.limit n
    exact ⟨a*b,fun xs h => by rw [pairs_len]; exact Nat.mul_le_mul (ha xs h) (hb xs h)⟩
  obtain ⟨a,h⟩ := hf.support
  obtain ⟨b,j⟩ := hg.support
  refine ⟨a+b,fun xs z hz => ?_⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := pair_mem.mp hz
  obtain ⟨us,s,l,t⟩ := h _ _ hx
  obtain ⟨vs,r,m,q⟩ := j _ _ hy
  obtain ⟨zs,p,n,u,v⟩ := joint s r
  exact ⟨zs,p,by omega,fun ws i => pair_mem.mpr ⟨_,t ws (u.trans i),_,q ws (v.trans i),rfl⟩⟩

theorem rules (hf : Small f) (base : X) :
    ∃ d, ∃ rs : List (List A → X), ∀ xs, ∀ x ∈ f xs, ∃ r ∈ rs,
      ∃ zs : List A, zs.Sublist xs ∧ zs.length ≤ d ∧ r zs = x := by
  obtain ⟨d,h⟩ := hf.support
  obtain ⟨b,bound⟩ := hf.limit d
  refine ⟨d,(List.range b).map (fun i zs => (f zs).getD i base),fun xs x hx => ?_⟩
  obtain ⟨zs,s,l,t⟩ := h _ _ hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (t zs (List.Sublist.refl _))
  refine ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_of_lt_of_le hi (bound _ l)),rfl⟩,
    zs,s,l,?_⟩
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  rfl

end Small
end EH26.Cells
