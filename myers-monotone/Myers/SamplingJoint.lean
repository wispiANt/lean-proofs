module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData1
public import Myers.SamplingData2
public import Myers.SamplingData4
public import Myers.SamplingData5
public import Myers.SamplingData6
public import Myers.SamplingData7
public import Myers.SamplingData8

@[expose] public section

namespace Myers.Sampling
open Grouped
def joint (l : List Word) : Bool :=
  l.all (check Row1.row) &&
  l.all (check Row2.row) &&
  l.all (check Row4.row) &&
  l.all (check Row5.row) &&
  l.all (check Row6.row) &&
  l.all (check Row7.row) &&
  l.all (check Row8.row)
theorem Row1.from_joint {b : List (List Word)} (h : b.all joint) :
    b.all (fun l => l.all (check Row1.row)) := by
  refine List.all_eq_true.mpr (fun l hl => ?_)
  have hp := List.all_eq_true.mp h l hl
  simp only [joint,Bool.and_eq_true] at hp
  exact hp.1.1.1.1.1.1
theorem Row2.from_joint {b : List (List Word)} (h : b.all joint) :
    b.all (fun l => l.all (check Row2.row)) := by
  refine List.all_eq_true.mpr (fun l hl => ?_)
  have hp := List.all_eq_true.mp h l hl
  simp only [joint,Bool.and_eq_true] at hp
  exact hp.1.1.1.1.1.2
theorem Row4.from_joint {b : List (List Word)} (h : b.all joint) :
    b.all (fun l => l.all (check Row4.row)) := by
  refine List.all_eq_true.mpr (fun l hl => ?_)
  have hp := List.all_eq_true.mp h l hl
  simp only [joint,Bool.and_eq_true] at hp
  exact hp.1.1.1.1.2
theorem Row5.from_joint {b : List (List Word)} (h : b.all joint) :
    b.all (fun l => l.all (check Row5.row)) := by
  refine List.all_eq_true.mpr (fun l hl => ?_)
  have hp := List.all_eq_true.mp h l hl
  simp only [joint,Bool.and_eq_true] at hp
  exact hp.1.1.1.2
theorem Row6.from_joint {b : List (List Word)} (h : b.all joint) :
    b.all (fun l => l.all (check Row6.row)) := by
  refine List.all_eq_true.mpr (fun l hl => ?_)
  have hp := List.all_eq_true.mp h l hl
  simp only [joint,Bool.and_eq_true] at hp
  exact hp.1.1.2
theorem Row7.from_joint {b : List (List Word)} (h : b.all joint) :
    b.all (fun l => l.all (check Row7.row)) := by
  refine List.all_eq_true.mpr (fun l hl => ?_)
  have hp := List.all_eq_true.mp h l hl
  simp only [joint,Bool.and_eq_true] at hp
  exact hp.1.2
theorem Row8.from_joint {b : List (List Word)} (h : b.all joint) :
    b.all (fun l => l.all (check Row8.row)) := by
  refine List.all_eq_true.mpr (fun l hl => ?_)
  have hp := List.all_eq_true.mp h l hl
  simp only [joint,Bool.and_eq_true] at hp
  exact hp.2
end Myers.Sampling
