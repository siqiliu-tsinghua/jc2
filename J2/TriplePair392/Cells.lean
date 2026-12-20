module

public import J2.Sixfold392.Input

/-! # The two triangular arrays for the pair of triple roots -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open scoped Classical

variable {K : Type*} [Field K] {x y z u v w r s a b c d t κ η : K}

abbrev Site := ℕ × ℤ
abbrev Row (K : Type*) := ℕ → ℤ → K
abbrev Pair := Site × Site

def grid10 : List Site :=
  [(10,0), (8,0), (7,-1), (7,1), (6,0), (5,-1), (5,1), (4,-2), (4,0), (4,2), (3,-1), (3,1),
   (2,-2), (2,0), (2,2), (1,-3), (1,-1), (1,1), (1,3), (0,-2), (0,0), (0,2)]

def grid14 : List Site :=
  [(14,0), (12,0), (11,-1), (11,1), (10,0), (9,-1), (9,1), (8,-2), (8,0), (8,2), (7,-1),
   (7,1), (6,-2), (6,0), (6,2), (5,-3), (5,-1), (5,1), (5,3), (4,-2), (4,0), (4,2),
   (3,-3), (3,-1), (3,1), (3,3), (2,-4), (2,-2), (2,0), (2,2), (2,4), (1,-3), (1,-1),
   (1,1), (1,3), (0,-4), (0,-2), (0,0), (0,2), (0,4)]

def pairs : List Pair := grid10.flatMap fun v => grid14.map fun w => (v,w)

def hit (i : ℕ) (j : ℤ) (a : Pair) : Bool :=
  a.1.1 + a.2.1 == i+1 && a.1.2 + a.2.2 == j

def pick (i : ℕ) (j : ℤ) := pairs.filter (hit i j)

def det (a : Pair) : ℤ := a.1.1 * a.2.2 - a.1.2 * a.2.1

def pay (p q : Row K) (a : Pair) : K :=
  det a * p a.1.1 a.1.2 * q a.2.1 a.2.2

def bracket (p q : Row K) (i : ℕ) (j : ℤ) : K :=
  ((pick i j).map (pay p q)).sum

structure Edge (p q : Row K) (κ η : K) : Prop where
  left : p 10 0 = 1
  right : q 14 0 = 1
  nonzero : κ ≠ 0
  high : ∀ (i : ℕ) (j : ℤ), 3 ≤ i → bracket p q i j = 0
  top : bracket p q 2 7 = κ
  third : bracket p q 2 5 = η
  base : bracket p q 0 7 = 0

def weight (u : K) (p : Row K) : Row K := fun i j => p i j * u^j

def reflect (p : Row K) : Row K := fun i j => p i (-j)

variable {p q : Row K}

theorem bracket_weight (hu : u ≠ 0) (p q : Row K) (i : ℕ) (j : ℤ) :
    bracket (weight u p) (weight u q) i j = bracket p q i j * u^j := by
  unfold bracket
  rw [← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hj : a.1.2 + a.2.2 = j := by
    simpa [hit] using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp ha).2).2
  simp only [pay,weight,← hj,zpow_add₀ hu]
  ring

theorem Edge.weighted (h : Edge p q κ η) (hu : u ≠ 0) :
    Edge (weight u p) (weight u q) (κ * u^7) (η * u^5) where
  left := by simp [weight,h.left]
  right := by simp [weight,h.right]
  nonzero := mul_ne_zero h.nonzero (pow_ne_zero _ hu)
  high i j hi := by rw [bracket_weight hu, h.high i j hi,zero_mul]
  base := by rw [bracket_weight hu,h.base,zero_mul]
  top := by rw [bracket_weight hu,h.top]; norm_num
  third := by rw [bracket_weight hu,h.third]; norm_num

def flipSite (s : Site) : Site := (s.1,-s.2)
def flipPair (a : Pair) : Pair := (flipSite a.1, flipSite a.2)

theorem pairs_flip : (pairs.map flipPair).Perm pairs := by
  have h : (grid10.map flipSite).Perm grid10 := by decide +kernel
  have g : (grid14.map flipSite).Perm grid14 := by decide +kernel
  have H := h.flatMap_right (fun z => grid14.map fun w => (z,w))
  apply List.Perm.trans _ H
  rw [pairs,List.map_flatMap,List.flatMap_map]
  apply List.Perm.flatMap_left
  intro z _
  simpa only [List.map_map,Function.comp_def,flipPair] using
    g.map (fun w => (flipSite z,w))

theorem bracket_reflect (p q : Row K) (i : ℕ) (j : ℤ) :
    bracket (reflect p) (reflect q) i j = -bracket p q i (-j) := by
  have hs : ((pick i j).map flipPair).Perm (pick i (-j)) := by
    have he : hit i (-j) ∘ flipPair = hit i j := by
      funext a
      apply Bool.eq_iff_iff.mpr
      simp [hit,flipPair,flipSite]
      omega
    simpa only [pick,List.filter_map,he] using pairs_flip.filter (hit i (-j))
  have he : pay (reflect p) (reflect q) = fun a => -(pay p q (flipPair a)) := by
    funext a
    simp [pay,det,flipPair,flipSite,reflect]
    ring
  unfold bracket
  rw [← (hs.map (pay p q)).sum_eq,he]
  simp only [List.map_map,Function.comp_def]
  induction pick i j with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,neg_add]

end J2.TriplePair392
