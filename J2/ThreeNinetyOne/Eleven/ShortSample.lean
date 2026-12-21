module

public import J2.ThreeNinetyOne.Eleven.ShortReadings

/-! # A common scale for the first five coefficients and the normalized gap -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

namespace Fine

/-- Coordinate zero measures seven, coordinates one through five measure
the perturbation of the normalized root and coordinate six measures the gap. -/
def datum (v z : K) (h : K[X]) (i : ℕ) :=
  if i = 0 then 7 else if i = 6 then v⁻¹^2*z else front v h i - base i

def sample (O : ValuationSubring K) (v z : K) (h : K[X]) (d : K) (x : ℕ → ResidueField O) :=
  ∀ i < 7, Red O (d*datum v z h i) (x i)

theorem choose [CharZero K] [IsAlgClosed K] (O : ValuationSubring K) (v z : K) (h : K[X]) :
    ∃ d x, sample O v z h d x ∧ ((∀ i < 7, x i = 0) → False) := by
  obtain ⟨d,_,hm,i,hi⟩ := weighted O (fun i : Fin 7 => datum v z h i) (fun _ => 1)
    (fun _ => Nat.one_pos) ⟨0,by norm_num [datum]⟩
  let p (j : Fin 7) : O := ⟨datum v z h j*d^1,hm j⟩
  let q (j : ℕ) := if hj : j < 7 then residue O (p ⟨j,hj⟩) else 0
  refine ⟨d,q,fun j hj => ⟨p ⟨j,hj⟩,by simp [p,mul_comm],by simp [q,hj]⟩,?_⟩
  intro hx
  have he : p i = 1 := Subtype.ext hi
  have hu := hx i i.isLt
  simp [q,i.isLt,he] at hu

def coord (x : ℕ → K) (j : ℕ) := if j = 0 then x 0 else if j ≤ 3 then 0 else x (j-3)

def form (x : ℕ → K) (i : ℕ) := ∑ j ∈ Finset.range 10, (table i j:K)*coord x j

variable (s : sample O v z h d x)
include s

theorem sample.seven : Red O (d*7) (x 0) := s 0 (by decide)

theorem sample.frame : Tangent.Frame O 0 0 d 10 (coord x) := by
  refine ⟨by decide,Red.zero O,Red.zero O,s.seven,?_,?_,?_⟩ <;>
    simpa [coord] using Red.zero O

theorem sample.read [CharP (ResidueField O) 7] {l : Tangent.Layer} (ht : Tangent.Tracks s.frame l a)
    (hc : right l i) : Red O (d*a) (form x i) := by
  obtain ⟨_,y,hy,hr⟩ := ht
  have hh := hy.add ((Packs.axis (coord x) (by decide : 0 < 10)).scale (l.c/7))
  have hu := hr.add (s.frame.tail hc.1)
  rw [← mul_add,sub_add_cancel,← hh.read hc.1.2.2.2.2] at hu
  convert hu using 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hl := hc.2 ⟨j,Finset.mem_range.mp hj⟩
  change digit l.finalRow j % 7 = table i j at hl
  rw [← hl,Nat.mod_def,Nat.cast_sub (Nat.mul_div_le ..),Nat.cast_mul,
    show ((7:ℕ):ResidueField O)=0 from CharP.cast_eq_zero _ 7,zero_mul,sub_zero]
  rfl
theorem sample.seed [CharP (ResidueField O) 7] (pr : Profile O f g h r t l w v z c e W)
    (sol : Solid O r c) (hb : Bands O (Good.dilate v⁻¹ w) β) [CharZero K] :
    Match (Tangent.Tracks s.frame) 6 start (front v h) := by
  intro i hi
  by_cases hz : i = 0
  · subst i
    simpa [front,start,coeff_dilate,pr.stage.source.sys.one] using s.frame.num 1
  have hr := s i (by omega)
  rw [datum,ite_eq_right hz,ite_eq_right (by omega)] at hr
  rw [start,ite_eq_right hz]
  refine ⟨by simpa only [Int.cast_natCast] using front_red pr sol hb (by omega : i < 7),
    _,Packs.axis (coord x) (by omega : i+3 < 10),?_⟩
  simpa [Tangent.Layer.ref,coord,show ¬i+3 ≤ 3 by omega] using hr

theorem sample.gap_track (hg : Red O (v⁻¹^2*z) 0) : Tangent.Tracks s.frame gap (v⁻¹^2*z) := by
  refine ⟨by simpa [Fine.gap] using hg,_,Packs.axis _ (by decide : 9 < 10),?_⟩
  simpa [Fine.gap,Tangent.Layer.ref,coord,datum] using s 6 (by decide)

end Fine

end Short

end J2.ThreeNinetyOne.Eleven
