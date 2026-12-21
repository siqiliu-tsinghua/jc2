module

public import J2.ThreeNinetyOne.Eleven.ShortSample

/-! # Reading the mean and the first seven response entries at any common scale -/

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

theorem mean_six {R S : Type*} [NatCast R] [Add R] [Sub R] [Mul R]
    [NatCast S] [Add S] [Sub S] [Mul S] {P : R → S → Prop}
    {r : ℕ → R} {s : ℕ → S} {a b c : R} {A B C : S} (T : Rules P)
    (hr : Match P 6 r s) (ha : P a A) (hb : P b B) (hc : P c C) :
    P (meanSlot r a b c) (meanSlot s A B C) := by
  have ht := T.recursion 6 hr ha hb
  have hf : Match P 6
      (fun i => conv (meanAux r a b 6) (meanAux r a b 6) i - (if i = 2 then c else ((0:ℕ):R)))
      (fun i => conv (meanAux s A B 6) (meanAux s A B 6) i - (if i = 2 then C else ((0:ℕ):S))) := by
    intro i hi
    refine T.sub (T.times ht ht i hi) ?_
    split
    · exact hc
    · exact T.num 0
  unfold meanSlot
  apply T.times (T.times ht (T.times (T.times hf hf) hf)) _ 5 (by decide)
  exact fun i hi => T.sub (hf i hi) (T.derivative hf i hi)

structure Observed (O : ValuationSubring K) (v z : K) (h : K[X]) (d : K)
    (x : ℕ → ResidueField O) : Prop where
  mean : form x 0 = 0
  second : ∀ i < 4, Red O (d*(v⁻¹^(2+i)*(6*low2 h.coeff 1 v z (2+i)))) (form x (1+i))
  third : ∀ i < 3, Red O (d*(v⁻¹^(3+i)*(2*low3 h.coeff 1 v z (3+i)))) (form x (5+i))

theorem sample.observed [CharZero K] [CharP (ResidueField O) 7] (s : sample O v z h d x)
    (pr : Profile O f g h r t l w v z c e W) (sol : Solid O r c)
    (hb : Bands O (Good.dilate v⁻¹ w) β) : Observed O v z h d x := by
  have hr := s.frame.rules
  have ht := s.seed pr sol hb
  have hz := s.gap_track pr.gap
  have hn := hr.num 1
  have he : z = v^2*(v⁻¹^2*z) := by have hv := pr.nz; field_simp
  have hh : Stretch v h.coeff (front v h) := Stretch.root pr.nz h
  constructor
  · have hm := s.read (mean_six hr ht hn hn hz) check_mean
    have hu := hh.mean he
    rw [pr.stage.source.sys.mean] at hu
    have ha := (mul_eq_zero.mp hu.symm).resolve_left (pow_ne_zero _ pr.nz)
    simp only [Nat.cast_one,ha,mul_zero] at hm
    exact hm.unique (Red.zero O)
  · intro i hi
    have hu := s.read (hr.mul (hr.num 6) (hr.second (by decide) ht hn hn hz (2+i) (by omega)))
      (check_second ⟨i,hi⟩)
    rw [(hh.second he) (2+i),mul_left_comm (6:K),invert pr.nz]
    simpa using hu
  intro i hi
  have hu := s.read (hr.mul (hr.num 2) (hr.third (by decide) ht hn hn hz (3+i) (by omega)))
    (check_third ⟨i,hi⟩)
  rw [(hh.third he) (3+i),mul_left_comm (2:K),invert pr.nz]
  simpa using hu

end Fine

end Short

end J2.ThreeNinetyOne.Eleven
