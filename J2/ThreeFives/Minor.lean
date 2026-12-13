module

public import J2.ThreeFives.Weights
public import J2.TwoHundred.Seven.Minor

/-! # An obstruction of weight twenty for the sevenfold angle -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Polynomial Good

open TwoHundred.Seven (minor det4 det4_relation euler_map euler_eq euler_dilate)

section
variable {R S : Type*} [CommRing R] [CommRing S]

def tail (f H : Polynomial R) (i : ℕ) := (f*TwoHundred.Seven.euler 5 f H).coeff (i+13)

def delta (f H : Polynomial R) := det4 (column (weightA 3) f) (column (weightB 3) f)
  (fun i => column weightC f (i+1)) (tail f H)

theorem column_map (w : Weight) (f : Polynomial R) (φ : R →+* S) (i : ℕ) :
    column w (f.map φ) i = φ (column w f i) := by
  simp only [column,map_sum,map_mul,map_intCast,coeff_map]

theorem delta_map (f H : Polynomial R) (φ : R →+* S) :
    delta (f.map φ) (H.map φ) = φ (delta f H) := by
  simp only [delta,det4,minor,column_map,tail,euler_map,← Polynomial.map_mul,coeff_map,
    map_add,map_sub,map_mul]

theorem singular {A B D T : ℕ → R} {a b d t : R}
    (h : ∀ i < 4, a*A i+b*B i+d*D i = t*T i) :
    a*det4 A B D T = 0 ∧ b*det4 A B D T = 0 := by
  constructor
  · apply det4_relation (b := -b) (d := -d) (t := t)
    intro i hi
    linear_combination h i hi
  · have he : det4 A B D T = -det4 B A D T := by unfold det4 minor; ring
    rw [he,mul_neg,neg_eq_zero]
    apply det4_relation (b := -a) (d := -d) (t := t)
    intro i hi
    linear_combination h i hi

end

variable {K : Type*} [Field K] {r s e i j k m n : ℕ} {J a b c L d h u v : K}
    {f g F G H I A B T W U V Z : Polynomial K}
local notation "D" => GD.radial

theorem column_dilate (w : Weight) (f : Polynomial K) (a : K) (i : ℕ) :
    column w (Good.dilate a f) i = column w f i*a^i := by
  rw [column,column,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [coeff_dilate,coeff_dilate]
  conv_rhs => arg 2; rw [← Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),pow_add]
  ring

theorem det_weight (A B U T : ℕ → K) (a : K) :
    det4 (fun i => A i*a^i) (fun i => B i*a^i)
      (fun i => U i*a^(i+1)) (fun i => T i*a^(i+13)) = det4 A B U T*a^20 := by
  unfold det4 minor
  ring

theorem delta_dilate (f H : Polynomial K) (a : K) :
    delta (Good.dilate a f) (Good.dilate a H) = delta f H*a^20 := by
  unfold delta
  rw [← det_weight]
  unfold det4 minor tail
  simp only [euler_dilate,← map_mul,coeff_dilate,column_dilate]

theorem Case.compatibility [CharZero K] (h : Case 3 4 f g J) :
    ∃ H, GD.Jet 5 3 13 f H ∧ H.natDegree < 13 ∧ delta f H = 0 := by
  obtain ⟨H,hj,hh⟩ := GD.jet_truncate 5 (by decide : 0 < 3) (by decide : 0 < 13)
    (show f.eval 0 = 1 by rw [← coeff_zero_eq_eval_zero,h.f0])
  obtain ⟨a,b,c,v,he,ha⟩ := h.relation hj hh
  refine ⟨H,hj,hh,?_⟩
  have hz : a*delta f H = 0 ∧ b*delta f H = 0 := by
    apply singular (d := c) (t := v)
    intro i hi
    simpa only [columnA,columnB,columnC,tail,euler_eq] using he i hi
  rcases ha with ha|hb
  · exact (mul_eq_zero.mp hz.1).resolve_left ha
  · exact (mul_eq_zero.mp hz.2).resolve_left hb

end J2.ThreeFives
