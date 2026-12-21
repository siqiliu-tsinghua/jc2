module

public import J2.ThreeNinetyOne.Eleven.CubicArrays

/-! # Congruences for the six rows before normalization -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


def Near (O : ValuationSubring K) (b c : K) : Prop :=
  ∃ r R, Red O r R ∧ b = c+7*r

theorem ModSeven.slot (h : ModSeven O f g) (hi : i < 49) :
    Near O (f.coeff i) (g.coeff i) := by
  obtain ⟨r,R,hr,hf⟩ := h
  refine ⟨_,_,hr.coeff i,?_⟩
  rw [hf.coeff hi,coeff_add,← map_ofNat C 7,coeff_C_mul]

theorem Near.add (hb : Near O b c) (hd : Near O d e) :
    Near O (b+d) (c+e) := by
  obtain ⟨r,R,hr,rfl⟩ := hb
  obtain ⟨s,S,hs,rfl⟩ := hd
  exact ⟨_,_,hr.add hs,by ring⟩

theorem Near.sub (hb : Near O b c) (hd : Near O d e) :
    Near O (b-d) (c-e) := by
  obtain ⟨r,R,hr,rfl⟩ := hb
  obtain ⟨s,S,hs,rfl⟩ := hd
  exact ⟨_,_,hr.sub hs,by ring⟩

theorem Near.scale (hb : Near O b c) (hd : Red O d P) :
    Near O (d*b) (d*c) := by
  obtain ⟨r,R,hr,rfl⟩ := hb
  exact ⟨_,_,hd.mul hr,by ring⟩

theorem Near.mul (hb : Near O b c) (hd : Near O d e) (hu : Red O b P) (hv : Red O e Q) :
    Near O (b*d) (c*e) := by
  obtain ⟨r,R,hr,rfl⟩ := hb
  obtain ⟨s,S,hs,rfl⟩ := hd
  exact ⟨_,_,(hu.mul hs).add (hr.mul hv),by ring⟩

theorem Near.sum {s : Finset ℕ} {u v : ℕ → K} (hv : ∀ j ∈ s, Near O (u j) (v j)) :
    Near O (∑ j ∈ s, u j) (∑ j ∈ s, v j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,_,Red.zero O,by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (hv a (Finset.mem_insert_self ..)).add (ih fun j hj =>
      hv j (Finset.mem_insert_of_mem hj))

theorem Near.red (hb : Near O b c) (hd : Red O (d*7) 0) (hv : Red O (d*c) P) :
    Red O (d*b) P := by
  obtain ⟨r,R,hr,rfl⟩ := hb
  rw [mul_add,← mul_assoc d 7]
  simpa only [zero_mul,add_zero] using hv.add (hd.mul hr)

theorem near_front (hf : ModSeven O h (cubic p q^59)) (hi : i < 6) (j : ℕ) :
    Near O (front h i j) (eval2 p q 7 (frontArray i j)) := by
  rw [eval_front p q hi]
  exact (((hf.slot (by omega : i+2 < 49)).scale (Red.int O (coeffs i j).1)).add
    ((hf.slot (by omega : i+1 < 49)).scale (Red.int O (coeffs i j).2.1))).add
    ((hf.slot (by omega : i < 49)).scale (Red.int O (coeffs i j).2.2))

theorem near_tail [CharZero K] (hh : RedPoly O h H) (hp : Red O p 0) (hq : Red O q 0)
    (hf : ModSeven O h (cubic p q^59)) (ha : ModSeven O (h^7) (cubic p q^70))
    (hb : ModSeven O (5*(h^6*GD.radial h)) (cubic p q^69*GD.radial (cubic p q)))
    (hi : i < 6) : Near O (5*lastColumn h i) (eval2 p q 49 (tailArray i)) := by
  rw [eval_tail p q hi,lastColumn,Finset.mul_sum]
  refine Near.sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hl : 39+(i-j) < 49 := by omega
  have ht := (hb.slot hl).sub ((ha.slot hl).scale ((Red.ofNat O 5).mul (Red.nat O j)))
  rw [← map_ofNat C 5,coeff_C_mul] at ht
  have hc := red_cubic hp hq
  rw [mul_left_comm, mul_sub, ← mul_assoc (5:K)]
  exact (hf.slot (by omega : j < 49)).mul ht (hh.coeff _)
    (((hc.pow 69).mul hc.radial |>.coeff _).sub
      (((Red.ofNat O 5).mul (Red.nat O j)).mul ((hc.pow 70).coeff _)))

end DoublePlus

end J2.ThreeNinetyOne.Eleven
