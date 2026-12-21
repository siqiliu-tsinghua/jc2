module

public import J2.ThreeNinetyOne.Eleven.ShortCoarse

/-! # Comparing the repeated columns at the cubic scale -/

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

variable {s : K} {y : ℕ → ResidueField O} {S T : ResidueField O}

namespace Coarse
open Common


variable (pr : Profile O f g h r t l w v z c e W)
  (hb : Bands O (Good.dilate v⁻¹ w) β)
  (sc : Scale O r v (β-1) (v⁻¹^2*z) c d x y S T) (hs : Red O (d*7) 0)
include pr hb sc hs

theorem scaled (hi : i < 12) :
    Red O (d*v^3*(6*low2 (Good.dilate v⁻¹ w).coeff 1 1 (v⁻¹^2*z) i))
      ((if i < 7 then 1 else W.coeff 7)*leading S T (i%7)) := by
  have hv := pr.stage.vel
  have hw := pr.stage.roots
  have hu : (Good.dilate v⁻¹ w).coeff 0 = 1 := by simp [coeff_dilate,hw.w0]
  have hh := PairRow.compute hb hu hw.large pr.gap.mem hi
  have h₇ : Red O (d*v^3*7) 0 := by
    simpa only [mul_right_comm d _ (v^3),zero_mul] using hs.mul (hv.pow 3)
  have h₁ := hh.scale h₇
  have ha : Red O (β-1) 0 := by simpa using hb.root.sub (Red.one O)
  have hl := small_row ha pr.gap sc.tilt sc.gap (by omega : i%7 < 7)
  have hk : Red O (if i < 7 then 1 else (Good.dilate v⁻¹ w).coeff 7)
      (if i < 7 then 1 else W.coeff 7) := by
    split
    · exact Red.one O
    exact hw.large.coeff _
  have ht := h₁.add (hk.mul hl)
  rw [zero_add] at ht
  convert ht using 1
  unfold PairRow.expected
  ring

theorem tail (hi : 3 < i) (hk : i < 12) :
    Red O (d*(6*low2 w.coeff 1 v z i)) 0 := by
  have he : z = v^2*(v⁻¹^2*z) := by have hn := pr.nz; field_simp
  have hr := (pr.stage.vel.pow (i-3)).mul (scaled pr hb sc hs hk)
  rw [zero_pow (by omega : i-3 ≠ 0),zero_mul] at hr
  rw [((Stretch.root pr.nz w).second he) i]
  convert hr using 1
  rw [show v^i = v^(i-3)*v^3 by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
  ring

variable [CharZero K] [CharP (ResidueField O) 7]

omit hb in
theorem recurrence (hi : i < 10) :
    Red O (d*(6*(low2 w.coeff 1 v z (2+i) + 2*back 7 (low2 w.coeff 1 v z) (2+i))))
      (diff x y i) :=
  recurrence_of_seven sc.first sc.second pr.stage hs hi

omit hb in
theorem initial (hi : i < 5) :
    Red O (d*(6*low2 w.coeff 1 v z (2+i))) (diff x y i) := by
  simpa [back,show ¬7 ≤ 2+i by omega] using recurrence pr sc hs (by omega : i < 10)

theorem pair (hi : i < 3) : diff x y i = 0 := by
  have hr := recurrence pr sc hs (by omega : i+7 < 10)
  rw [back,ite_eq_left (by omega : 7 ≤ 2+(i+7)),show 2+(i+7)-7=2+i by omega] at hr
  have he := (tail pr hb sc hs (by omega : 3 < 2+(i+7)) (by omega)).add
    ((Red.ofNat O 2).mul (initial pr sc hs (by omega : i < 5)))
  have hm := hr.eq he (by ring)
  rw [zero_add,show diff x y (i+7) = diff x y i by interval_cases i <;> rfl] at hm
  linear_combination -hm

theorem vanish (hi : i < 7) : diff x y i = 0 := by
  by_cases hj : i < 3
  · exact pair pr hb sc hs hj
  have h₀ : back 7 (low2 w.coeff 1 v z) (2+i) = 0 := by
    interval_cases i <;> norm_num [back,low2,peel,force2,move,pr.stage.roots.w0]
    ring
  have hr := recurrence pr sc hs (by omega : i < 10)
  rw [h₀,mul_zero,add_zero] at hr
  exact hr.eq (tail pr hb sc hs (by omega) (by omega)) rfl

theorem centered : S = 0 ∧ T = 0 := by
  have hh (i) (hi : i < 2) : leading S T (2+i) = 0 := by
    have hu := initial pr sc hs (by omega : i < 5)
    rw [pair pr hb sc hs (by omega : i < 3)] at hu
    have hm := (pr.stage.vel.pow (1-i)).mul hu
    rw [mul_zero] at hm
    have hr := scaled pr hb sc hs (by omega : 2+i < 12)
    rw [ite_eq_left (by omega : 2+i < 7),one_mul,Nat.mod_eq_of_lt (by omega : 2+i < 7)] at hr
    apply hr.eq hm
    have he : z = v^2*(v⁻¹^2*z) := by have hn := pr.nz; field_simp
    rw [((Stretch.root pr.nz w).second he) (2+i)]
    interval_cases i <;> norm_num <;> ring
  have h₂ : 3*(S-T) = 0 := hh 0 (by decide)
  have h₃ : 3*S-2*T = 0 := hh 1 (by decide)
  have ht : T = 0 := by linear_combination h₃-h₂
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left (char_ne 3 (by decide))) |>.trans ht,ht⟩

end Coarse

end Short

end J2.ThreeNinetyOne.Eleven
