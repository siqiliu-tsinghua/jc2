module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualGap

/-! # A comparison lemma for a root and two differently scaled speeds -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven Check.Packed Check.LinearMod
namespace Dual

variable {ξ : Point K}

variable {r s : ℕ → K} {x : ℕ → ResidueField O}

/-- When all normalized residual vectors are zero, no extra scaling is needed. -/
theorem force_small [IsAlgClosed K] (w : ℕ → K)
    (hv : ∀ (l : K) L (x : ℕ → ResidueField O), Red O l L →
      (∀ i < n, Red O (l*w i) (x i)) → ∀ i < n, x i = 0) :
    ∀ i < n, Red O (w i) 0 := by
  let y (i : Fin (n+1)) := if i.val < n then w i else 1
  have hy : y ⟨n,by omega⟩ ≠ 0 := by simp [y]
  obtain ⟨l,_,hm,j,hj⟩ := weighted O y (fun _ => 1) (fun _ => Nat.one_pos) ⟨_,hy⟩
  simp only [pow_one] at hm hj
  have hl : l ∈ O := by simpa [y] using hm ⟨n,by omega⟩
  obtain ⟨L,hL⟩ := Red.exists_of_mem hl
  let a (i : Fin (n+1)) : O := ⟨y i*l,hm i⟩
  let x (i : ℕ) := if hi : i < n then IsLocalRing.residue O (a ⟨i,by omega⟩) else 0
  have hr (i : ℕ) (hi : i < n) : Red O (l*w i) (x i) :=
    ⟨a ⟨i,by omega⟩,by simp [a,y,hi,mul_comm],by simp [x,hi]⟩
  have hz := hv l L x hL hr
  by_cases hj' : j.val < n
  · have he := hr j hj'
    rw [hz j hj',mul_comm,show w j*l = 1 by simpa [y,hj'] using hj] at he
    exact (zero_ne_one (he.unique (Red.one O))).elim
  have he : l = 1 := by simpa [y,hj'] using hj
  intro i hi
  simpa only [he,one_mul,hz i hi] using hr i hi

/-- The pivot and mean residuals are allowed to be negligible at the
requested scale. The two multipliers may have quite different sizes. -/
structure Compare (O : ValuationSubring K) (d : K) (r s : ℕ → K) (v u z a b : K) : Prop where
  actual : Match (Red O) 49 r (shape (ResidueField O))
  approx : Match (Red O) 49 s (shape (ResidueField O))
  fixed : ∀ i, i ≤ 5 ∨ i = 7 → Red O (d*(r i-s i)) 0
  first : Red O v 1
  second : Red O u 1
  small : Red O z 0
  left : Red O a 0
  right : Red O b 0
  kill : ∀ p, p = a ∨ p = b → Red O (d*p*z) 0
  mean : ∀ p, p = a ∨ p = b → Red O (d*p*(meanSlot r 1 v z-meanSlot s 1 u 0)) 0
  pivot : ∀ i < 42, Red O (d*(main r v z a b i-main s u 0 a b i)) 0

def errors (r s : ℕ → K) (v u a b : K) (i : ℕ) :=
  if i = 42 then a*(v-u) else if i = 43 then b*(v-u) else gapIndex r s i

namespace Compare

variable (c₀ : Compare O d r s v u z a b)
include c₀

theorem scale (hl : Red O p A) : Compare O (p*d) r s v u z a b := by
  refine ⟨c₀.actual,c₀.approx,?_,c₀.first,c₀.second,c₀.small,c₀.left,c₀.right,?_,?_,?_⟩
  · exact fun i hi => by simpa only [mul_assoc,mul_zero] using hl.mul (c₀.fixed i hi)
  · exact fun j hj => by simpa only [mul_assoc,mul_zero] using hl.mul (c₀.kill j hj)
  · exact fun j hj => by simpa only [mul_assoc,mul_zero] using hl.mul (c₀.mean j hj)
  exact fun i hi => by simpa only [mul_assoc,mul_zero] using hl.mul (c₀.pivot i hi)

variable [CharP (ResidueField O) 7]

theorem vanish (hx : ∀ i < 44, Red O (d*errors r s v u a b i) (x i)) :
    ∀ i < 44, x i = 0 := by
  have sc : Scaled O d r s x :=
    ⟨c₀.actual,c₀.approx,c₀.fixed,fun i hi => by
      simpa only [errors,ite_eq_right (show i ≠ 42 by omega),ite_eq_right (show i ≠ 43 by omega)]
        using hx i (by omega)⟩
  have he (i : ℕ) (hi : i = 42 ∨ i = 43) : x i = 0 := by
    rcases hi with rfl|rfl
    · have hd : Red O (d*a*(v-u)) (x 42) := by simpa [errors,mul_assoc] using hx 42 (by decide)
      exact sc.mean c₀.left c₀.first c₀.second c₀.small (c₀.kill a (.inl rfl)) hd (c₀.mean a (.inl rfl))
    have hd : Red O (d*b*(v-u)) (x 43) := by simpa [errors,mul_assoc] using hx 43 (by decide)
    exact sc.mean c₀.right c₀.first c₀.second c₀.small (c₀.kill b (.inr rfl)) hd (c₀.mean b (.inr rfl))
  have hv (p : K) (hp : p = a ∨ p = b) : Close O (d*p) v u := by
    refine ⟨_,_,c₀.first,c₀.second,?_⟩
    rcases hp with rfl|rfl
    · simpa [errors,mul_assoc,he 42 (.inl rfl)] using hx 42 (by decide)
    simpa [errors,mul_assoc,he 43 (.inr rfl)] using hx 43 (by decide)
  have hz (p : K) (hp : p = a ∨ p = b) : Close O (d*p) z 0 :=
    ⟨_,_,c₀.small,Red.zero O,by simpa using c₀.kill p hp⟩
  have ht (i : ℕ) (hi : i < 42) : action 42 (packed jac) x i = 0 := by
    refine (sc.high hi).unique ?_
    have hr := c₀.pivot i hi
    unfold core
    unfold main at hr ⊢
    split at hr <;> rename_i h26
    · rw [ite_eq_left h26,ite_eq_left h26]
      exact hr
    simp only [ite_eq_right h26] at hr ⊢
    by_cases h35 : i < 35
    · simp only [ite_eq_left h35] at hr ⊢
      exact hr
    simp only [ite_eq_right h35] at hr ⊢
    by_cases h40 : i < 40
    · simp only [ite_eq_left h40] at hr ⊢
      let k := if i < 38 then i-35 else i-34
      have hk : k < 10 := by unfold k; split <;> omega
      have hm := (close_rules O (d*a)).second (by decide) (sc.low c₀.left)
        (Close.fixed (Red.one O)) (hv a (.inl rfl)) (hz a (.inl rfl)) (2+k) (by omega)
      unfold resp₂ at *
      convert hr.add ((Red.ofNat O 6).mul hm.red) using 1
      · simp only [k,Nat.cast_one]
        ring
      ring
    · simp only [ite_eq_right h40] at hr ⊢
      let k := if i = 40 then 0 else 2
      have hk : k < 10 := by unfold k; split <;> omega
      have hm := (close_rules O (d*b)).third (by decide) (sc.low c₀.right)
        (Close.fixed (Red.one O)) (hv b (.inr rfl)) (hz b (.inr rfl)) (3+k) (by omega)
      unfold resp₃ at *
      convert hr.add ((Red.ofNat O 2).mul hm.red) using 1
      · simp only [k,Nat.cast_one]
        ring
      ring
  intro i hi
  by_cases hl : i < 42
  · exact Dual.injective ht i hl
  exact he i (by omega)

variable [IsAlgClosed K]

theorem small_errors (hi : i < 44) :
    Red O (d*errors r s v u a b i) 0 := by
  refine force_small (n:=44) (fun j => d*errors r s v u a b j) ?_ i hi
  intro l L x hl hx
  exact (c₀.scale hl).vanish (fun j hj => by rw [mul_assoc];exact hx j hj)

theorem same : Match (Close O d) 49 r s := by
  intro i hi
  refine ⟨_,_,c₀.actual i hi,c₀.approx i hi,?_⟩
  by_cases h : i ≤ 5 ∨ i = 7
  · exact c₀.fixed i h
  by_cases h' : i = 6
  · subst i
    exact c₀.small_errors (by decide : 0 < 44)
  have hk : 8 ≤ i := by omega
  simpa only [errors,ite_eq_right (show i-7 ≠ 42 by omega),ite_eq_right (show i-7 ≠ 43 by omega),
    gapIndex,ite_eq_right (show i-7 ≠ 0 by omega),show 7+(i-7)=i by omega] using
    c₀.small_errors (show i-7 < 44 by omega)

theorem speed (hp : p = a ∨ p = b) : Close O (d*p) v u := by
  refine ⟨_,_,c₀.first,c₀.second,?_⟩
  rcases hp with rfl|rfl
  · simpa [errors,mul_assoc] using c₀.small_errors (by decide : 42 < 44)
  simpa [errors,mul_assoc] using c₀.small_errors (by decide : 43 < 44)

omit [IsAlgClosed K] [CharP (ResidueField O) 7] in
theorem dz (hp : p = a ∨ p = b) : Close O (d*p) z 0 :=
  ⟨_,_,c₀.small,Red.zero O,by simpa using c₀.kill p hp⟩

theorem narrow (hp : p = a ∨ p = b) : Match (Close O (d*p)) 49 r s := by
  have hr : Red O p 0 := by rcases hp with rfl|rfl; exact c₀.left; exact c₀.right
  exact fun i hi => (c₀.same i hi).scale hr

theorem remainder (hi : i < 10) :
    Red O (d*(rest r v z a b i-rest s u 0 a b i)) 0 := by
  unfold rest
  split
  · have ht := ((close_rules O d).far2 c₀.same (6+i) (by omega)).red
    have hl := ((close_rules O (d*a)).second (by decide) (c₀.narrow (.inl rfl))
      (Close.fixed (Red.one O)) (c₀.speed (.inl rfl)) (c₀.dz (.inl rfl)) (2+(6+i)) (by omega)).red
    unfold resp₂
    convert (Red.ofNat O 6).mul (((Red.nat O (37*38)).mul ht).sub hl) using 1 <;>
      simp only [Nat.cast_one,mul_zero,sub_zero]
    ring
  let k := if i = 9 then 9 else i-1
  have hk : k < 10 := by unfold k; split <;> omega
  have ht := (third10 (close_rules O d) c₀.same k hk).red
  have hl := ((close_rules O (d*b)).third (by decide) (c₀.narrow (.inr rfl))
    (Close.fixed (Red.one O)) (c₀.speed (.inr rfl)) (c₀.dz (.inr rfl)) (3+k) (by omega)).red
  unfold resp₃
  convert (Red.ofNat O 2).mul (((Red.nat O (31*32*33)).mul ht).sub hl) using 1 <;>
    simp only [Nat.cast_one,k,mul_zero,sub_zero]
  ring

theorem cross :
    Red O (d*(Twin.cross r v z b-
      (upper s 1-b*lower s u 0+(v-1)*(upper s 1-upper s 0)))) 0 := by
  have ht := (upper_rule (close_rules O d) c₀.same (Close.fixed c₀.first)).red
  have hl := (lower_rule (close_rules O (d*b)) (c₀.narrow (.inr rfl))
    (c₀.speed (.inr rfl)) (c₀.dz (.inr rfl))).red
  have hv : upper s v = upper s 1+(v-1)*(upper s 1-upper s 0) := by
    unfold upper Twin.slope
    ring
  rw [hv] at ht
  convert ht.sub hl using 1
  · simp only [Twin.cross,Twin.diff,upper,lower]
    ring
  ring

end Compare

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
