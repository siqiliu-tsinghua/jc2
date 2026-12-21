module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualFar

/-! # Extract a transverse factor and evaluate the remaining powers at the pole scale -/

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

variable {S T Q : ResidueField O} {m : Mon} {τ : Terms}

variable {δ : K} {I J : ResidueField O}

variable {ε : K} {R : ResidueField O}


variable {η : Point (ResidueField O)}

namespace Far

def size (m : Mon) : ℕ := if front m = m.1 then 2 else 1

def slot (η : Point K) (m : Mon) : K :=
  if m.2.1 ≠ 0 then η.t else if m.2.2.1 ≠ 0 then η.a else
  if m.2.2.2.1 ≠ 0 then η.b else if m.2.2.2.2.1 ≠ 0 then η.c else η.s

def valid (n : ℕ) (m : Mon) := size m ≤ front m ∧ n+size m ≤ level m

instance (n) (m) : Decidable (valid n m) := by unfold valid; infer_instance

def keep (n : ℕ) (m : Mon) := decide (n+size m = level m ∧ front m = size m)

def lead (η : Point K) (m : Mon) := slot η m*η.j^m.2.2.2.2.2.1*η.k^m.2.2.2.2.2.2

def pair (η : Point K) : Point K := ⟨0,0,0,0,0,η.j,η.k⟩

theorem pair_value (η : Point K) (m : Mon) :
    (pair η).value m = if front m = 0 then η.j^m.2.2.2.2.2.1*η.k^m.2.2.2.2.2.2 else 0 := by
  by_cases he : front m = 0
  · rw [ite_eq_left he]
    unfold front at he
    simp only [Point.value,pair,← pow_add,he,pow_zero,one_mul]
  rw [ite_eq_right he]
  unfold front at he
  simp only [Point.value,pair,← pow_add,zero_pow he,zero_mul]

namespace Frame
variable (fr : Frame O h v z ξ δ p e S T A B F η R)
include fr

theorem first_zero (ha : Red O (δ^2*a) D) : Red O (p*a) 0 := by
  convert fr.big.gap.mul ha using 1
  · have hd := fr.st.nz
    field_simp
  rw [zero_mul]

theorem scaled (m : Mon) : Red O (p^level m*ξ.value m) ((pair η).value m) :=
  scale_value (η:=pair η) _ (fr.first_zero fr.st.first.s) (fr.first_zero fr.st.first.t)
    (fr.first_zero fr.st.first.a) (fr.first_zero fr.st.first.b) (fr.first_zero fr.st.first.c)
    fr.big.i fr.big.j m

theorem peel (hm : size m ≤ front m) :
    ∃ r : Mon, front m = size m+front r ∧ level m = size m+level r ∧
      m.2.2.2.2.2.1 = r.2.2.2.2.2.1 ∧ m.2.2.2.2.2.2 = r.2.2.2.2.2.2 ∧
        ∃ y, Red O (e*y) (slot η m) ∧ ξ.value m = y*ξ.value r := by
  obtain ⟨s,t,a,b,c,i,j⟩ := m
  cases t with
  | succ t =>
    refine ⟨(s,t,a,b,c,i,j),?_,?_,rfl,rfl,ξ.t,?_,?_⟩
    · unfold size; rw [ite_eq_right (by simp only [front]; omega)]; simp only [front]; omega
    · unfold size; rw [ite_eq_right (by simp only [front]; omega)]; simp only [level]; omega
    · simpa [slot] using fr.t
    simp only [Point.value,pow_succ]
    ring
  | zero =>
  cases a with
  | succ a =>
    refine ⟨(s,0,a,b,c,i,j),?_,?_,rfl,rfl,ξ.a,?_,?_⟩
    · unfold size; rw [ite_eq_right (by simp only [front]; omega)]; simp only [front]; omega
    · unfold size; rw [ite_eq_right (by simp only [front]; omega)]; simp only [level]; omega
    · simpa [slot] using fr.a
    simp only [Point.value,pow_succ]
    ring
  | zero =>
  cases b with
  | succ b =>
    refine ⟨(s,0,0,b,c,i,j),?_,?_,rfl,rfl,ξ.b,?_,?_⟩
    · unfold size; rw [ite_eq_right (by simp only [front]; omega)]; simp only [front]; omega
    · unfold size; rw [ite_eq_right (by simp only [front]; omega)]; simp only [level]; omega
    · simpa [slot] using fr.b
    simp only [Point.value,pow_succ]
    ring
  | zero =>
  cases c with
  | succ c =>
    refine ⟨(s,0,0,0,c,i,j),?_,?_,rfl,rfl,ξ.c,?_,?_⟩
    · unfold size; rw [ite_eq_right (by simp only [front]; omega)]; simp only [front]; omega
    · unfold size; rw [ite_eq_right (by simp only [front]; omega)]; simp only [level]; omega
    · simpa [slot] using fr.c
    simp only [Point.value,pow_succ]
    ring
  | zero =>
  simp [size,front] at hm
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨(s,0,0,0,0,i,j),?_,?_,rfl,rfl,ξ.s^2,?_,?_⟩
  · simp [size,front]
  · simp [size,front,level]; omega
  · simpa [slot] using fr.s
  simp only [Point.value,pow_add]
  ring

theorem term (hm : valid n m) :
    Red O (p^n*e*ξ.value m) (if keep n m then lead η m else 0) := by
  obtain ⟨r,hf,hl,hi,hj,y,hy,he⟩ := fr.peel hm.1
  rw [he,show p^n*e*(y*ξ.value r) = e*y*(p^n*ξ.value r) by ring]
  have hn := hm.2
  simp only [keep,decide_eq_true_eq,lead,hi,hj]
  rcases (show n ≤ level r by omega).eq_or_lt with hh | hh
  · rw [hh]
    have ht := hy.mul (fr.scaled r)
    rw [pair_value] at ht
    by_cases hr : front r = 0
    · rw [ite_eq_left ⟨by omega,by omega⟩,mul_assoc (slot η m)]
      rwa [ite_eq_left hr] at ht
    rw [ite_eq_right (by omega)]
    rwa [ite_eq_right hr,mul_zero] at ht
  rw [ite_eq_right (by omega)]
  simpa only [mul_zero] using hy.mul (Fold.lower fr.big.nz fr.big.small (fr.scaled r) hh)

end Frame

end Far

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
