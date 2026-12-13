module

public import J2.TwoRoots.Eval
public import J2.Local.Bracket

/-! # Differentiating identities obtained by clearing denominators

A witness consists of one denominator and the two polynomial identities
for a fraction and its derivative. Only the final derivative of a
polynomial needs to be read back from the fraction field.
-/

@[expose] public section
noncomputable section
namespace J2.TwoRoots
open MvPolynomial

variable {K : Type*} [Field K] {P : Plane K} {i : Fin 2}
  {f g a b : RatPlane K}

def Differential (i : Fin 2) (f a : RatPlane K) : Prop :=
  ∃ A B : Plane K, embed K B ≠ 0 ∧ embed K A = embed K B*f ∧
    embed K (pderiv i A) = embed K (pderiv i B)*f + embed K B*a

namespace Differential

theorem of_poly (i : Fin 2) (P : Plane K) :
    Differential i (embed K P) (embed K (pderiv i P)) :=
  ⟨P,1,by simp⟩

theorem read (h : Differential i f a) (he : embed K P = f) :
    embed K (pderiv i P) = a := by
  obtain ⟨A,B,hb,ha,h'⟩ := h
  rw [← he,← map_mul] at ha
  rw [inj K ha,pderiv_mul,map_add,map_mul,map_mul,← he] at h'
  apply mul_left_cancel₀ hb
  linear_combination h'

theorem exists_div (i : Fin 2) (A : Plane K) {B : Plane K} (h : embed K B ≠ 0) :
    ∃ a : RatPlane K, Differential i (embed K A / embed K B) a := by
  refine ⟨(embed K (pderiv i A) - embed K (pderiv i B)*(embed K A / embed K B))/embed K B,
    A,B,h,(mul_div_cancel₀ _ h).symm,?_⟩
  rw [mul_div_cancel₀ _ h,add_sub_cancel]

theorem mul (h : Differential i f a) (k : Differential i g b) :
    Differential i (f*g) (a*g+f*b) := by
  obtain ⟨A,B,hb,ha,h'⟩ := h
  obtain ⟨U,V,hv,hu,k'⟩ := k
  refine ⟨A*U,B*V,by rw [map_mul]; exact mul_ne_zero hb hv,?_,?_⟩
  · rw [map_mul,map_mul,ha,hu]; ring
  · simp only [pderiv_mul,map_add,map_mul,ha,hu,h',k']
    ring

theorem add (h : Differential i f a) (k : Differential i g b) :
    Differential i (f+g) (a+b) := by
  obtain ⟨A,B,hb,ha,h'⟩ := h
  obtain ⟨U,V,hv,hu,k'⟩ := k
  refine ⟨A*V+B*U,B*V,by rw [map_mul]; exact mul_ne_zero hb hv,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,ha,hu]; ring
  · simp only [pderiv_mul,map_add,map_mul,ha,hu,h',k']
    ring

theorem chain (h : Differential i f a) (k : Differential i g b) (P : Plane K) :
    Differential i (atPair (base K) f g P)
      (atPair (base K) f g (pderiv 0 P)*a + atPair (base K) f g (pderiv 1 P)*b) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [pderiv_C,at_C,map_zero,zero_mul,add_zero]
    have hh := of_poly i (C c : Plane K)
    rw [pderiv_C,map_zero] at hh
    exact hh
  | add p q hp hq =>
    simp only [map_add,add_mul]
    convert hp.add hq using 1
    ring
  | mul_X p j ih =>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · have hh := ih.mul h
      simp only [pderiv_mul,map_add,map_mul,← show x K = X 0 from rfl,at_x,
        show pderiv 0 (x K) = 1 by simp [x],show pderiv 1 (x K) = 0 by simp [x],
        map_zero,map_one]
      convert hh using 1
      ring
    · have hh := ih.mul k
      simp only [pderiv_mul,map_add,map_mul,← show y K = X 1 from rfl,at_y,
        show pderiv 1 (y K) = 1 by simp [y],show pderiv 0 (y K) = 0 by simp [y],
        map_zero,map_one]
      convert hh using 1
      ring

variable {n m : ℕ} {U V Q : Plane K} {c d : RatPlane K}

theorem radial_read (h : Differential 0 f a) (k : Differential 0 g b)
    (he : embed K U = embed K (x K)^n * atPair (base K) f g P) :
    embed K (radial n U) = -embed K (x K)^(n+1) *
      (atPair (base K) f g (pderiv 0 P)*a + atPair (base K) f g (pderiv 1 P)*b) := by
  have hd := ((of_poly 0 (x K^n)).mul (h.chain k P)).read (P := U) (by rw [map_pow,he])
  rw [radial,map_sub,map_mul,map_mul,hd,he,pderiv_pow,show pderiv 0 (x K) = 1 by simp [x]]
  cases n <;> simp [pow_succ]
  ring

theorem vertical_read (h : Differential 1 f a) (k : Differential 1 g b)
    (he : embed K U = embed K (x K)^n * atPair (base K) f g P) :
    embed K (pderiv 1 U) = embed K (x K)^n *
      (atPair (base K) f g (pderiv 0 P)*a + atPair (base K) f g (pderiv 1 P)*b) := by
  have hd := ((of_poly 1 (x K^n)).mul (h.chain k P)).read (P := U) (by rw [map_pow,he])
  rw [hd,pderiv_pow,show pderiv 1 (x K) = 0 by simp [x],mul_zero,map_zero,zero_mul,zero_add,map_pow]

theorem bracket (ha : Differential 0 f a) (hb : Differential 0 g b)
    (hc : Differential 1 f c) (hd : Differential 1 g d)
    (hp : embed K U = embed K (x K)^n * atPair (base K) f g P)
    (hq : embed K V = embed K (x K)^m * atPair (base K) f g Q) :
    embed K (localJac n m U V) =
      -embed K (x K)^(n+m+1) * (a*d-c*b) * atPair (base K) f g (jac P Q) := by
  rw [localJac,map_sub,map_mul,map_mul,ha.radial_read hb hp,ha.radial_read hb hq,
    hc.vertical_read hd hp,hc.vertical_read hd hq,jac,map_sub,map_mul,map_mul]
  simp only [pow_add,pow_one]
  ring

end Differential

end J2.TwoRoots
