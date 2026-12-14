module

public import J2.TwoRoots.Differential
public import J2.Coefficients.Scale

/-! # Evaluation of fractions on a polynomial graph at a regular point -/

@[expose] public section
noncomputable section
namespace J2.Section
open Polynomial TwoRoots

variable {K : Type*} [Field K] {P Q : Plane K} {A B D H R : Polynomial K}
    {f g : RatPlane K} {a b t : K}

def poly (K : Type*) [Field K] : Polynomial K →+* RatPlane K :=
  (embed K).comp along.toRingHom

theorem inject (K : Type*) [Field K] : Function.Injective (poly K) := by
  intro p q he
  have h : along p = along q := inj K he
  have hh := congrArg (fun F => slice F 0) h
  simpa [slice_along] using hh

theorem nz (h : A ≠ 0) : poly K A ≠ 0 := (map_ne_zero_iff _ (inject K)).mpr h

@[simp] theorem poly_C (c : K) : poly K (C c) = base K c := by
  change embed K (along (C c)) = _
  rw [along_C]
  rfl

@[simp] theorem poly_X : poly K X = embed K (x K) := by
  change embed K (along X) = _
  rw [along_X]

def graph (f : RatPlane K) := atPair (base K) (poly K X) f

/-- A rational expression regular at a given point with specified value. -/
def LocalValue (t : K) (f : RatPlane K) (a : K) : Prop :=
  ∃ A B : Polynomial K, B.eval t ≠ 0 ∧ poly K A = poly K B*f ∧ A.eval t = B.eval t*a

namespace LocalValue

theorem of_poly (t : K) (A : Polynomial K) : LocalValue t (poly K A) (A.eval t) :=
  ⟨A,1,by simp⟩

theorem number (t a : K) : LocalValue t (base K a) a := by
  simpa using of_poly t (C a)

theorem add (h : LocalValue t f a) (k : LocalValue t g b) : LocalValue t (f+g) (a+b) := by
  obtain ⟨A,B,hb,he,hv⟩ := h
  obtain ⟨U,V,hw,hu,ht⟩ := k
  refine ⟨A*V+B*U,B*V,by rw [eval_mul]; exact mul_ne_zero hb hw,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,he,hu]; ring
  rw [eval_add,eval_mul,eval_mul,eval_mul,hv,ht]; ring

theorem mul (h : LocalValue t f a) (k : LocalValue t g b) : LocalValue t (f*g) (a*b) := by
  obtain ⟨A,B,hb,he,hv⟩ := h
  obtain ⟨U,V,hw,hu,ht⟩ := k
  refine ⟨A*U,B*V,by rw [eval_mul]; exact mul_ne_zero hb hw,?_,?_⟩
  · rw [map_mul,map_mul,he,hu]; ring
  rw [eval_mul,eval_mul,hv,ht]; ring

theorem pair (h : LocalValue t f a) (k : LocalValue t g b) (P : Plane K) :
    LocalValue t (atPair (base K) f g P) (atPair (RingHom.id K) a b P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [at_C,at_C]; exact number _ _
  | add p q hp hq => rw [map_add,map_add]; exact hp.add hq
  | mul_X p i ih =>
    rw [map_mul,map_mul]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact ih.mul (by simpa only [← show x K = MvPolynomial.X 0 from rfl,at_x] using h)
    exact ih.mul (by simpa only [← show y K = MvPolynomial.X 1 from rfl,at_y] using k)

theorem read (h : LocalValue t f a) (he : poly K A = f) : A.eval t = a := by
  obtain ⟨U,V,hv,hu,hU⟩ := h
  rw [← he,← map_mul] at hu
  rw [inject K hu,eval_mul] at hU
  exact mul_left_cancel₀ hv hU

end LocalValue

theorem stable {U : RatPlane K → Prop} (hf : U f) (hg : U g)
    (hc : ∀ a, U (base K a)) (ha : ∀ {a b}, U a → U b → U (a+b))
    (hm : ∀ {a b}, U a → U b → U (a*b)) (P : Plane K) :
    U (atPair (base K) f g P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [at_C]; exact hc _
  | add p q hp hq => rw [map_add]; exact ha hp hq
  | mul_X p i ih =>
    rw [map_mul]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [← show x K = MvPolynomial.X 0 from rfl,at_x]; exact hm ih hf
    rw [← show y K = MvPolynomial.X 1 from rfl,at_y]; exact hm ih hg

end J2.Section
