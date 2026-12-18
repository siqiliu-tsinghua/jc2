module

public import J2.Seven348.Triple.Reduction

/-! # Eliminating the four angular variations over the residue field -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {g h m n b c u w a o f l : K}

def firstM (g m : K) := 7*g+m
def secondM (g h m n : K) := 7*h+21*g^2+7*g*m+n
def firstD (g m c f : K) := 4*(-7*f-(10*m+63*g)*c)
def secondD (g h m n c f l : K) :=
  4*(-5*l-(51*g+8*m)*f-(72*h+69*g*m+11*n+180*g^2)*c)
def firstB (g m c b : K) := c*(m-3*g)+b
def secondB (g h m n c b : K) := c*(n-3*g*m-3*h+6*g^2)-2*g*b

structure Scalar (g h m n b c f l u w a o : K) : Prop where
  g₀ : 2*firstM g m-13*w = 0
  g₁ : 2*firstD g m c f-28*u+18*w*c = 0
  g₅ : 2*firstB g m c b+2*u+7*w*c = 0
  h₀ : secondM g h m n-4*w*firstM g m-3*o = 0
  h₁ : secondD g h m n c f l-8*u*firstM g m-3*w*firstD g m c f-20*a+4*o*c = 0
  h₅ : secondB g h m n c b+w*firstB g m c b+2*a+2*o*c = 0

variable [CharP K 17]

theorem Scalar.first (s : Scalar g h m n b c f l u w a o) :
    f = -8*b-5*c*g-5*c*m := by
  obtain ⟨h₀,h₁,h₅,_⟩ := s
  have hp : (17:K) = 0 := CharP.cast_eq_zero _ 17
  unfold firstM at h₀
  unfold firstD at h₁
  unfold firstB at h₅
  linear_combination -7*h₁+4*h₅-c*h₀+(-23*f-205*c*g-33*c*m+5*c*w-12*u)*hp

set_option maxHeartbeats 800000 in
theorem Scalar.second (s : Scalar g h m n b c f l u w a o) :
    l = 8*b*g-6*c*g^2-6*c*g*m-8*c*h+3*c*m^2-3*c*n := by
  obtain ⟨h₀,h₁,h₅,k₀,k₁,k₅⟩ := s
  have hp : (17:K) = 0 := CharP.cast_eq_zero _ 17
  simp only [firstM,secondM,firstD,secondD,firstB,secondB] at h₀ h₁ h₅ k₀ k₁ k₅
  linear_combination -6*k₁+8*k₅+3*c*k₀+(g-15*m)*h₅+(7*f-2*b-11*c*g+4*c*m)*h₀+
    (6*g-3*m)*h₁+(-8*a-58*f*g-22*f*m+35*f*w-7*l+o*c+2*b*g+2*b*m-2*b*w-
      73*c*g^2-165*c*g*m+258*c*g*w-101*c*h-13*c*m^2+55*c*m*w-16*c*n-10*g*u-6*m*u)*hp

end J2.Seven348.Triple
