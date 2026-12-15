module

public import J2.MixedOrbit.Ninth
public import J2.MixedOrbit.Angular
public import J2.OuterFour.Truncation

/-! # A common family with weights one through three at both centres -/

@[expose] public section
noncomputable section
namespace J2.MixedOrbit
open Polynomial OuterFour

variable {K : Type*} [Field K] {H f g u v h N M T : K[X]} {z J r a b c d k w t : K}

def lead (z : K) : K[X] := (X-1)^4*X^2*(X-C z)
def divisor (z : K) : K[X] := X*(X-1)^2*(X-C z)

/-- The base variation and the root of the shape equation have weight zero. -/
structure Fixed (K : Type*) where
  rate : K
  accel : K
  third : K
  shape : K

structure Moving (K : Type*) where
  b : K
  d : K
  k : K

structure Family (K : Type*) [Field K] where
  outer : Moving K
  inner : Moving K
  time : K
  lin : K[X]
  first : K[X]
  rest : K[X]
  second : K[X]
  cubic : K[X]
  third : K[X]

variable {o i : Fixed K} {s : Family K}

def Family.quad (s : Family K) (z : K) := divisor z*s.rest

def Family.Vanish (s : Family K) : Prop :=
  s.outer.b = 0 ∧ s.outer.d = 0 ∧ s.outer.k = 0 ∧
  s.inner.b = 0 ∧ s.inner.d = 0 ∧ s.inner.k = 0 ∧ s.time = 0 ∧
  s.lin = 0 ∧ s.first = 0 ∧ s.rest = 0 ∧ s.second = 0 ∧ s.cubic = 0 ∧ s.third = 0

def ChartAt (z p : K) (o : Fixed K) (m : Moving K) (s : Family K) :=
  Local p (lead z) s.lin (s.quad z) s.cubic o.rate o.accel m.b o.third m.d m.k o.shape

def Head (z : K) (o : Fixed K) (s : Family K) :=
  Truncation (lead z) s.lin (s.quad z) s.first s.second s.time s.outer.k
    o.rate o.accel s.outer.b o.third s.outer.d o.shape

structure Equations (z : K) (o i : Fixed K) (s : Family K) : Prop where
  basic : Head z o s
  outer : ChartAt z 1 o s.outer s
  inner : ChartAt z 0 i s.inner s
  dr : s.rest.natDegree ≤ 11
  dh : s.cubic.natDegree ≤ 20
  dn : s.third.natDegree ≤ 23
  third : Three (lead z) s.lin (s.quad z) s.cubic s.third
  tail : (Physical.tail s.time (lead z) s.lin s.cubic).natDegree ≤ 10
  simple : s.cubic.eval z = 0

theorem degree (z : K) : (lead z).natDegree = 7 := by
  have hy : (X-1:K[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:K)
  rw [lead,natDegree_mul (mul_ne_zero (pow_ne_zero 4 hy) (pow_ne_zero 2 X_ne_zero))
    (X_sub_C_ne_zero z),natDegree_mul (pow_ne_zero 4 hy) (pow_ne_zero 2 X_ne_zero),
    natDegree_X_pow,natDegree_pow,natDegree_X_sub_C,← map_one (C : K →+* K[X]),natDegree_X_sub_C]

theorem factor (g : Problem 4 (X-C z) f u v h t J) :
    ∃ V, v = divisor z*V ∧ V.natDegree ≤ 11 := by
  have hf : f = lead z := g.face_eq
  have hd : lead z ∣ v*(X*(X-1)^2) := by simpa [hf,cover] using g.pole
  have hy : (X-1:K[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:K)
  have hx := mul_ne_zero X_ne_zero (pow_ne_zero 2 hy)
  obtain ⟨V,hv⟩ := hd
  have he : v = divisor z*V := by
    apply mul_right_cancel₀ hx
    rw [hv,lead,divisor]
    ring
  refine ⟨V,he,?_⟩
  by_cases hn : V = 0
  · simp [hn]
  have hc := g.system.dv
  rw [he,divisor,natDegree_mul (mul_ne_zero hx (X_sub_C_ne_zero _)) hn,
    natDegree_mul hx (X_sub_C_ne_zero z),natDegree_mul X_ne_zero (pow_ne_zero 2 hy),
    natDegree_X,natDegree_pow,natDegree_X_sub_C,show (X-1:K[X]).natDegree = 1 by
      simpa using natDegree_X_sub_C (1:K)] at hc
  omega

theorem equations [CharZero K] (g : Problem 4 H f u v h t J) :
    ∃ (z : K) (o i : Fixed K) (s : Family K), Check.Horner.val z ninth = 0 ∧ Equations z o i s ∧ s.outer.k = 1 := by
  obtain ⟨z,rfl,hz,h₀⟩ := position g
  obtain ⟨V,hv,dv⟩ := factor g
  obtain ⟨k,_,hi⟩ := g.inner rfl
  obtain ⟨r,a,b,c,d,w,h₁⟩ := complete g.outer
  obtain ⟨r',a',b',c',d',w',h₂⟩ := complete hi
  obtain ⟨N,hN,dN⟩ := g.system.first
  obtain ⟨M,hM,dM⟩ := g.system.second
  obtain ⟨T,hT,dT⟩ := g.third
  have hf : f = lead z := g.face_eq
  subst f v
  exact ⟨z,⟨r,a,c,w⟩,⟨r',a',c',w'⟩,⟨⟨b,d,1⟩,⟨b',d',k⟩,t,u,N,V,M,h,T⟩,hz,
    ⟨⟨g.system.du,g.system.dv,dN,dM,hN,hM,g.system.quad,h₁.head⟩,h₁,h₂,dv,
      h_degree g.system (degree z).le,dT,hT,g.system.cube,h₀⟩,rfl⟩

end J2.MixedOrbit
