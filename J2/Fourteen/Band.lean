module

public import J2.Fourteen.Rows

/-! # Eliminating the second translation without dividing by a root coefficient -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial Good

variable {K : Type*} [Field K] {f g w p R Z W : K[X]}
    {κ J u v a b c d μ : K} {i j k m n : ℕ}

section
variable {A : Type*} [CommRing A]

def a₁ (w : A[X]) := 7*(-81*w.coeff 2+65*w.coeff 1^2)
def a₀ (w : A[X]) := 7*(99*w.coeff 3+65*w.coeff 1*w.coeff 2)
def a₂ (w : A[X]) := 7*(1305*w.coeff 5-65*w.coeff 1*w.coeff 4)

def b₁ (w : A[X]) := 114*response w 2+1520*w.coeff 1*(w^7).coeff 20
def b₀ (w : A[X]) := 228*response w 3+1520*w.coeff 2*(w^7).coeff 20
def b₂ (w : A[X]) := 228*response w 5-1520*w.coeff 4*(w^7).coeff 20

/-- The four rows after eliminating the same second translation.
The variables are kept homogeneous so they can be scaled before reduction. -/
structure Band (w : A[X]) (x h N u : A) : Prop where
  square : x*N = h^2
  one : 2394*N-1596*w.coeff 1*h+a₁ w*x+b₁ w*u = 0
  zero : 1596*w.coeff 1*N-3192*w.coeff 2*h+a₀ w*x+b₀ w*u = 0
  minus : 343*w.coeff 4*x+19*response w 4*u = 0
  last : 6384*w.coeff 4*h+a₂ w*x+b₂ w*u = 0
end

def Test (w : K[X]) : Prop := ∃ x h N u : K, u ≠ 0 ∧ Band w x h N u

theorem FiveRows.band (he : FiveRows w v c d μ) (hw : w.coeff 0 = 1) :
    Band w (32*v^2) (8*v*c) (2*c^2) μ := by
  have h₁ := he 1 (by decide)
  have h₂ := he 2 (by decide)
  have h₃ := he 3 (by decide)
  have h₄ := he 4 (by decide)
  have h₅ := he 5 (by decide)
  rw [response_one hw] at h₁
  norm_num [takeRow,hw] at h₁ h₂ h₃ h₄ h₅
  constructor
  · ring
  · unfold a₁ b₁
    linear_combination 6*h₂-4*w.coeff 1*h₁
  · unfold a₀ b₀
    linear_combination 12*h₃-4*w.coeff 2*h₁
  · linear_combination h₄
  · unfold a₂ b₂
    linear_combination 12*h₅+4*w.coeff 4*h₁

theorem Packet.test [CharZero K] [IsAlgClosed K] (h : Packet f W Z v c d)
    (ha : Angle f g J) (hj : GD.Jet 1 4 25 f w) : Test w := by
  have he := h.rows hj
  exact ⟨_,_,_,_,he.nonzero h.unit (ha.nonzero hj (by decide) (.inr rfl)),
    he.band (by rw [coeff_zero_eq_eval_zero,hj.value])⟩

theorem response_dilate (a : K) (w : K[X]) (i : ℕ) :
    response (Good.dilate a w) i = response w i*a^(19+i) := by
  rw [response,response,← map_pow,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [coeff_dilate,coeff_dilate,show 19+i = 20+j+(i-(j+1)) by omega,pow_add]
  ring

theorem Test.change (h : Test w) (a : K) : Test (Good.dilate a w) := by
  obtain ⟨x,y,N,u,hu,he⟩ := h
  obtain ⟨hs,h1,h0,hm,hl⟩ := he
  refine ⟨x*a^19,y*a^20,N*a^21,u,hu,?_⟩
  unfold a₁ b₁ at h1
  unfold a₀ b₀ at h0
  unfold a₂ b₂ at hl
  constructor
  · linear_combination a^40*hs
  · simp only [a₁,b₁,response_dilate,← map_pow,coeff_dilate]
    linear_combination a^21*h1
  · simp only [a₀,b₀,response_dilate,← map_pow,coeff_dilate]
    linear_combination a^22*h0
  · rw [coeff_dilate,response_dilate]
    linear_combination a^23*hm
  · simp only [a₂,b₂,response_dilate,← map_pow,coeff_dilate]
    linear_combination a^24*hl

def Trial (f : K[X]) := ∀ w : K[X], GD.Jet 1 4 25 f w → Test w

theorem Trial.change (h : Trial f) (ha : a ≠ 0) : Trial (Good.dilate a f) := by
  intro w hw
  have he (p : K[X]) : Good.dilate a⁻¹ (Good.dilate a p) = p := by
    ext i
    rw [coeff_dilate,coeff_dilate,mul_assoc,← mul_pow,mul_inv_cancel₀ ha,one_pow,mul_one]
  have hj := jet_dilate hw a⁻¹
  rw [he] at hj
  have hu := (h _ hj).change a
  rwa [show Good.dilate a (Good.dilate a⁻¹ w) = w by
    ext i
    rw [coeff_dilate,coeff_dilate,mul_assoc,← mul_pow,inv_mul_cancel₀ ha,one_pow,mul_one]] at hu

end J2.Fourteen
