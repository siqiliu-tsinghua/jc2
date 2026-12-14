module

public import J2.TwoFiftyTwo.DoubleCover.Rows

/-! # The nine highest coefficients and the symmetric cubic -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open Check

variable {K : Type*} [Field K] {σ : ℕ → K}

def A := slot 0 0 2
def B := slot 0 0 1
def L := slot 1 0 1
def U := slot 1 0 2
def V := slot 2 0 0

structure Data (σ : ℕ → K) : Prop where
  sol : Solution σ system
  bn : value σ B ≠ 0
  jn : value σ jacobian ≠ 0
  high : Standard (value σ A) (value σ B)
  low : Short (value σ L) (value σ U)

theorem Normal.data {H N T : Plane K} {c d t D E J : K} (g : Normal H N T c d t D E J) :
    Data (inputs H N T J d c t D E) := by
  refine ⟨g.solution,?_,?_,?_,?_⟩
  · rw [B,readH (by decide) (by decide)]
    exact g.h.nz
  · rw [read_jacobian]
    obtain ⟨_,_,_,h,_⟩ := g.pair
    exact h.jn
  · simp (disch := decide) only [A,B,readH]
    exact g.top
  · simp (disch := decide) only [L,U,readN]
    exact g.low

def firstLines : Lines :=
  [(0,3,1),(0,4,1),(0,5,1),(0,6,1),(0,7,1),(0,8,1),(0,9,1),(0,10,1)]

variable [CharZero K]

theorem Data.vanish (h : Data σ) : value σ V = 0 := by
  have he := h.sol 0 2
  rw [show system 0 2 = [(B*B,V,-10)] by decide +kernel] at he
  simpa [rowValue,value_mul,h.bn] using he

def evenStart : Book :=
  [(V,1,[]),(A,1,[]),(B,1,[(1,1)]),(A*A,1,[]),(A*B,1,[]),(B*B,1,[(1,1)]),
   (L*A,1,[]),(U*A,1,[]),(L*B,1,[(L,1)]),(U*B,1,[(U,1)])]

def evenOut : Book :=
  [(0,1,[(L*U,1)]),(0,1,[(jacobian,1),(L^2,12),(U^2,-12)])]

def evenProof : List Cert :=
  [(273,[(1,1,-31),(3,1,4),(5,1,-7)]),(2,[(0,1,-1),(2,1,1),(4,1,-1),(6,1,1)])]

theorem even_check : stage system evenStart firstLines evenOut evenProof = true := by
  decide +kernel

theorem Data.even (h : Data σ) (ha : value σ A = 0) (hb : value σ B = 1) :
    value σ L * value σ U = 0 ∧ value σ jacobian = 12*(value σ U^2-value σ L^2) := by
  have hd : Holds σ evenStart := by
    intro f hf
    simp only [evenStart,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [eval_form,eval,value_mul,value_one,h.vanish,ha,hb]
  have hv := h.sol.step hd even_check
  have h₁ := hv _ List.mem_cons_self
  have h₂ := hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [eval_form,eval,value_mul,value_pow] at h₁ h₂
  simp [show value σ 0 = 0 by simp [value]] at h₁ h₂
  exact ⟨mul_eq_zero.mpr h₁,by linear_combination h₂⟩

def otherStart : Book :=
  [(V,1,[]),(A,1,[(1,1)]),(A*A,1,[(1,1)]),(A*B,1,[(B,1)]),
   (L*A,1,[(L,1)]),(U*A,1,[(U,1)])]

def otherOut : Book :=
  [(0,1,[(jacobian,5),(B*jacobian,-63),(B^2*jacobian,270),(B^3*jacobian,-405)]),
   (0,1,[(jacobian,-1),(B*L*U,-12),(B*U^2,6),(B^2*L*U,48),(B^2*U^2,-24)]),
   (0,1,[(L^2,1),(L*U,-2),(U^2,1),(B*L*U,4),(B*U^2,-3)])]

def otherProof : List Cert :=
  [(14,[(0,B^3,2835),(0,B^2,-1890),(0,B,441),(0,1,-35),
        (1,B^4,-810),(1,B^3,405),(1,B^2,-90),(1,B,7),(2,B^4,135),(2,B^3,-15),(2,B^2,1),
        (3,B^5,-54),(3,B^4,-36),(3,B^3,1),(4,B^5,63),(4,B^4,7),(5,B^6,-42),
        (5,B^5,-35),(6,B^6,91),(7,B^7,-182)]),
   (2,[(0,1,1),(1,B,-2),(2,B,1),(3,B^2,2),(3,B,-1),(4,B^2,-3),(4,B,1),
       (5,B^3,-2),(5,B^2,4),(5,B,-1),(6,B^3,5),(6,B^2,-5),(6,B,1),
       (7,B^4,2),(7,B^3,-9),(7,B^2,6),(7,B,-1)]),
   (12,[(1,1,-1),(2,1,1),(3,B,1),(3,1,-1),(4,B,-2),(4,1,1),
        (5,B^2,-1),(5,B,3),(5,1,-1),(6,B^2,3),(6,B,-4),(6,1,1),
        (7,B^3,1),(7,B^2,-6),(7,B,5),(7,1,-1)])]

theorem other_check : stage system otherStart firstLines otherOut otherProof = true := by
  decide +kernel

def modulus (b : K) := 5-63*b+270*b^2-405*b^3

theorem Data.other (h : Data σ) (ha : value σ A = 1) :
    modulus (value σ B) = 0 ∧
    value σ jacobian = 6*value σ B*(4*value σ B-1)*(2*value σ L*value σ U-value σ U^2) ∧
    (value σ L-value σ U)^2+value σ B*(4*value σ L*value σ U-3*value σ U^2) = 0 := by
  have hd : Holds σ otherStart := by
    intro f hf
    simp only [otherStart,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [eval_form,eval,value_mul,value_one,h.vanish,ha]
  have hv := h.sol.step hd other_check
  have h₁ := hv _ List.mem_cons_self
  have h₂ := hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h₃ := hv _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [eval_form,eval,value_mul,value_pow] at h₁ h₂ h₃
  simp [show value σ 0 = 0 by simp [value]] at h₁ h₂ h₃
  refine ⟨?_,by linear_combination -h₂,by linear_combination h₃⟩
  apply mul_left_cancel₀ h.jn
  unfold modulus
  linear_combination h₁

end J2.TwoFiftyTwo.DoubleCover
