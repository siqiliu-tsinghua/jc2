module

public import J2.ThreeEightyFour.AtlasBracket
public import J2.Quartic.Plane

/-! # Five polynomial identities with their exact degree data -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Single21
open Polynomial

variable {K : Type*} [Field K] {a b c d e f g : Polynomial K} {u v z w J : K} {n : ℕ}
variable {P Q : Plane K} {h : ℕ}

def Degree (n : ℕ) : Prop := n = 8 ∨ n = 7 ∨ n = 6 ∨ n = 4

structure Equations (a b c d e f g : Polynomial K) (u v z w J : K) : Prop where
  fourth : 2*a*derivative d-3*derivative a*d = C J*X
  third : 2*a*derivative e+b*derivative d-2*derivative a*e-3*derivative b*d = C J*C w
  second : 2*a*derivative f+b*derivative e-derivative a*f-2*derivative b*e-
    3*derivative c*d = C J*C z
  first : 2*a*derivative g+b*derivative f-derivative b*f-2*derivative c*e = C J*C v
  last : b*derivative g-derivative c*f = C J*C u

structure System (n : ℕ) (a b c d e f g : Polynomial K) (u v z w J : K) : Prop
    extends Equations a b c d e f g u v z w J where
  degree : Degree n
  coeff : Coefficients u v z w
  jn : J ≠ 0
  da : a.natDegree = 2*n
  db : b.natDegree ≤ n+8
  dc : c.natDegree = 16
  dd : d.natDegree = 3*n
  de : e.natDegree ≤ 2*n+8
  df : f.natDegree ≤ n+16
  dg : g.natDegree ≤ 24
  a0 : a.coeff 0 = 0
  d0 : d.coeff 0 = 0
  b0 : b.coeff 0 = w*a.coeff 1
  e0 : e.coeff 0 = w*d.coeff 1

theorem ray_eq (u v z w J : K) :
    MvPolynomial.C J * ray u v z w =
      x K^4*vertical (C J*X)+x K^3*vertical (C J*C w)+x K^2*vertical (C J*C z)+
        x K^1*vertical (C J*C v)+x K^0*vertical (C J*C u) := by
  simp only [ray,cubic,map_mul,vertical_C,vertical_X]
  ring

theorem Table.rows (t : Table h P Q u v z w J) :
    Equations (coeffX P 2) (coeffX P 1) (border P) (coeffX Q 3) (coeffX Q 2)
      (coeffX Q 1) (border Q) u v z w J := by
  have hs : ∀ i : ℕ, 3 < i → coeffX Q i = 0 :=
    fun _ hi => t.right.width.coeffX_zero (by omega)
  have ht : ∀ i : ℕ, 2 < i → coeffX P i = 0 :=
    fun _ hi => t.left.width.coeffX_zero (by omega)
  have he := t.source
  rw [ray_eq] at he
  have h' := fun i => congrArg (fun f => coeffX f i) he
  have h₄ := h' 4
  have h₃ := h' 3
  have h₂ := h' 2
  have h₁ := h' 1
  have h₀ := h' 0
  simp only [coeffX_add,coeffX_x_vertical] at h₀ h₁ h₂ h₃ h₄
  simp only [jac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_dx] at h₀ h₁ h₂ h₃ h₄
  norm_num [hs,ht] at h₀ h₁ h₂ h₃ h₄
  exact ⟨by linear_combination h₄,by linear_combination h₃,by linear_combination h₂,
    by linear_combination h₁,by linear_combination h₀⟩

theorem Shape.row {m i j : ℕ} (t : Shape h m P) (hi : j+i*h = 8*m) :
    (coeffX P i).natDegree ≤ j := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeffX_coeff]
  by_contra hn
  have hw := t.top _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right,← Nat.cast_mul] at hw
  omega

theorem Shape.degree {m : ℕ} (t : Shape h m P) (hm : Mode h) :
    (coeffX P m).natDegree = (8-h)*m := by
  apply le_antisymm (t.row (by rcases hm with rfl|rfl|rfl|rfl <;> omega))
  apply le_natDegree_of_ne_zero
  rw [coeffX_coeff]
  exact MvPolynomial.mem_support_iff.mp t.last

theorem Table.system (t : Table h P Q u v z w J) :
    System (8-h) (coeffX P 2) (coeffX P 1) (border P) (coeffX Q 3) (coeffX Q 2)
      (coeffX Q 1) (border Q) u v z w J := by
  have hm := t.mode
  have hx : h ≤ 8 := by unfold Mode at hm; omega
  refine ⟨t.rows,?_,t.coeff,t.jn,?_,t.left.row (by omega),?_,?_,t.right.row (by omega),
    t.right.row (by omega),?_,?_,?_,?_,?_⟩
  · unfold Degree Mode at *; omega
  · rw [t.left.degree hm,mul_comm]
  · rw [← coeffX_zero]
    apply le_antisymm (t.left.row (by omega))
    exact le_natDegree_of_ne_zero (by rw [coeffX_coeff]; exact t.constant)
  · rw [t.right.degree hm,mul_comm]
  · rw [← coeffX_zero]; exact t.right.row (by omega)
  · rw [coeffX_coeff]; exact t.left.vanishes
  · rw [coeffX_coeff]; exact t.right.vanishes
  · rw [coeffX_coeff,coeffX_coeff]; exact t.bp
  · rw [coeffX_coeff,coeffX_coeff]; exact t.eq

end J2.ThreeEightyFour.Atlas
