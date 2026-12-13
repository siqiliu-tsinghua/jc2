module

public import J2.Eightfold.Residue
public import J2.Poles.Translate
public import J2.Poles.WideCap
public import J2.Poles.Descent
public import J2.Local.Right

/-! # Wide full columns with an eightfold root and simple remaining roots -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Column
open Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
  {m n γ p : ℕ} {f : Polynomial K} {J : K}
  (h : Column P Q f J)
include h

open Polynomial in
omit [CharZero K] [IsAlgClosed K] in
theorem tall : Tall P 6 2 (f^2) := by
  have hd := h.degree
  refine ⟨by decide,by decide,layer_border h.first (pow_ne_zero _ h.monic.ne_zero) _,
    ?_,by rw [natDegree_pow]; omega⟩
  intro z
  rw [natDegree_pow,order_pow h.monic.ne_zero]
  by_cases hz : z = 0
  · rw [hz,h.root]; omega
  have := h.simple z hz
  omega

theorem outer (hd : m = 2*f.natDegree) :
    Guides P 6 Q 9 9 ∧ OuterOrders P m 6 := by
  obtain ⟨hg,ht⟩ := h.tall.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) 9)
    h.jn (by decide : (↑(13:ℕ):ℤ) = 6+9-2) h.eqn
  refine ⟨hg,by decide,?_,?_⟩
  · apply MvPolynomial.mem_support_iff.mpr
    rw [← border_coeff,h.first,hd,← Polynomial.natDegree_pow,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (pow_ne_zero 2 h.monic.ne_zero)
  intro w A hw hx ha hp z
  obtain ⟨h₁,h₂⟩ := ht hw hx ha hp z
  omega

open MvPolynomial in
omit [CharZero K] [IsAlgClosed K] in
theorem shear {l : ℕ} (hl : 0 < l) (a : K) :
    Column (subst (x K) (shiftY l a) P) (subst (x K) (shiftY l a) Q) f J := by
  refine ⟨h.monic,h.degree,h.root,h.simple,?_,?_,h.jn,?_⟩
  · rw [border_shear P hl,h.first]
  · rw [border_shear Q hl,h.second]
  · rw [localJac_subst_y,h.eqn]; simp [shiftY,x,y]

theorem detect (hd : m = 2*f.natDegree) (hle : n = 3*f.natDegree) (hγ : 0 < γ)
    (ht : Table P Q R m n γ) : OuterWitness P m 6 γ := by
  have hm : 16 < m := by have := h.degree; omega
  have hx := Nat.mul_le_mul_left m (show 1 ≤ γ from hγ)
  have hy := Nat.mul_le_mul_left n (show 1 ≤ γ from hγ)
  rw [mul_one] at hx hy
  let G := m*γ-6
  let H := n*γ-9
  have he : 6+G = m*γ := by unfold G; omega
  have hf : 9+H = n*γ := by unfold H; omega
  have hj := ht.source h.source (by decide) he hf
  have hc : ((γ:ℤ)-2)*m ≤ G := by
    have he' : 6+(G:ℤ) = m*γ := by exact_mod_cast he
    rw [sub_mul,mul_comm (γ:ℤ)]; omega
  have hr := h.residue (ht.forward 30) hd
  have hl : G ≤ H+γ := by
    have h₁ := Nat.mul_le_mul_right γ (show m+3 ≤ n by omega)
    rw [Nat.add_mul] at h₁
    omega
  apply (h.outer hd).2.detect (by omega) ht hγ hj.single hc hr
    (d := H+γ-G) _ (by omega) (by omega)
  rw [Nat.sub_mul,one_mul]
  have := Nat.le_mul_of_pos_left γ (show 0 < m by omega)
  omega

theorem wide (hd : m = 2*f.natDegree) (hle : n = 3*f.natDegree) (hγ : 0 < γ)
    (ht : Table P Q R m n γ) (hp : 4 ≤ p) (hm : m = p*6+6) : False := by
  let A : Plane K → Prop := fun U => ∃ V S, Column U V f J ∧ Table U V S m n γ
  have ha : ∀ ⦃U⦄, A U → OuterWitness U m 6 γ := by
    rintro U ⟨V,S,g,hS⟩
    exact g.detect hd hle hγ hS
  obtain ⟨U,⟨V,S,g,hS⟩,hb⟩ := OuterWitness.descend (show 6 < m by omega)
    (by rw [hm]; exact dvd_add (dvd_mul_left _ _) (dvd_refl _)) A ha
    (by
      rintro U l z ⟨V,S,g,hS⟩ hl hu
      exact ⟨_,_,g.shear hl z,hS.shear hu z⟩)
    (fun _ h₁ => (ha h₁).cap_of_mono hp hm)
    (show A P from ⟨Q,R,h,ht⟩) hγ le_rfl ht.first
  have hh := g.outer hd
  exact g.impossible hb (hh.1.right (by decide) (by decide) hh.2.vertex (by omega)
    hb hS.monic.bound)

end J2.Eightfold.Column
