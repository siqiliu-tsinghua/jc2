module

public import J2.OneFiftySix.Shift

/-!
# Returning from the fourfold cover

The quartic completing the second coordinate has no cubic term.
Its strict transform on the fourth slope is affine of degree one.
-/

@[expose] public section
noncomputable section
namespace J2.OneFiftySix
open MvPolynomial Cover TwoRoots

variable {K : Type*} [Field K] {P : Plane K} {e : ℕ} {a t u v : K}

def T (u v : K) := C u+C v*x K+x K^2*y K
def W (a u v : K) := C a+x K^2*T u v
def S (a t u v : K) := W a u v+C t*x K

def V (a u v : K) := -C (a^4)⁻¹*(4*C a^3*y K+6*C a^2*T u v^2+4*C a*x K^2*T u v^3+
  x K^4*T u v^4-8*C a^2*C u*T u v-4*C a*C u*x K^2*T u v^2-4*C a^2*C v*x K*T u v)

def b (a u : K) := -4*(a^4)⁻¹*a*u
def c (a v : K) := -4*(a^4)⁻¹*a^2*v
def quartic (a u v : K) := y K+C (a^4)⁻¹*x K^4+C (b a u)*x K^2+C (c a v)*x K
def result (a t u v : K) (e : ℕ) (P : Plane K) :=
  subst (x K+C t) (quartic a u v) (back 4 (e*13) P)

theorem quartic_id (ha : a ≠ 0) (u v : K) :
    x K^4*V a u v+C (a^4)⁻¹*W a u v^4+C (b a u)*x K^2*W a u v^2+
      C (c a v)*x K^3*W a u v = 1 := by
  have hi : C (a^4)⁻¹*C a^4 = (1:Plane K) := by
    rw [← map_pow,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ ha),map_one]
  simp only [W,V,T,b,c,map_neg,map_ofNat,map_mul,map_pow]
  linear_combination hi

theorem V_degree [CharZero K] (ha : a ≠ 0) (u v : K) :
    (border (V a u v)).natDegree = 1 := by
  have hi : border (V a u v) = Polynomial.C (-4*(a^4)⁻¹*a^3)*Polynomial.X+
      Polynomial.C (2*(a^4)⁻¹*a^2*u^2) := by
    norm_num [V,T,map_ofNat]
    ring
  rw [hi,Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · rw [Polynomial.natDegree_C_mul (by simp [ha]),Polynomial.natDegree_X]
  · rw [Polynomial.natDegree_C,Polynomial.natDegree_C_mul (by simp [ha]),Polynomial.natDegree_X]
    decide

theorem Piece.back_eval (h : Piece P e a t u v) (ha : a ≠ 0) :
    atPair (base K) (embed K (W a u v)/embed K (x K)) (embed K (V a u v)) (result a t u v e P) =
      (embed K (x K)^(e*13))⁻¹*embed K (subst (x K) (S a t u v) P) := by
  have hn : S a t u v ≠ 0 := fun he => by
    have hh := congrArg border he
    simp [S,W,ha] at hh
  have hu := sx_ne K
  have hs := (map_ne_zero_iff _ (inj K)).mpr hn
  rw [result,at_subst,map_add,at_x,at_C,quartic,map_add,map_add,map_add,at_y,
    map_mul,map_mul,map_mul,at_C,at_C,at_C,map_pow,map_pow,at_x,map_subst]
  have h₁ : embed K (W a u v)/embed K (x K)+base K t = embed K (S a t u v)/embed K (x K) := by
    simp only [S,map_add,map_mul,base,RingHom.comp_apply]
    field_simp
  have h₂ : embed K (V a u v)+base K (a^4)⁻¹*(embed K (W a u v)/embed K (x K))^4+
      base K (b a u)*(embed K (W a u v)/embed K (x K))^2+
      base K (c a v)*(embed K (W a u v)/embed K (x K)) = (embed K (x K)^4)⁻¹ := by
    have hv := congrArg (embed K) (quartic_id ha u v)
    simp only [map_add,map_mul,map_pow,map_one] at hv
    simp only [base,RingHom.comp_apply]
    field_simp
    simp only [one_div]
    linear_combination hv
  rw [h₁,h₂,h.cyclic.back_at _ hu hs]

def critical (e : ℕ) (P : Plane K) :=
  reindex (inward 4 1) (-(4*(↑(e*3:ℕ):ℤ))) 1 P

theorem Piece.pole (h : Piece P e a t u v) (ha : a ≠ 0) :
    atPair (base K) (embed K (W a u v)/embed K (x K)) (embed K (V a u v)) (result a t u v e P) =
      (embed K (x K)^e)⁻¹*embed K (critical e (near a t u v P)) := by
  have hh : subst (x K) (S a t u v) P =
      x K^(4*(e*3))*critical e (near a t u v P) := by
    have he := Residue.zoom_eq (a := 4) (b := 1) (m := 4*(e*3))
      (show Bound (inward 4 1) (near a t u v P) (-↑(4*(e*3):ℕ)) by
        rw [Nat.cast_mul,Nat.cast_ofNat]; exact h.low)
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at he
    rw [critical,← he]
    simp only [Residue.zoom,near,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C,
      pow_one,S,W,T]
    congr 2
    ring
  rw [h.back_eval ha,hh,map_mul,map_pow,show e*13 = e+4*(e*3) by omega,pow_add]
  have hn := sx_ne K
  field_simp

theorem Piece.edge [CharZero K] (h : Piece P e a t u v) (ha : a ≠ 0) :
    Bound (axis 0) (result a t u v e P) e ∧ (coeffX (result a t u v e P) e).natDegree = e*3 := by
  have hu : border (W a u v) = Polynomial.C a := by simp [W]
  have hr := V_degree ha u v
  have hb := Parabolic.pole_bound (h.pole ha) (hu.trans_ne (Polynomial.C_ne_zero.mpr ha)) hr
  refine ⟨hb,?_⟩
  have hc := congrArg border (Parabolic.pole_clear (h.pole ha) hb le_rfl)
  rw [Parabolic.clear_border,hu,← map_pow,Nat.sub_self,pow_zero,one_mul] at hc
  have hh : (border (critical e (near a t u v P))).natDegree = e*3 :=
    h.start.column_degree (a := 4) (b := 1) (by decide) (by decide) h.low
  rw [← hc,Polynomial.natDegree_C_mul (pow_ne_zero _ ha),Polynomial.natDegree_comp,hr,mul_one] at hh
  exact hh

end J2.OneFiftySix
