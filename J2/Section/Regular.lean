module

public import J2.Section.Value
public import J2.GD.Orders

/-! # Polynomiality from absence of finite poles -/

@[expose] public section
noncomputable section
namespace J2.Section
open Polynomial TwoRoots

variable {K : Type*} [Field K] {P Q : Plane K} {A B D H R : Polynomial K}
    {f g : RatPlane K} {a b t : K}

/-- All possible poles lie on D, with some finite common exponent. -/
def Over (D : Polynomial K) (f : RatPlane K) :=
  ∃ (n : ℕ) (A : Polynomial K), poly K A = poly K D^n*f

namespace Over

theorem of_poly (D A : Polynomial K) : Over D (poly K A) :=
  ⟨0,A,by simp⟩

theorem div (hd : D ≠ 0) (R : Polynomial K) (n : ℕ) :
    Over D (poly K R / poly K D^n) :=
  ⟨n,R,(mul_div_cancel₀ _ (pow_ne_zero _ (nz hd))).symm⟩

theorem mul (h : Over D f) (k : Over D g) : Over D (f*g) := by
  obtain ⟨m,A,ha⟩ := h
  obtain ⟨n,B,hb⟩ := k
  exact ⟨m+n,A*B,by rw [map_mul,ha,hb,pow_add]; ring⟩

theorem add (h : Over D f) (k : Over D g) : Over D (f+g) := by
  obtain ⟨m,A,ha⟩ := h
  obtain ⟨n,B,hb⟩ := k
  refine ⟨m+n,D^n*A+D^m*B,?_⟩
  rw [map_add,map_mul,map_mul,map_pow,map_pow,ha,hb,pow_add]
  ring

theorem apply (h : Over D f) (P : Plane K) : Over D (graph f P) :=
  stable (of_poly _ _) h (fun a => by rw [← poly_C]; exact of_poly _ _) add mul P

theorem polynomial [IsAlgClosed K] (h : Over D f) (hd : D ≠ 0)
    (hs : ∀ t : K, D.IsRoot t → ∃ a, LocalValue t f a) :
    ∃ A : Polynomial K, poly K A = f := by
  obtain ⟨m,A,ha⟩ := h
  have hn := pow_ne_zero m hd
  have hv : D^m ∣ A := by
    by_cases hA : A = 0
    · rw [hA]; exact dvd_zero _
    apply GD.dvd_of_orders hn
    intro t
    by_cases ht : D.IsRoot t
    · obtain ⟨a,U,V,hw,hu,_⟩ := hs t ht
      have hv : V ≠ 0 := by intro he; exact hw (by simp [he])
      have he : V*A = D^m*U := inject K (by rw [map_mul,map_mul,map_pow,ha,hu]; ring)
      have hi := congrArg (rootMultiplicity t) he
      rw [rootMultiplicity_mul (mul_ne_zero hv hA),rootMultiplicity_eq_zero hw,zero_add,
        rootMultiplicity_mul (he ▸ mul_ne_zero hv hA)] at hi
      omega
    rw [order_pow hd,rootMultiplicity_eq_zero ht,mul_zero]
    omega
  obtain ⟨U,hU⟩ := hv
  rw [hU,map_mul,map_pow] at ha
  exact ⟨_,mul_left_cancel₀ (pow_ne_zero _ (nz hd)) ha⟩

end Over

end J2.Section
