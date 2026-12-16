module

public import J2.Cusp.Center

/-! # Orders of polynomial values in a critical residue class -/

@[expose] public section
noncomputable section
namespace J2.Cusp
open Polynomial Pivot Residue

variable {K : Type*} [Field K] {P Q : Plane K} {p q f g A B G : K[X]}
  {m n i j k d b w : ℕ} {J z a c : K}
variable {L : Type*} [Field L] {h : Point K L} {u : L}

def pull (h : Point K L) (u : L) : Plane K →+* L :=
  (evalRingHom u).comp (fiber h.ι h.e)

@[simp] theorem pull_x : pull h u (x K) = h.e := by simp [pull]
@[simp] theorem pull_y : pull h u (y K) = u := by simp [pull]
@[simp] theorem pull_C : pull h u (MvPolynomial.C c) = h.ι c := by simp [pull]

theorem lift (h : Point K L) (P : Plane K) :
    h.Lift (fiber h.ι h.e P) (border P) := by
  simpa only [pow_one] using h.specialize P (by decide : 0 < 1)

theorem bounded (hu : h.ν u ≤ 1) (P : Plane K) : h.ν (pull h u P) ≤ 1 :=
  (lift h P).le hu

theorem vertical_bound (hu : h.Close z u) (hd : (X-C z)^k ∣ f) :
    h.ν (pull h u (vertical f)) ≤ h.ν (u-h.ι z)^k := by
  obtain ⟨g,rfl⟩ := hd
  rw [map_mul,map_pow,map_sub,vertical_X,vertical_C,map_mul,map_pow,map_sub,
    pull_y,pull_C,map_mul,map_pow]
  exact mul_le_of_le_one_right zero_le (bounded hu.le _)

theorem vertical_eq (hu : h.Close z u) (hf : f ≠ 0) (ho : f.rootMultiplicity z = k) :
    h.ν (pull h u (vertical f)) = h.ν (u-h.ι z)^k := by
  obtain ⟨g,he,hg⟩ := order_factor hf z
  have ht : h.ν (pull h u (vertical g)) = 1 :=
    (lift h _).eval hu (by rw [border_vertical]; exact hg)
  rw [he,ho,map_mul,map_pow,map_sub,vertical_X,vertical_C,map_mul,map_pow,map_sub,
    pull_y,pull_C,map_mul,map_pow,ht,mul_one]

theorem split_border (P : Plane K) :
    ∃ U : Plane K, P = vertical (border P)+x K*U ∧ border U = coeffX P 1 := by
  obtain ⟨U,hU⟩ := x_dvd (show border (P-vertical (border P)) = 0 by simp)
  have he := sub_eq_iff_eq_add'.mp hU
  refine ⟨U,he,?_⟩
  have hh := congrArg (fun T => coeffX T 1) hU
  rw [coeffX_sub,coeffX_vertical,ite_eq_right one_ne_zero,sub_zero,
    ← pow_one (x K),show (1:ℕ) = 1+0 from rfl,coeffX_pad,coeffX_zero] at hh
  exact hh.symm

theorem read_distance (hu : h.Close z u) (hp : border P ≠ 0)
    (ho : (border P).rootMultiplicity z = k) (hv : pull h u P = 0) :
    h.ν (u-h.ι z)^k ≤ h.r := by
  obtain ⟨U,he,_⟩ := split_border P
  have hh := congrArg (pull h u) he
  rw [hv,map_add,map_mul,pull_x,eq_comm,add_eq_zero_iff_eq_neg] at hh
  rw [← vertical_eq hu hp ho,hh,h.ν.map_neg,map_mul]
  exact mul_le_of_le_one_right zero_le (bounded hu.le U)

theorem bound_zero (hu : h.Close z u) (hd : (X-C z)^k ∣ border P) :
    h.ν (pull h u P) ≤ max (h.ν (u-h.ι z)^k) h.r := by
  obtain ⟨U,he,_⟩ := split_border P
  conv_lhs => rw [he,map_add,map_mul,pull_x]
  refine (h.ν.map_add _ _).trans (max_le_max (vertical_bound hu hd) ?_)
  rw [map_mul]
  exact mul_le_of_le_one_right zero_le (bounded hu.le _)

theorem bound_two (hu : h.Close z u) (ht : h.ν (u-h.ι z) ≤ h.r)
    (hd : (X-C z)^2 ∣ border P) (hz : (coeffX P 1).eval z = 0) :
    h.ν (pull h u P) ≤ h.r^2 := by
  obtain ⟨U,he,hU⟩ := split_border P
  have hl : (X-C z)^1 ∣ border U := by
    rw [pow_one,hU,dvd_iff_isRoot]
    exact hz
  have hm := bound_zero hu hl
  rw [pow_one,max_eq_right ht] at hm
  rw [he,map_add,map_mul,pull_x]
  refine (h.ν.map_add _ _).trans (max_le ((vertical_bound hu hd).trans
    (pow_le_pow_left₀ zero_le ht 2)) ?_)
  rw [map_mul,sq]
  exact mul_le_mul_right hm _

end J2.Cusp
